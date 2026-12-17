import Base
import ./Core.bend as C

# newlang's reference machine and its cost semantics, in Bend
# (src/Core/Cost.hs: spec item 6, and the digits model of item 7).
# The exact cost of a step is obtained by running it here.
#
# The machine's state is threaded by hand: St is affine, because it
# holds the array the live cells are marked in.

# Heap values: every cell has an identity, so shared cells count once
# (6.4). A numeral cell keeps the count of its binary digits, its size.
type CV is Data:
  CZ{}
  CN{+i: U32, +n: Nat, +d: Nat}
  CP{+i: U32, +a: CV, +b: CV}

# the number of binary digits; digits(0n) is 0n. A Nat is below 2^48.
def dig1(n: Nat, acc: Nat) -> Nat:
  match n:
    case 0n:
      acc
    case 1n+p:
      1n+acc

def dig2.go(ge: Bool, n: Nat, acc: Nat) -> Nat:
  match ge:
    case True{}:
      dig1(Nat.div(n, 2n), 1n+acc)
    case False{}:
      dig1(n, acc)

def dig2(+n: Nat, acc: Nat) -> Nat:
  dig2.go(Nat.is_ge(n, 2n), n, acc)

def dig4.go(ge: Bool, n: Nat, acc: Nat) -> Nat:
  match ge:
    case True{}:
      dig2(Nat.div(n, 4n), 2n+acc)
    case False{}:
      dig2(n, acc)

def dig4(+n: Nat, acc: Nat) -> Nat:
  dig4.go(Nat.is_ge(n, 4n), n, acc)

def dig8.go(ge: Bool, n: Nat, acc: Nat) -> Nat:
  match ge:
    case True{}:
      dig4(Nat.div(n, 16n), 4n+acc)
    case False{}:
      dig4(n, acc)

def dig8(+n: Nat, acc: Nat) -> Nat:
  dig8.go(Nat.is_ge(n, 16n), n, acc)

def dig16.go(ge: Bool, n: Nat, acc: Nat) -> Nat:
  match ge:
    case True{}:
      dig8(Nat.div(n, 256n), 8n+acc)
    case False{}:
      dig8(n, acc)

def dig16(+n: Nat, acc: Nat) -> Nat:
  dig16.go(Nat.is_ge(n, 256n), n, acc)

def dig32.go(ge: Bool, n: Nat, acc: Nat) -> Nat:
  match ge:
    case True{}:
      dig16(Nat.div(n, 65536n), 16n+acc)
    case False{}:
      dig16(n, acc)

def dig32(+n: Nat, acc: Nat) -> Nat:
  dig32.go(Nat.is_ge(n, 65536n), n, acc)

def dig48.go(ge: Bool, n: Nat, acc: Nat) -> Nat:
  match ge:
    case True{}:
      dig32(Nat.div(n, 1n+4294967295n), 32n+acc)
    case False{}:
      dig32(n, acc)

def digits(+n: Nat) -> Nat:
  dig48.go(Nat.is_ge(n, 1n+4294967295n), n, 0n)

# The machine's state
# -------------------

# next: the next cell's identity; time; peak: the most storage live at
# once; space: whether live storage is measured; inh: cells below it are
# inherited, and not counted; alloc: storage allocated in all; marks,
# cap, epoch: a cell is marked in this observation when marks[i] is epoch
type St is Type:
  St{next: U32, time: Nat, peak: Nat, space: Bool, inh: U32, alloc: Nat, marks: Array<U32>, cap: Nat, epoch: U32}

def tick(k: Nat, st: St) -> St:
  match st:
    case St{next, time, peak, space, inh, alloc, marks, cap, epoch}:
      St{next, Nat.add(time, k), peak, space, inh, alloc, marks, cap, epoch}

# a value, the size of the cell created for it (0n if none), the state
type Cell is Type:
  Cell{v: CV, sz: Nat, st: St}

def fresh_num(n: Nat, +d: Nat, st: St) -> Cell:
  match st:
    case St{+next, time, peak, space, inh, alloc, marks, cap, epoch}:
      Cell{CN{next, n, d}, d, St{U32.add(next, 1), time, peak, space, inh, Nat.add(alloc, d), marks, cap, epoch}}

def fresh_pair(a: CV, b: CV, st: St) -> Cell:
  match st:
    case St{+next, time, peak, space, inh, alloc, marks, cap, epoch}:
      Cell{CP{next, a, b}, 1n, St{U32.add(next, 1), time, peak, space, inh, 1n+alloc, marks, cap, epoch}}

# a fresh numeral cell; 0 is no cell
def numeral(+n: Nat, st: St) -> Cell:
  match n:
    case 0n:
      Cell{CZ{}, 0n, st}
    case 1n+p:
      fresh_num(1n+p, digits(1n+p), st)

# pair construction (6.2a)
def mk_pair(a: CV, b: CV, st: St) -> Cell:
  match a b:
    case CZ{} CZ{}:
      numeral(1n, st)
    case CZ{} CN{i, n, d}:
      numeral(1n+n, st)
    case a b:
      fresh_pair(a, b, st)

def cfst(v: CV) -> CV:
  match v:
    case CP{i, a, b}:
      a
    case v:
      CZ{}

# snd (6.2b)
def csnd(v: CV, st: St) -> Cell:
  match v:
    case CP{i, a, b}:
      Cell{b, 0n, st}
    case CZ{}:
      Cell{CZ{}, 0n, st}
    case CN{i, n, d}:
      numeral(Nat.sub(n, 1n), st)

def is_z(v: CV) -> Bool:
  match v:
    case CZ{}:
      True{}
    case v:
      False{}

# Live storage (6.4)
# ------------------

type MS is Type:
  MS{marks: Array<U32>, epoch: U32, inh: U32, acc: Nat, cap: Nat}

# seen: the cell was inherited or already counted
type Pb is Type:
  Pb{seen: Bool, ms: MS}

def probe.set(seen: Bool, +i: U32, size: Nat, +epoch: U32, inh: U32, acc: Nat, cap: Nat, marks: Array<U32>) -> Pb:
  match seen:
    case True{}:
      Pb{True{}, MS{marks, epoch, inh, acc, cap}}
    case False{}:
      Pb{False{}, MS{Array.set(U32, marks, i, epoch), epoch, inh, Nat.add(acc, size), cap}}

def probe.rd(i: U32, size: Nat, +epoch: U32, inh: U32, acc: Nat, cap: Nat, r: Array<U32> & U32) -> Pb:
  (marks, stamp) = r
  probe.set(U32.is_eq(stamp, epoch), i, size, epoch, inh, acc, cap, marks)

def probe.inh(old: Bool, +i: U32, size: Nat, epoch: U32, inh: U32, acc: Nat, cap: Nat, marks: Array<U32>) -> Pb:
  match old:
    case True{}:
      Pb{True{}, MS{marks, epoch, inh, acc, cap}}
    case False{}:
      probe.rd(i, size, epoch, inh, acc, cap, Array.get(U32, marks, i))

# count the cell i, of this size, unless it was counted or is inherited
def probe(+i: U32, size: Nat, ms: MS) -> Pb:
  match ms:
    case MS{marks, epoch, +inh, acc, cap}:
      probe.inh(U32.is_lt(i, inh), i, size, epoch, inh, acc, cap, marks)

def pb_ms(pb: Pb) -> MS:
  match pb:
    case Pb{seen, ms}:
      ms

def cv_id(v: CV) -> U32:
  match v:
    case CZ{}:
      0
    case CN{i, n, d}:
      i
    case CP{i, a, b}:
      i

# mark(v, 1n, Pb{False{}, ms}): count the cells reachable from v. A pair
# is probed at 1n and, at 0n, entered unless it was seen.
def mark(+v: CV, ph: Nat, pb: Pb) -> MS:
  match v ph pb:
    case CZ{} ph Pb{seen, ms}:
      ms
    case CN{i, n, d} ph Pb{seen, ms}:
      pb_ms(probe(i, d, ms))
    case v 1n+p Pb{seen, ms}:
      mark(v, p, probe(cv_id(v), 1n, ms))
    case CP{i, a, b} 0n Pb{True{}, ms}:
      ms
    case CP{i, a, b} 0n Pb{False{}, ms}:
      mark(b, 1n, Pb{False{}, mark(a, 1n, Pb{False{}, ms})})

def mark_all(roots: List<&2, CV>, ms: MS) -> MS:
  match roots:
    case Nil{}:
      ms
    case Con{v, t}:
      mark_all(t, mark(v, 1n, Pb{False{}, ms}))

def new_marks(+d: Nat, inh: U32) -> MS:
  MS{[0 : U32^d], 1, inh, 0n, Nat.pow(2n, d)}

def ready.go(grow: Bool, next: U32, inh: U32, marks: Array<U32>, cap: Nat, epoch: U32) -> MS:
  match grow:
    case False{}:
      MS{marks, U32.add(epoch, 1), inh, 0n, cap}
    case True{}:
      new_marks(Nat.max(16n, 1n+digits(U32.to_nat(next))), inh)

# the marks for one observation: a new epoch, and a larger array once a
# cell's identity would not fit (or the epochs run out)
def ready(+next: U32, inh: U32, marks: Array<U32>, +cap: Nat, +epoch: U32) -> MS:
  ready.go(Bool.or(Nat.is_ge(U32.to_nat(next), cap), U32.is_eq(epoch, 4294967295)), next, inh, marks, cap, epoch)

def obs.fin(next: U32, time: Nat, peak: Nat, alloc: Nat, ms: MS) -> St:
  match ms:
    case MS{marks, epoch, inh, acc, cap}:
      St{next, time, Nat.max(peak, acc), True{}, inh, alloc, marks, cap, epoch}

# record a machine state: the cells reachable from these roots
def observe(roots: List<&2, CV>, st: St) -> St:
  match st:
    case St{next, time, peak, False{}, inh, alloc, marks, cap, epoch}:
      St{next, time, peak, False{}, inh, alloc, marks, cap, epoch}
    case St{+next, time, peak, True{}, inh, alloc, marks, cap, epoch}:
      obs.fin(next, time, peak, alloc, mark_all(roots, ready(next, inh, marks, cap, epoch)))

def obs_if(b: Bool, roots: List<&2, CV>, st: St) -> St:
  match b:
    case True{}:
      observe(roots, st)
    case False{}:
      st

# The machine (Cost.hs's exec)
# ----------------------------

type Mode is Data:
  Run{}
  PairR{}
  Loop{}
  After{}

# go: the loop goes on; v: a value; st: the state
type RS is Type:
  RS{go: Bool, v: CV, st: St}

# KSnd: tick (max 1 sz); when a cell was created, observe
def after_snd(+fr: List<&2, CV>, c: Cell) -> RS:
  match c:
    case Cell{+r, +sz, st}:
      RS{True{}, r, obs_if(Nat.is_gt(sz, 0n), r <> fr, tick(Nat.max(1n, sz), st))}

# tick sz; observe (r : fr)
def fin_cell(fr: List<&2, CV>, c: Cell) -> RS:
  match c:
    case Cell{+r, sz, st}:
      RS{True{}, r, observe(r <> fr, tick(sz, st))}

def fin_pair(a: CV, fr: List<&2, CV>, rb: RS) -> RS:
  match rb:
    case RS{go, b, st}:
      fin_cell(fr, mk_pair(a, b, st))

# the loop's exit: the split of its state (6.3)
def loop_exit(fr: List<&2, CV>, c: Cell) -> RS:
  match c:
    case Cell{+s, +k, st}:
      RS{False{}, s, obs_if(Nat.is_gt(k, 0n), s <> fr, tick(k, st))}

def after3(+fr: List<&2, CV>, +s: CV, c: Cell) -> RS:
  match c:
    case Cell{+b, +kb, st}:
      fin_cell(fr, mk_pair(b, s, obs_if(Nat.is_gt(kb, 0n), b <> (s <> fr), tick(Nat.max(1n, kb), st))))

def after2b(fr: List<&2, CV>, n: CV, stop: Bool, s: CV, st: St) -> RS:
  match stop:
    case True{}:
      RS{False{}, s, st}
    case False{}:
      after3(fr, s, csnd(n, st))

def after2(+fr: List<&2, CV>, n: CV, stop: Bool, c: Cell) -> RS:
  match c:
    case Cell{+s, +kk, st}:
      after2b(fr, n, stop, s, obs_if(Nat.is_gt(kk, 0n), s <> fr, tick(kk, st)))

# after the body answered r with fuel n: the split of r (6.3) and, to go
# on, the tail of n and the next state (b, s')
def after(fr: List<&2, CV>, n: CV, +r: CV, st: St) -> RS:
  after2(fr, n, is_z(cfst(r)), csnd(r, st))

# the length of a spine, and the work to learn it: the digits of a
# numeral, or one step per pair cell walked
def slen(v: CV, k: Nat) -> Nat:
  match v:
    case CZ{}:
      k
    case CN{i, n, d}:
      Nat.add(k, n)
    case CP{i, a, b}:
      slen(b, 1n+k)

def swork(v: CV, k: Nat) -> Nat:
  match v:
    case CZ{}:
      k
    case CN{i, n, d}:
      Nat.add(k, d)
    case CP{i, a, b}:
      swork(b, 1n+k)

def addw(w: Nat, c: Cell) -> Cell:
  match c:
    case Cell{v, sz, st}:
      Cell{v, Nat.add(w, sz), st}

# drop k spine nodes: the result and the work done, on top of acc
def cdrop(k: Nat, v: CV, acc: Nat, st: St) -> Cell:
  match k v:
    case 0n v:
      Cell{v, acc, st}
    case 1n+p CZ{}:
      Cell{CZ{}, acc, st}
    case 1n+p CN{i, n, d}:
      addw(acc, numeral(Nat.sub(n, 1n+p), st))
    case 1n+p CP{i, a, b}:
      cdrop(p, b, 1n+acc, st)

def cons_n(k: Nat, c: Cell, +w: Nat) -> Cell:
  match k c:
    case 0n Cell{v, sz, st}:
      Cell{v, w, st}
    case 1n+p Cell{v, sz, st}:
      cons_n(p, fresh_pair(CZ{}, v, st), w)

def p_add(+lb: Nat, a: CV, +wb: Nat, st: St) -> Cell:
  match lb a:
    case 0n a:
      Cell{a, wb, st}
    case 1n+p CZ{}:
      addw(wb, numeral(lb, st))
    case 1n+p CN{i, m, d}:
      addw(wb, numeral(Nat.add(m, lb), st))
    case 1n+p a:
      cons_n(lb, Cell{a, 0n, st}, Nat.add(wb, lb))

def b2n(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

def mul_work(lb: Nat, wa: Nat, wb: Nat) -> Nat:
  match lb:
    case 0n:
      0n
    case 1n+p:
      Nat.mul(Nat.max(1n, wa), wb)

def dm3(qc: CV, acc: Nat, c: Cell) -> Cell:
  match c:
    case Cell{rm, w, st}:
      addw(Nat.add(acc, w), mk_pair(qc, rm, st))

def dm2(k: Nat, a: CV, base: Nat, c: Cell) -> Cell:
  match c:
    case Cell{qc, sq, st}:
      dm3(qc, Nat.add(base, sq), cdrop(k, a, 0n, st))

def dm1(lt: Bool, a: CV, +la: Nat, +lb: Nat, +wa: Nat, +wb: Nat, st: St) -> Cell:
  match lt:
    case True{}:
      addw(Nat.min(wa, wb), mk_pair(CZ{}, a, st))
    case False{}:
      dm2(Nat.mul(Nat.div(la, lb), lb), a, Nat.mul(Nat.max(1n, wa), wb), numeral(Nat.div(la, lb), st))

def p_divmod(a: CV, +la: Nat, +lb: Nat, wa: Nat, wb: Nat, st: St) -> Cell:
  match lb:
    case 0n:
      mk_pair(CZ{}, a, st)
    case 1n+p:
      dm1(Nat.is_lt(la, lb), a, la, lb, wa, wb, st)

# The digits model's price list (Cost.hs's primCV). Each intrinsic costs
# 1, plus the work below, plus the size of every cell it creates.
#
#   add (a, b)     w(b)
#   monus (a, b)   w(b), plus one per pair cell of a walked
#   mul (a, b)     w1(a) * w(b)
#   lt, eq         min(w(a), w(b))
#   divmod (a, b)  0 if b = 0; min(w(a), w(b)) if a < b; else
#                  w1(a) * w(b), plus one per pair cell of a walked
#
# where w(v) counts ordinary pairs along the spine plus the digits of its
# terminal numeral, and w1 = max 1 w.
def p_work(p: C.Prim, a: CV, +la: Nat, +lb: Nat, +wa: Nat, +wb: Nat, st: St) -> Cell:
  match p:
    case C.PAdd{}:
      p_add(lb, a, wb, st)
    case C.PMonus{}:
      addw(wb, cdrop(lb, a, 0n, st))
    case C.PMul{}:
      addw(mul_work(lb, wa, wb), numeral(Nat.mul(la, lb), st))
    case C.PLt{}:
      addw(Nat.min(wa, wb), numeral(b2n(Nat.is_lt(la, lb)), st))
    case C.PEq{}:
      addw(Nat.min(wa, wb), numeral(b2n(Nat.is_eq(la, lb)), st))
    case C.PDivmod{}:
      p_divmod(a, la, lb, wa, wb, st)

# reading the arguments creates no cell
def arg_len(x: CV) -> Nat:
  match x:
    case CZ{}:
      0n
    case CN{i, n, d}:
      Nat.sub(n, 1n)
    case CP{i, a, b}:
      slen(b, 0n)

def arg_work(x: CV) -> Nat:
  match x:
    case CZ{}:
      0n
    case CN{i, n, d}:
      digits(Nat.sub(n, 1n))
    case CP{i, a, b}:
      swork(b, 0n)

def p_fin(fr: List<&2, CV>, c: Cell) -> RS:
  match c:
    case Cell{+r, work, st}:
      RS{True{}, r, observe(r <> fr, tick(1n+work, st))}

def p_cv(p: C.Prim, fr: List<&2, CV>, +x: CV, st: St) -> RS:
  p_fin(fr, p_work(p, cfst(x), slen(cfst(x), 0n), arg_len(x), swork(cfst(x), 0n), arg_work(x), st))

# mx(c, 0n, Run{}, fr, CZ{}, RS{True{}, x, st}) is exec c fr x: fr holds
# the values held by the enclosing frames.
#
# A pair runs its second component as PairR{}, with the pair's input in
# aux and the first component's answer in rs. A loop counts k, twice the
# length of its fuel's spine, down: Loop{} with the state (n, s) in rs,
# the body, then After{} with n in aux and the body's answer in rs.
def mx(+c: C.Code, +k: Nat, m: Mode, +fr: List<&2, CV>, +aux: CV, rs: RS) -> RS:
  match c k m rs:
    case c k Loop{} RS{False{}, v, st}:
      RS{False{}, v, st}
    case c 2n+p Loop{} RS{True{}, CP{i, CN{+j, +n, +d}, s}, st}:
      mx(c, 1n+p, After{}, fr, CN{j, n, d}, mx(c, p, Run{}, CN{j, n, d} <> fr, CZ{}, RS{True{}, s, tick(1n, st)}))
    case c 2n+p Loop{} RS{True{}, CP{i, CP{+j, +a, +b}, s}, st}:
      mx(c, 1n+p, After{}, fr, CP{j, a, b}, mx(c, p, Run{}, CP{j, a, b} <> fr, CZ{}, RS{True{}, s, tick(1n, st)}))
    case c k Loop{} RS{True{}, v, st}:
      loop_exit(fr, csnd(v, tick(1n, st)))
    case c 1n+p After{} RS{go, r, st}:
      mx(c, p, Loop{}, fr, CZ{}, after(fr, aux, r, st))
    case c 0n After{} rs:
      rs
    case c 1n+p PairR{} RS{go, +a, st}:
      fin_pair(a, fr, mx(c, p, Run{}, a <> fr, CZ{}, RS{True{}, aux, st}))
    case c 0n PairR{} rs:
      rs
    case C.KZero{} k Run{} RS{go, x, st}:
      RS{True{}, CZ{}, tick(1n, st)}
    case C.KFst{} k Run{} RS{go, x, st}:
      RS{True{}, cfst(x), tick(1n, st)}
    case C.KSnd{} k Run{} RS{go, x, st}:
      after_snd(fr, csnd(x, st))
    case C.KId{} k Run{} rs:
      rs
    case C.KPair{f, g} k Run{} RS{go, +x, st}:
      mx(g, 1n, PairR{}, fr, x, mx(f, 0n, Run{}, x <> fr, CZ{}, RS{True{}, x, st}))
    case C.KThen{f, g} k Run{} rs:
      mx(g, 0n, Run{}, fr, CZ{}, mx(f, 0n, Run{}, fr, CZ{}, rs))
    case C.KRepeat{h} k Run{} RS{go, +x, st}:
      mx(h, Nat.mul(2n, slen(cfst(x), 0n)), Loop{}, fr, CZ{}, RS{True{}, x, st})
    case C.KPrim{p} k Run{} RS{go, x, st}:
      p_cv(p, fr, x, st)

# Loading and measuring
# ---------------------

type LD is Data:
  LD{+v: CV, +next: U32}

def ld_num(+n: Nat, prev: LD) -> LD:
  match n prev:
    case 0n LD{v, next}:
      LD{CZ{}, next}
    case 1n+p LD{v, +next}:
      LD{CN{next, 1n+p, digits(1n+p)}, U32.add(next, 1)}

def ld_pair(la: LD, lb: LD) -> LD:
  match la lb:
    case LD{a, n1} LD{b, +next}:
      LD{CP{next, a, b}, U32.add(next, 1)}

# the boundary value, each of its cells inherited: identities from
# prev's next on
def load(v: C.Val, +prev: LD) -> LD:
  match v:
    case C.N{n}:
      ld_num(n, prev)
    case C.P{a, b}:
      +la = load(a, prev)
      ld_pair(la, load(b, la))

def unload(v: CV) -> C.Val:
  match v:
    case CZ{}:
      C.N{0n}
    case CN{i, n, d}:
      C.N{n}
    case CP{i, a, b}:
      C.pairV(unload(a), unload(b))

# what a measured run answers
type Run is Data:
  Ran{+val: C.Val, +time: Nat, +space: Nat, +alloc: Nat}

def ran(rs: RS) -> Run:
  match rs:
    case RS{go, v, St{next, time, peak, space, inh, alloc, marks, cap, epoch}}:
      Ran{unload(v), time, peak, alloc}

def inherited(fresh: Bool, next: U32) -> U32:
  match fresh:
    case True{}:
      next
    case False{}:
      0

def start(+code: C.Code, fresh: Bool, ld: LD) -> Run:
  match ld:
    case LD{+x, +next}:
      ran(mx(code, 0n, Run{}, [], CZ{}, RS{True{}, x,
        observe([x], St{next, 0n, 0n, True{}, inherited(fresh, next), 0n, [0 : U32^16n], 65536n, 0})}))

# measure: a step's value and its exact time and space under a model
# (digits: the library is charged by the digits of its arguments).
# fresh: only the storage allocated during the step is live storage
# (Cost.hs's measureFresh); else the boundary counts too (measure).
def measure_code(code: C.Code, fresh: Bool, v: C.Val) -> Run:
  start(code, fresh, load(v, LD{CZ{}, 0}))

def measure(digits: Bool, fresh: Bool, t: C.Ch, v: C.Val) -> Run:
  start(C.compile(digits, t), fresh, load(v, LD{CZ{}, 0}))
