import Base

# newlang's core, in Bend: its terms, its values, the code a term is
# prepared into and the code's meaning (src/Core/Term.hs, Value.hs,
# Library.hs and Eval.hs of newlang).
#
# A term is kept in its canonical form (Term.hs's canon): a composition
# is the list of its factors in order, and id is the empty one. So f ; g
# is a list append, and the three-factor forms the compiler looks for
# (IfZero, Repeat) and the library's defining terms are prefixes of a list.

# Terms
# -----

# Ch: a composition, first factor first. Id{} is id.
type Ch is Data:
  Id{}
  S{+f: Fc, +r: Ch}

# Fc: a factor: zero, fst, snd, <a, b>, iter(h)
type Fc is Data:
  Zr{}
  Fs{}
  Sn{}
  Pr{+a: Ch, +b: Ch}
  It{+h: Ch}

# f ; g
def cat(f: Ch, g: Ch) -> Ch:
  match f:
    case Id{}:
      g
    case S{x, r}:
      S{x, cat(r, g)}

def zero() -> Ch:
  S{Zr{}, Id{}}

def fst() -> Ch:
  S{Fs{}, Id{}}

def snd() -> Ch:
  S{Sn{}, Id{}}

def pair(a: Ch, b: Ch) -> Ch:
  S{Pr{a, b}, Id{}}

def iter(h: Ch) -> Ch:
  S{It{h}, Id{}}

def one() -> Ch:
  pair(zero(), zero())

def suc() -> Ch:
  pair(zero(), Id{})

def swap() -> Ch:
  pair(snd(), fst())

# continue a loop with state f / stop it with result f
def go(f: Ch) -> Ch:
  pair(one(), f)

def stop(f: Ch) -> Ch:
  pair(zero(), f)

# IfZero p f g (Term.hs): exactly one arm runs
def cond(p: Ch, f: Ch, g: Ch) -> Ch:
  cat(pair(cat(pair(p, one()), iter(zero())), pair(one(), Id{})),
    cat(iter(stop(cat(snd(), f))), iter(g)))

# Repeat h (Term.hs): a stopped tagged state is a fixed point
def rep(h: Ch) -> Ch:
  cat(pair(fst(), pair(one(), snd())),
    cat(iter(cond(fst(), Id{}, cat(snd(), h))), snd()))

def bool() -> Ch:
  cond(Id{}, zero(), one())

# the numeral n, in unary
def nat(n: Nat) -> Ch:
  match n:
    case 0n:
      zero()
    case 1n+p:
      pair(zero(), nat(p))

# the size of the term as a tree (Term.hs's termSize): a node per
# factor, per composition and per id
def size(t: Ch) -> Nat:
  match t:
    case Id{}:
      1n
    case S{Zr{}, Id{}}:
      1n
    case S{Fs{}, Id{}}:
      1n
    case S{Sn{}, Id{}}:
      1n
    case S{Pr{a, b}, Id{}}:
      1n+Nat.add(size(a), size(b))
    case S{It{h}, Id{}}:
      1n+size(h)
    case S{Zr{}, r}:
      2n+size(r)
    case S{Fs{}, r}:
      2n+size(r)
    case S{Sn{}, r}:
      2n+size(r)
    case S{Pr{a, b}, r}:
      2n+Nat.add(Nat.add(size(a), size(b)), size(r))
    case S{It{h}, r}:
      2n+Nat.add(size(h), size(r))

def and3(a: Bool, b: Bool, c: Bool) -> Bool:
  Bool.and(a, Bool.and(b, c))

def eq(a: Ch, b: Ch) -> Bool:
  match a b:
    case Id{} Id{}:
      True{}
    case S{Zr{}, r} S{Zr{}, q}:
      eq(r, q)
    case S{Fs{}, r} S{Fs{}, q}:
      eq(r, q)
    case S{Sn{}, r} S{Sn{}, q}:
      eq(r, q)
    case S{Pr{x, y}, r} S{Pr{u, v}, q}:
      and3(eq(x, u), eq(y, v), eq(r, q))
    case S{It{h}, r} S{It{k}, q}:
      Bool.and(eq(h, k), eq(r, q))
    case a b:
      False{}

# does t start with the factors of pat?
def starts(pat: Ch, t: Ch) -> Bool:
  match pat t:
    case Id{} t:
      True{}
    case S{Zr{}, r} S{Zr{}, q}:
      starts(r, q)
    case S{Fs{}, r} S{Fs{}, q}:
      starts(r, q)
    case S{Sn{}, r} S{Sn{}, q}:
      starts(r, q)
    case S{Pr{x, y}, r} S{Pr{u, v}, q}:
      and3(eq(x, u), eq(y, v), starts(r, q))
    case S{It{h}, r} S{It{k}, q}:
      Bool.and(eq(h, k), starts(r, q))
    case pat t:
      False{}

# The library (Library.hs, spec 7.2)
# ----------------------------------

type Prim is Data:
  PAdd{}
  PMonus{}
  PMul{}
  PLt{}
  PEq{}
  PDivmod{}

def addT() -> Ch:
  cat(swap(), rep(go(suc())))

def monusT() -> Ch:
  cat(swap(), rep(go(snd())))

def mulT() -> Ch:
  cat(pair(snd(), pair(fst(), zero())),
    cat(rep(go(pair(fst(), cat(swap(), addT())))), snd()))

def ltT() -> Ch:
  cat(swap(), cat(monusT(), bool()))

def eqT() -> Ch:
  cat(pair(monusT(), cat(swap(), monusT())),
    cond(fst(), cond(snd(), one(), zero()), zero()))

def dmstep() -> Ch:
  cond(cat(snd(), ltT()),
    go(pair(cat(fst(), suc()), cat(snd(), pair(monusT(), snd())))),
    stop(Id{}))

def divmodT() -> Ch:
  cond(snd(), pair(zero(), fst()),
    cat(pair(fst(), pair(zero(), Id{})),
      cat(rep(dmstep()), pair(fst(), cat(snd(), fst())))))

def prim_term(p: Prim) -> Ch:
  match p:
    case PAdd{}:
      addT()
    case PMonus{}:
      monusT()
    case PMul{}:
      mulT()
    case PLt{}:
      ltT()
    case PEq{}:
      eqT()
    case PDivmod{}:
      divmodT()

def prim_name(p: Prim) -> String:
  match p:
    case PAdd{}:
      "add"
    case PMonus{}:
      "monus"
    case PMul{}:
      "mul"
    case PLt{}:
      "lt"
    case PEq{}:
      "eq"
    case PDivmod{}:
      "divmod"

# Code (Library.hs's compile)
# ---------------------------

# KThen and KId are Library.hs's KSeq: a KSeq of none is KId, of one is
# the one, and of more is KThen, nested to the right.
type Code is Data:
  KZero{}
  KFst{}
  KSnd{}
  KId{}
  KPair{+f: Code, +g: Code}
  KThen{+f: Code, +g: Code}
  KRepeat{+h: Code}
  KPrim{p: Prim}

# a defining term, and how many factors follow its first
type Ent is Data:
  Ent{p: Prim, +pat: Ch, k: Nat}

type Hit is Data:
  Hit{p: Prim, k: Nat}

def len(t: Ch) -> Nat:
  match t:
    case Id{}:
      0n
    case S{f, r}:
      1n+len(r)

def ent(p: Prim, +t: Ch) -> Ent:
  Ent{p, t, Nat.sub(len(t), 1n)}

# the defining terms, to be built once and passed along. With no
# intrinsics the table is empty.
def table(intr: Bool) -> List<&2, Ent>:
  match intr:
    case False{}:
      []
    case True{}:
      [ent(PLt{}, ltT()), ent(PMul{}, mulT()), ent(PAdd{}, addT()),
       ent(PMonus{}, monusT()), ent(PEq{}, eqT()), ent(PDivmod{}, divmodT())]

def first(hit: Bool, p: Prim, k: Nat, more: Maybe<&2, Hit>) -> Maybe<&2, Hit>:
  match hit:
    case True{}:
      Some{Hit{p, k}}
    case False{}:
      more

# the defining term t starts with, if any (Library.hs's matchPrim)
def at(tab: List<&2, Ent>, +t: Ch) -> Maybe<&2, Hit>:
  match tab:
    case Nil{}:
      None{}
    case Con{Ent{p, pat, k}, more}:
      first(starts(pat, t), p, k, at(more, t))

# the check that the next position needs: none while factors are skipped
def look(+tab: List<&2, Ent>, k: Nat, +t: Ch) -> Maybe<&2, Hit>:
  match k:
    case 0n:
      at(tab, t)
    case 1n+p:
      None{}

def seq(cs: List<&2, Code>) -> Code:
  match cs:
    case Nil{}:
      KId{}
    case Con{c, Nil{}}:
      c
    case Con{c, more}:
      KThen{c, seq(more)}

def k_one() -> Code:
  KPair{KZero{}, KZero{}}

def snoc(cs: List<&2, Code>, c: Code) -> List<&2, Code>:
  match cs:
    case Nil{}:
      [c]
    case Con{h, t}:
      h <> snoc(t, c)

# cs(tab, t, 0n, at(tab, t)): the code of t's factors in order
# (Library.hs's goChain over chain t). skip counts the factors still
# inside a defining term already answered by a KPrim; hit is the
# defining term found at this position.
#
# Where Library.hs compiles a term it builds (the arms of a branch, a
# loop's tagged body), the code of that term is written out here, so
# every recursive call is on a part of t.
def cs(+tab: List<&2, Ent>, +t: Ch, +skip: Nat, hit: Maybe<&2, Hit>) -> List<&2, Code>:
  match t skip hit:
    case Id{} skip hit:
      []
    case S{f, r} 1n+k hit:
      cs(tab, r, k, look(tab, k, r))
    case S{f, r} 0n Some{Hit{p, +k}}:
      KPrim{p} <> cs(tab, r, k, look(tab, k, r))
    # IfZero p f g ; r
    case S{Pr{S{Pr{p, S{Pr{S{Zr{}, Id{}}, S{Zr{}, Id{}}}, Id{}}}, S{It{S{Zr{}, Id{}}}, Id{}}}, S{Pr{S{Pr{S{Zr{}, Id{}}, S{Zr{}, Id{}}}, Id{}}, Id{}}, Id{}}}, S{It{S{Pr{S{Zr{}, Id{}}, S{Sn{}, f}}, Id{}}}, S{It{g}, r}}} 0n None{}:
      KPair{seq(cs(tab, p, 0n, at(tab, p))), KPair{k_one(), KId{}}} <>
        KRepeat{KPair{KZero{}, KPair{KZero{}, seq(KSnd{} <> cs(tab, g, 0n, at(tab, g)))}}} <>
        KRepeat{KPair{KZero{}, seq(cs(tab, f, 0n, at(tab, f)))}} <>
        cs(tab, r, 0n, at(tab, r))
    # Repeat h ; r
    case S{Pr{S{Fs{}, Id{}}, S{Pr{S{Pr{S{Zr{}, Id{}}, S{Zr{}, Id{}}}, Id{}}, S{Sn{}, Id{}}}, Id{}}}, S{It{S{Pr{S{Pr{S{Fs{}, Id{}}, S{Pr{S{Zr{}, Id{}}, S{Zr{}, Id{}}}, Id{}}}, S{It{S{Zr{}, Id{}}}, Id{}}}, S{Pr{S{Pr{S{Zr{}, Id{}}, S{Zr{}, Id{}}}, Id{}}, Id{}}, Id{}}}, S{It{S{Pr{S{Zr{}, Id{}}, S{Sn{}, Id{}}}, Id{}}}, S{It{S{Sn{}, h}}, Id{}}}}}, S{Sn{}, r}}} 0n None{}:
      KRepeat{seq(cs(tab, h, 0n, at(tab, h)))} <> cs(tab, r, 0n, at(tab, r))
    case S{Zr{}, r} 0n None{}:
      KZero{} <> cs(tab, r, 0n, at(tab, r))
    case S{Fs{}, r} 0n None{}:
      KFst{} <> cs(tab, r, 0n, at(tab, r))
    case S{Sn{}, r} 0n None{}:
      KSnd{} <> cs(tab, r, 0n, at(tab, r))
    case S{Pr{a, b}, r} 0n None{}:
      KPair{seq(cs(tab, a, 0n, at(tab, a))), seq(cs(tab, b, 0n, at(tab, b)))} <>
        cs(tab, r, 0n, at(tab, r))
    # iter(id)
    case S{It{Id{}}, r} 0n None{}:
      KSnd{} <> cs(tab, r, 0n, at(tab, r))
    # iter(zero)
    case S{It{S{Zr{}, Id{}}}, r} 0n None{}:
      KRepeat{KPair{KZero{}, KZero{}}} <> cs(tab, r, 0n, at(tab, r))
    # iter(IfZero fst id g): inactive states are fixed points, so the
    # updated state is tested before the fuel is decremented:
    # cond (snd ; fst) snd (Repeat (g ; <fst, id>))
    case S{It{S{Pr{S{Pr{S{Fs{}, Id{}}, S{Pr{S{Zr{}, Id{}}, S{Zr{}, Id{}}}, Id{}}}, S{It{S{Zr{}, Id{}}}, Id{}}}, S{Pr{S{Pr{S{Zr{}, Id{}}, S{Zr{}, Id{}}}, Id{}}, Id{}}, Id{}}}, S{It{S{Pr{S{Zr{}, Id{}}, S{Sn{}, Id{}}}, Id{}}}, S{It{g}, Id{}}}}}, r} 0n None{}:
      KThen{KPair{KThen{KSnd{}, KFst{}}, KPair{k_one(), KId{}}},
        KThen{KRepeat{KPair{KZero{}, KPair{KZero{},
            KThen{KSnd{}, KRepeat{seq(snoc(cs(tab, g, 0n, at(tab, g)), KPair{KFst{}, KId{}}))}}}}},
          KRepeat{KPair{KZero{}, KSnd{}}}}} <>
        cs(tab, r, 0n, at(tab, r))
    case S{It{h}, r} 0n None{}:
      KRepeat{KPair{k_one(), seq(cs(tab, h, 0n, at(tab, h)))}} <> cs(tab, r, 0n, at(tab, r))

# compile intrinsics term
def compile(intr: Bool, +t: Ch) -> Code:
  +tab = table(intr)
  seq(cs(tab, t, 0n, at(tab, t)))

# Values (Value.hs)
# -----------------

# N{n} is a zero-spine of length n (N{0n} is 0); P is any other pair,
# and never holds a zero-spine.
type Val is Data:
  N{n: Nat}
  P{+a: Val, +b: Val}

def pairV(a: Val, b: Val) -> Val:
  match a b:
    case N{0n} N{n}:
      N{1n+n}
    case a b:
      P{a, b}

def fstV(x: Val) -> Val:
  match x:
    case P{a, b}:
      a
    case N{n}:
      N{0n}

def sndV(x: Val) -> Val:
  match x:
    case P{a, b}:
      b
    case N{0n}:
      N{0n}
    case N{1n+p}:
      N{p}

# the length of the right spine, added to acc
def spine(x: Val, acc: Nat) -> Nat:
  match x:
    case N{n}:
      Nat.add(n, acc)
    case P{a, b}:
      spine(b, 1n+acc)

# the node count (spec 8.2): |0| = 0, |(a, b)| = 1 + |a| + |b|
def nodes(x: Val) -> Nat:
  match x:
    case N{n}:
      n
    case P{a, b}:
      1n+Nat.add(nodes(a), nodes(b))

# The intrinsics' native meaning (Library.hs's primVal)
# -----------------------------------------------------

def cons_zeros(k: Nat, v: Val) -> Val:
  match k v:
    case k N{m}:
      N{Nat.add(m, k)}
    case 0n v:
      v
    case 1n+p v:
      cons_zeros(p, P{N{0n}, v})

def drop_spine(k: Nat, v: Val) -> Val:
  match k v:
    case k N{m}:
      N{Nat.sub(m, k)}
    case 0n v:
      v
    case 1n+p P{a, b}:
      drop_spine(p, b)

def flag(b: Bool) -> Val:
  match b:
    case True{}:
      N{1n}
    case False{}:
      N{0n}

def divmod(+la: Nat, +lb: Nat, +a: Val) -> Val:
  match lb:
    case 0n:
      pairV(N{0n}, a)
    case 1n+p:
      pairV(N{Nat.div(la, 1n+p)}, drop_spine(Nat.mul(Nat.div(la, 1n+p), 1n+p), a))

def prim(p: Prim, +x: Val) -> Val:
  match p:
    case PAdd{}:
      cons_zeros(spine(sndV(x), 0n), fstV(x))
    case PMonus{}:
      drop_spine(spine(sndV(x), 0n), fstV(x))
    case PMul{}:
      N{Nat.mul(spine(fstV(x), 0n), spine(sndV(x), 0n))}
    case PLt{}:
      flag(Nat.is_lt(spine(fstV(x), 0n), spine(sndV(x), 0n)))
    case PEq{}:
      flag(Nat.is_eq(spine(fstV(x), 0n), spine(sndV(x), 0n)))
    case PDivmod{}:
      divmod(spine(fstV(x), 0n), spine(sndV(x), 0n), fstV(x))

# The meaning of code (Eval.hs's run)
# -----------------------------------

type Mode is Data:
  Run{}
  Enter{}
  Chk{}

# exec(c, 0n, Run{}, x) is run c x.
#
# Eval.hs's runRepeat loops while the fuel n of its state (n, s) is not
# zero and the body's answer says go. Here the loop counts k, the length
# of n's spine, down: Enter{} with the payload s, then Chk{} with each
# answer of the body c.
def exec(+c: Code, +k: Nat, m: Mode, x: Val) -> Val:
  match c k m x:
    case c k Chk{} N{0n}:
      N{0n}
    case c k Chk{} N{1n+j}:
      N{j}
    case c k Chk{} P{N{0n}, b}:
      b
    case c 0n Chk{} P{a, b}:
      b
    case c 1n+p Chk{} P{a, b}:
      exec(c, p, Chk{}, exec(c, p, Run{}, b))
    case c 0n Enter{} x:
      x
    case c 1n+p Enter{} x:
      exec(c, p, Chk{}, exec(c, p, Run{}, x))
    case KZero{} k Run{} x:
      N{0n}
    case KFst{} k Run{} x:
      fstV(x)
    case KSnd{} k Run{} x:
      sndV(x)
    case KId{} k Run{} x:
      x
    case KPair{f, g} k Run{} +x:
      pairV(exec(f, 0n, Run{}, x), exec(g, 0n, Run{}, x))
    case KThen{f, g} k Run{} x:
      exec(g, 0n, Run{}, exec(f, 0n, Run{}, x))
    case KRepeat{h} k Run{} +x:
      exec(h, spine(fstV(x), 0n), Enter{}, sndV(x))
    case KPrim{p} k Run{} x:
      prim(p, x)

def run(c: Code, x: Val) -> Val:
  exec(c, 0n, Run{}, x)

# evalWith intrinsics term value
def eval(intr: Bool, t: Ch, x: Val) -> Val:
  run(compile(intr, t), x)
