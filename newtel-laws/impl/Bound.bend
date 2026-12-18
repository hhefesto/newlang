import Base
import ../Spec.bend as S

# The bound of a term: what its run can cost, found from its text alone.
#
# A term with no loop costs what its forms cost, and which branch an If
# takes is read off the datum by the bound itself: its bound is exact.
#
# A loop's turns are no more than its fuel is long, so its bound is
#   1 + turns * (1 + the most a turn costs)
# and what a turn costs depends on the state it is run on, which is not
# known before the run. What is known is the state's shape: `an` runs the
# term on shapes instead of data. A shape says of a datum that it is a
# number no larger than some size, or that its cells and its nodes are no
# more than some sizes, or it says something of each half. The sizes are
# written in two unknowns, C and M: the cells and the nodes of the state
# the loop starts from, which the bound reads off the datum when it runs.
# The state after any number of turns is held by one shape J, an
# invariant: J holds the state after the first turn, and a turn takes J
# into J. `an` finds J by running the loop's turn on shapes three times,
# checks it, and has no bound for the loop where the check fails.

# Sizes
# -----

# A size, in the two unknowns.
type E is Data:
  EK{k: Nat}
  EC{}
  EM{}
  EMax{a: E, b: E}
  EAdd{a: E, b: E}
  EMul{a: E, b: E}

# A size or none: Top is no bound at all.
type Bd is Data:
  Top{}
  Fin{e: E}

def isz(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      False{}

# Whether a <= b for every C and M. True is sure; False is not known.
def lek(+i: Nat, b: E) -> Bool:
  match b:
    case EK{j}:
      Nat.is_le(i, j)
    case EC{}:
      isz(i)
    case EM{}:
      isz(i)
    case EMax{x, y}:
      Bool.or(lek(i, x), lek(i, y))
    case EAdd{x, y}:
      Bool.or(lek(i, x), lek(i, y))
    case EMul{x, y}:
      isz(i)

def lec(b: E) -> Bool:
  match b:
    case EK{j}:
      False{}
    case EC{}:
      True{}
    case EM{}:
      False{}
    case EMax{x, y}:
      Bool.or(lec(x), lec(y))
    case EAdd{x, y}:
      Bool.or(lec(x), lec(y))
    case EMul{x, y}:
      False{}

def lem(b: E) -> Bool:
  match b:
    case EK{j}:
      False{}
    case EC{}:
      False{}
    case EM{}:
      True{}
    case EMax{x, y}:
      Bool.or(lem(x), lem(y))
    case EAdd{x, y}:
      Bool.or(lem(x), lem(y))
    case EMul{x, y}:
      False{}

def leq(+a: E, +b: E) -> Bool:
  match a:
    case EK{i}:
      lek(i, b)
    case EC{}:
      lec(b)
    case EM{}:
      lem(b)
    case EMax{x, y}:
      Bool.and(leq(x, b), leq(y, b))
    case EAdd{x, y}:
      match b:
        case EK{j}:
          False{}
        case EC{}:
          False{}
        case EM{}:
          False{}
        case EMax{p, q}:
          Bool.or(leq(a, p), leq(a, q))
        case EAdd{p, q}:
          Bool.and(leq(x, p), leq(y, q))
        case EMul{p, q}:
          False{}
    case EMul{x, y}:
      match b:
        case EK{j}:
          False{}
        case EC{}:
          False{}
        case EM{}:
          False{}
        case EMax{p, q}:
          Bool.or(leq(a, p), leq(a, q))
        case EAdd{p, q}:
          False{}
        case EMul{p, q}:
          Bool.and(leq(x, p), leq(y, q))

def bleq(x: Bd, y: Bd) -> Bool:
  match x:
    case Top{}:
      match y:
        case Top{}:
          True{}
        case Fin{f}:
          False{}
    case Fin{e}:
      match y:
        case Top{}:
          True{}
        case Fin{f}:
          leq(e, f)

def zadd(i: Nat, b: E) -> E:
  match i:
    case 0n:
      b
    case 1n+p:
      EAdd{EK{1n+p}, b}

def eadd(a: E, b: E) -> E:
  match a:
    case EK{i}:
      match b:
        case EK{j}:
          EK{Nat.add(i, j)}
        case EC{}:
          zadd(i, EC{})
        case EM{}:
          zadd(i, EM{})
        case EMax{x, y}:
          zadd(i, EMax{x, y})
        case EAdd{x, y}:
          zadd(i, EAdd{x, y})
        case EMul{x, y}:
          zadd(i, EMul{x, y})
    case EC{}:
      EAdd{EC{}, b}
    case EM{}:
      EAdd{EM{}, b}
    case EMax{x, y}:
      EAdd{EMax{x, y}, b}
    case EAdd{x, y}:
      EAdd{EAdd{x, y}, b}
    case EMul{x, y}:
      EAdd{EMul{x, y}, b}

def badd(x: Bd, y: Bd) -> Bd:
  match x:
    case Top{}:
      Top{}
    case Fin{e}:
      match y:
        case Top{}:
          Top{}
        case Fin{f}:
          Fin{eadd(e, f)}

def bmul(x: Bd, y: Bd) -> Bd:
  match x:
    case Top{}:
      Top{}
    case Fin{e}:
      match y:
        case Top{}:
          Top{}
        case Fin{f}:
          Fin{EMul{e, f}}

def bmax(x: Bd, y: Bd) -> Bd:
  match x:
    case Top{}:
      Top{}
    case Fin{e}:
      match y:
        case Top{}:
          Top{}
        case Fin{f}:
          Fin{EMax{e, f}}

def one() -> Bd:
  Fin{EK{1n}}

def zero() -> Bd:
  Fin{EK{0n}}

# A size that is no less than both: the larger where one is known to be;
# else their maximum, or, when widening, no bound (a size that a turn
# makes larger is given up, not chased).
def bj2(le: Bool, x: Bd, y: Bd) -> Bd:
  match le:
    case True{}:
      y
    case False{}:
      bmax(x, y)

def bj3(w: Bool, +x: Bd, +y: Bd) -> Bd:
  match w:
    case True{}:
      Top{}
    case False{}:
      bj2(bleq(x, y), x, y)

def bj1(ge: Bool, w: Bool, x: Bd, y: Bd) -> Bd:
  match ge:
    case True{}:
      x
    case False{}:
      bj3(w, x, y)

def bj(w: Bool, +x: Bd, +y: Bd) -> Bd:
  bj1(bleq(y, x), w, x, y)

# Shapes
# ------

# What is known of a datum d:
#   Nm{u}      d is a number, and no larger than u
#   Sub{c, m}  d's cells are no more than c, its nodes no more than m
#   Pr{a, b}   d's left is as a says, its right as b says
type Sh is Data:
  Nm{u: Bd}
  Sub{c: Bd, m: Bd}
  Pr{a: Sh, b: Sh}

def any() -> Sh:
  Sub{Top{}, Top{}}

def lft(a: Sh) -> Sh:
  match a:
    case Nm{u}:
      Nm{zero()}
    case Sub{c, m}:
      Sub{c, m}
    case Pr{a, b}:
      a

def rgt(a: Sh) -> Sh:
  match a:
    case Nm{u}:
      Nm{u}
    case Sub{c, m}:
      Sub{c, m}
    case Pr{a, b}:
      b

def iszero(u: Bd) -> Bool:
  match u:
    case Top{}:
      False{}
    case Fin{e}:
      match e:
        case EK{k}:
          isz(k)
        case EC{}:
          False{}
        case EM{}:
          False{}
        case EMax{x, y}:
          False{}
        case EAdd{x, y}:
          False{}
        case EMul{x, y}:
          False{}

def isatom(a: Sh) -> Bool:
  match a:
    case Nm{u}:
      iszero(u)
    case Sub{c, m}:
      False{}
    case Pr{x, y}:
      False{}

# The pair of two: a number, where its left is the atom and its right a
# number.
def pairn(z: Bool, a: Sh, b: Sh) -> Sh:
  match z:
    case True{}:
      match b:
        case Nm{u}:
          Nm{badd(one(), u)}
        case Sub{c, m}:
          Pr{a, Sub{c, m}}
        case Pr{x, y}:
          Pr{a, Pr{x, y}}
    case False{}:
      Pr{a, b}

def pair(+a: Sh, b: Sh) -> Sh:
  pairn(isatom(a), a, b)

def cellsn(z: Bool) -> Bd:
  match z:
    case True{}:
      zero()
    case False{}:
      one()

def cellsb(a: Sh) -> Bd:
  match a:
    case Nm{u}:
      cellsn(iszero(u))
    case Sub{c, m}:
      c
    case Pr{x, y}:
      badd(one(), badd(cellsb(x), cellsb(y)))

def nodesb(a: Sh) -> Bd:
  match a:
    case Nm{u}:
      u
    case Sub{c, m}:
      m
    case Pr{x, y}:
      badd(one(), badd(nodesb(x), nodesb(y)))

# How long a datum of this shape is, read as a number.
def numb(a: Sh) -> Bd:
  match a:
    case Nm{u}:
      u
    case Sub{c, m}:
      m
    case Pr{x, y}:
      badd(one(), numb(y))

def addsh(a: Sh) -> Sh:
  match a:
    case Nm{u}:
      Nm{u}
    case Sub{c, m}:
      Nm{m}
    case Pr{x, y}:
      Nm{badd(numb(x), numb(y))}

def divsh(+l: Bd) -> Sh:
  Pr{Nm{l}, Nm{l}}

# The shape of the arithmetic o of a datum of shape a.
def prim(o: S.Op, +a: Sh) -> Sh:
  match o:
    case S.Add{}:
      addsh(a)
    case S.Sub{}:
      Nm{numb(lft(a))}
    case S.Mul{}:
      Nm{bmul(numb(lft(a)), numb(rgt(a)))}
    case S.Div{}:
      divsh(numb(lft(a)))
    case S.Lt{}:
      Nm{one()}
    case S.Eq{}:
      Nm{one()}
    case S.Bits{}:
      Nm{numb(a)}
    case S.Nodes{}:
      Nm{nodesb(a)}
    case S.Cells{}:
      Nm{cellsb(a)}

# A shape that holds what either holds.
def joinn(b: Sh, +w: Bool, +u: Bd) -> Sh:
  match b:
    case Nm{v}:
      Nm{bj(w, u, v)}
    case Sub{c, m}:
      Sub{bj(False{}, c, cellsn(iszero(u))), bj(w, m, u)}
    case Pr{x, y}:
      Pr{joinn(x, w, zero()), joinn(y, w, u)}

def joins(+w: Bool, +c: Bd, +m: Bd, b: Sh) -> Sh:
  match b:
    case Nm{+v}:
      Sub{bj(False{}, c, cellsn(iszero(v))), bj(w, m, v)}
    case Sub{c2, m2}:
      Sub{bj(False{}, c, c2), bj(w, m, m2)}
    case Pr{x, y}:
      Pr{joins(w, c, m, x), joins(w, c, m, y)}

def join(+w: Bool, a: Sh, b: Sh) -> Sh:
  match a:
    case Nm{u}:
      joinn(b, w, u)
    case Sub{c, m}:
      joins(w, c, m, b)
    case Pr{x, y}:
      match b:
        case Nm{+v}:
          Pr{joinn(x, w, zero()), joinn(y, w, v)}
        case Sub{+c, +m}:
          Pr{joins(w, c, m, x), joins(w, c, m, y)}
        case Pr{x2, y2}:
          Pr{join(w, x, x2), join(w, y, y2)}

# Whether all that a holds, b holds. True is sure.
def sleqn(b: Sh, +u: Bd) -> Bool:
  match b:
    case Nm{v}:
      bleq(u, v)
    case Sub{c, m}:
      Bool.and(bleq(cellsn(iszero(u)), c), bleq(u, m))
    case Pr{x, y}:
      Bool.and(sleqn(x, zero()), sleqn(y, u))

def sleqs(+c: Bd, +m: Bd, b: Sh) -> Bool:
  match b:
    case Nm{v}:
      False{}
    case Sub{c2, m2}:
      Bool.and(bleq(c, c2), bleq(m, m2))
    case Pr{x, y}:
      Bool.and(sleqs(c, m, x), sleqs(c, m, y))

def sleq(a: Sh, b: Sh) -> Bool:
  match a:
    case Nm{u}:
      sleqn(b, u)
    case Sub{c, m}:
      sleqs(c, m, b)
    case Pr{+x, +y}:
      match b:
        case Nm{v}:
          False{}
        case Sub{c, m}:
          Bool.and(bleq(cellsb(Pr{x, y}), c), bleq(nodesb(Pr{x, y}), m))
        case Pr{x2, y2}:
          Bool.and(sleq(x, x2), sleq(y, y2))

# A shape said again in other sizes: the sizes that are numbers stay, the
# others become c (for cells) and m (for nodes and numbers).
def keep(u: Bd, d: Bd) -> Bd:
  match u:
    case Top{}:
      d
    case Fin{e}:
      match e:
        case EK{k}:
          Fin{EK{k}}
        case EC{}:
          d
        case EM{}:
          d
        case EMax{x, y}:
          d
        case EAdd{x, y}:
          d
        case EMul{x, y}:
          d

def reb(a: Sh, +c: Bd, +m: Bd) -> Sh:
  match a:
    case Nm{u}:
      Nm{keep(u, m)}
    case Sub{c0, m0}:
      Sub{keep(c0, c), keep(m0, m)}
    case Pr{x, y}:
      Pr{reb(x, c, m), reb(y, c, m)}

# Costs
# -----

# The arithmetic o of (p d, q d).
def on(o: S.Op, p: S.T, q: S.T) -> S.T:
  S.Then{S.Both{p, q}, S.Prim{o}}

# The larger of a d and b d: (a - b) + b.
def maxt(a: S.T, b: S.T) -> S.T:
  S.Then{S.Both{a, b}, S.Then{S.Both{S.Prim{S.Sub{}}, S.Right{}}, S.Prim{S.Add{}}}}

# A cost: none known, a number, or a number and what a term answers on
# the datum the cost is asked of.
type Q is Data:
  Inf{}
  Kc{k: Nat}
  Tm{k: Nat, e: S.T}

def addt(k: Nat, e: S.T) -> S.T:
  match k:
    case 0n:
      e
    case 1n+p:
      on(S.Add{}, S.Lit{1n+p}, e)

def tm(q: Q) -> S.T:
  match q:
    case Inf{}:
      S.Lit{0n}
    case Kc{k}:
      S.Lit{k}
    case Tm{k, e}:
      addt(k, e)

def qadd(a: Q, b: Q) -> Q:
  match a:
    case Inf{}:
      Inf{}
    case Kc{i}:
      match b:
        case Inf{}:
          Inf{}
        case Kc{j}:
          Kc{Nat.add(i, j)}
        case Tm{j, f}:
          Tm{Nat.add(i, j), f}
    case Tm{i, e}:
      match b:
        case Inf{}:
          Inf{}
        case Kc{j}:
          Tm{Nat.add(i, j), e}
        case Tm{j, f}:
          Tm{Nat.add(i, j), on(S.Add{}, e, f)}

# max(i, j + e).
def qmaxk(le: Bool, i: Nat, j: Nat, e: S.T) -> Q:
  match le:
    case True{}:
      Tm{j, e}
    case False{}:
      Tm{0n, maxt(S.Lit{i}, addt(j, e))}

def qmax(a: Q, b: Q) -> Q:
  match a:
    case Inf{}:
      Inf{}
    case Kc{+i}:
      match b:
        case Inf{}:
          Inf{}
        case Kc{j}:
          Kc{Nat.max(i, j)}
        case Tm{+j, f}:
          qmaxk(Nat.is_le(i, j), i, j, f)
    case Tm{+i, e}:
      match b:
        case Inf{}:
          Inf{}
        case Kc{+j}:
          qmaxk(Nat.is_le(j, i), j, i, e)
        case Tm{j, f}:
          Tm{0n, maxt(addt(i, e), addt(j, f))}

def qmul(a: Q, b: Q) -> Q:
  match a:
    case Inf{}:
      Inf{}
    case Kc{i}:
      match b:
        case Inf{}:
          Inf{}
        case Kc{j}:
          Kc{Nat.mul(i, j)}
        case Tm{j, f}:
          Tm{0n, on(S.Mul{}, S.Lit{i}, addt(j, f))}
    case Tm{i, e}:
      match b:
        case Inf{}:
          Inf{}
        case Kc{j}:
          Tm{0n, on(S.Mul{}, addt(i, e), S.Lit{j})}
        case Tm{j, f}:
          Tm{0n, on(S.Mul{}, addt(i, e), addt(j, f))}

# a - b, and 0 where b is the larger.
def qsubk(le: Bool, i: Nat, j: Nat, f: S.T) -> Q:
  match le:
    case True{}:
      Kc{0n}
    case False{}:
      Tm{0n, on(S.Sub{}, S.Lit{i}, addt(j, f))}

def qsubt(le: Bool, +i: Nat, e: S.T, +j: Nat) -> Q:
  match le:
    case True{}:
      Tm{Nat.sub(i, j), e}
    case False{}:
      Tm{0n, on(S.Sub{}, addt(i, e), S.Lit{j})}

def qsub(a: Q, b: Q) -> Q:
  match a:
    case Inf{}:
      Inf{}
    case Kc{+i}:
      match b:
        case Inf{}:
          Inf{}
        case Kc{j}:
          Kc{Nat.sub(i, j)}
        case Tm{+j, f}:
          qsubk(Nat.is_le(i, j), i, j, f)
    case Tm{+i, e}:
      match b:
        case Inf{}:
          Inf{}
        case Kc{+j}:
          qsubt(Nat.is_le(j, i), i, e, j)
        case Tm{j, f}:
          Tm{0n, on(S.Sub{}, addt(i, e), addt(j, f))}

# The cost q, asked of what p answers.
def qafter(p: S.T, q: Q) -> Q:
  match q:
    case Inf{}:
      Inf{}
    case Kc{k}:
      Kc{k}
    case Tm{k, e}:
      Tm{k, S.Then{p, e}}

# a where c answers a pair, b where it answers the atom.
def qpickk(eq: Bool, c: S.T, i: Nat, j: Nat) -> Q:
  match eq:
    case True{}:
      Kc{i}
    case False{}:
      Tm{0n, S.If{c, S.Lit{i}, S.Lit{j}}}

def qpick(c: S.T, a: Q, b: Q) -> Q:
  match a:
    case Inf{}:
      Inf{}
    case Kc{+i}:
      match b:
        case Inf{}:
          Inf{}
        case Kc{+j}:
          qpickk(Nat.is_eq(i, j), c, i, j)
        case Tm{j, f}:
          Tm{0n, S.If{c, S.Lit{i}, addt(j, f)}}
    case Tm{i, e}:
      match b:
        case Inf{}:
          Inf{}
        case Kc{j}:
          Tm{0n, S.If{c, addt(i, e), S.Lit{j}}}
        case Tm{j, f}:
          Tm{0n, S.If{c, addt(i, e), addt(j, f)}}

# A size as a term: C and M are the cells and the nodes of the datum it is
# asked of.
def te(e: E) -> S.T:
  match e:
    case EK{k}:
      S.Lit{k}
    case EC{}:
      S.Prim{S.Cells{}}
    case EM{}:
      S.Prim{S.Nodes{}}
    case EMax{a, b}:
      maxt(te(a), te(b))
    case EAdd{a, b}:
      on(S.Add{}, te(a), te(b))
    case EMul{a, b}:
      on(S.Mul{}, te(a), te(b))

def qe(e: E) -> Q:
  match e:
    case EK{k}:
      Kc{k}
    case EC{}:
      Tm{0n, S.Prim{S.Cells{}}}
    case EM{}:
      Tm{0n, S.Prim{S.Nodes{}}}
    case EMax{a, b}:
      Tm{0n, maxt(te(a), te(b))}
    case EAdd{a, b}:
      Tm{0n, on(S.Add{}, te(a), te(b))}
    case EMul{a, b}:
      Tm{0n, on(S.Mul{}, te(a), te(b))}

def qb(b: Bd) -> Q:
  match b:
    case Top{}:
      Inf{}
    case Fin{e}:
      qe(e)

# The run on shapes
# -----------------

# What is known of the datum a term is about to run on: Ex, it is the
# very datum the costs are asked of, and has this shape whatever C and M
# are; Ab, it has this shape, in the C and M of the datum the costs are
# asked of.
type St is Data:
  Ex{s: Sh}
  Ab{a: Sh}

# What is known of a term's answer: OFlat, the term had no loop to here,
# and its answer is what it answers on the datum the costs are asked of.
type Out is Data:
  OFlat{s: Sh}
  OAbs{a: Sh}

# What a term costs: t its steps, m the cells its answer may keep
# (S.made), g how many more it holds at its peak (S.peak is no more than
# m + g); and o, its answer.
type R is Data:
  R{t: Q, m: Q, g: Q, o: Out}

def ro(r: R) -> Out:
  match r:
    case R{t, m, g, o}:
      o

def shof(st: St) -> Sh:
  match st:
    case Ex{s}:
      s
    case Ab{a}:
      a

def wrap(st: St, a: Sh) -> Out:
  match st:
    case Ex{s}:
      OFlat{a}
    case Ab{b}:
      OAbs{a}

# The shape of an answer, in the sizes of the datum the costs are asked
# of: what a part with no loop says holds in any sizes, so only what is a
# number stays of it.
def sh(o: Out) -> Sh:
  match o:
    case OFlat{s}:
      reb(s, Top{}, Top{})
    case OAbs{a}:
      a

def next(o: Out) -> St:
  match o:
    case OFlat{s}:
      Ex{s}
    case OAbs{a}:
      Ab{a}

def oboth(a: Out, b: Out) -> Out:
  match a:
    case OFlat{x}:
      match b:
        case OFlat{y}:
          OFlat{pair(x, y)}
        case OAbs{y}:
          OAbs{pair(reb(x, Top{}, Top{}), y)}
    case OAbs{x}:
      OAbs{pair(x, sh(b))}

# Both: its pair, and both halves held together.
def rboth(a: R, b: R) -> R:
  match a:
    case R{t, m, g, o}:
      match b:
        case R{t2, m2, g2, o2}:
          R{qadd(Kc{1n}, qadd(t, t2)), qadd(Kc{1n}, qadd(m, m2)), qadd(g, g2), oboth(o, o2)}

# After a part with no loop, the rest's answer is known in the sizes of
# the datum the part answered, which are not those of this one: only
# what is a number stays.
def othen(o: Out) -> Out:
  match o:
    case OFlat{s}:
      OFlat{s}
    case OAbs{a}:
      OAbs{reb(a, Top{}, Top{})}

# Then: the peak is the larger of the first part's, m + g, and what the
# first keeps beside the second's, m + (m2 + g2): that is
# (m + m2) + max(g - m2, g2).
def rthen(+f: S.T, a: R, b: R) -> R:
  match a:
    case R{t, m, g, o}:
      match o:
        case OFlat{s}:
          match b:
            case R{t2, m2, g2, o2}:
              +n2 = qafter(f, m2)
              R{qadd(Kc{1n}, qadd(t, qafter(f, t2))), qadd(m, n2), qmax(qsub(g, n2), qafter(f, g2)), othen(o2)}
        case OAbs{s}:
          match b:
            case R{t2, +m2, g2, o2}:
              R{qadd(Kc{1n}, qadd(t, t2)), qadd(m, m2), qmax(qsub(g, m2), g2), OAbs{sh(o2)}}

def qsel(o: Out, c: S.T, a: Q, b: Q) -> Q:
  match o:
    case OFlat{s}:
      qpick(c, a, b)
    case OAbs{s}:
      qmax(a, b)

def oif(c: Out, a: Out, b: Out) -> Out:
  match c:
    case OFlat{s}:
      match a:
        case OFlat{x}:
          match b:
            case OFlat{y}:
              OFlat{join(False{}, x, y)}
            case OAbs{y}:
              OAbs{join(False{}, reb(x, Top{}, Top{}), y)}
        case OAbs{x}:
          OAbs{join(False{}, x, sh(b))}
    case OAbs{s}:
      OAbs{join(False{}, sh(a), sh(b))}

# If: the branch taken is read off the datum where the condition has no
# loop; else the larger of the two is taken.
def rif(+f: S.T, c: R, a: R, b: R) -> R:
  match c:
    case R{t, m, g, +o}:
      match a:
        case R{t1, m1, g1, o1}:
          match b:
            case R{t2, m2, g2, o2}:
              +mm = qsel(o, f, m1, m2)
              R{qadd(Kc{1n}, qadd(t, qsel(o, f, t1, t2))), mm, qmax(qsub(qadd(m, g), mm), qsel(o, f, g1, g2)), oif(o, o1, o2)}

# The state a loop starts from. Where the datum is the very one the
# costs are asked of, the loop's C and M are those of that state.
def entry(st: St) -> Sh:
  match st:
    case Ex{s}:
      reb(rgt(s), Fin{EC{}}, Fin{EM{}})
    case Ab{a}:
      rgt(a)

# A loop: n its turns, c0 the cells of the state it starts from, cj those
# of a state after a turn, (t0, p0) the steps and the peak of a turn from
# the first state, (t2, p2) from a later one.
def loopr(n: Q, c0: Q, cj: Q, t0: Q, p0: Q, t2: Q, p2: Q, out: Sh) -> R:
  R{qadd(Kc{1n}, qmul(n, qadd(Kc{1n}, qmax(t0, t2)))), qmax(c0, cj), qmax(p0, p2), OAbs{out}}

def fuel() -> S.T:
  on(S.Add{}, S.Left{}, S.Drop{})

def riter(ok: Bool, st: St, +i0: Sh, r0: R, +j: Sh, r2: R) -> R:
  match ok:
    case False{}:
      R{Inf{}, Inf{}, Inf{}, OAbs{any()}}
    case True{}:
      match st:
        case Ex{s}:
          match r0:
            case R{t0, m0, g0, o0}:
              match r2:
                case R{t2, m2, g2, o2}:
                  loopr(Tm{0n, fuel()}, Tm{0n, S.Then{S.Right{}, S.Prim{S.Cells{}}}}, qafter(S.Right{}, qb(cellsb(j))), qafter(S.Right{}, t0), qafter(S.Right{}, qadd(m0, g0)), qafter(S.Right{}, t2), qafter(S.Right{}, qadd(m2, g2)), join(False{}, i0, j))
        case Ab{a}:
          match r0:
            case R{t0, m0, g0, o0}:
              match r2:
                case R{t2, m2, g2, o2}:
                  loopr(qb(numb(lft(a))), qb(cellsb(i0)), qb(cellsb(j)), t0, qadd(m0, g0), t2, qadd(m2, g2), join(False{}, i0, j))

# Sharing
# -------

# A Both whose two halves run the same term, each on a part of the datum
# (map over a tree), or where one half runs the other after a step (a
# range split in two): that term is run on shapes once, on a shape that
# holds what each half sees, and both halves use the one answer. So a
# tree of 2^k such halves is run on shapes k times, not 2^k.

def eqO(a: S.Op, b: S.Op) -> Bool:
  match a:
    case S.Add{}:
      match b:
        case S.Add{}:
          True{}
        case _:
          False{}
    case S.Sub{}:
      match b:
        case S.Sub{}:
          True{}
        case _:
          False{}
    case S.Mul{}:
      match b:
        case S.Mul{}:
          True{}
        case _:
          False{}
    case S.Div{}:
      match b:
        case S.Div{}:
          True{}
        case _:
          False{}
    case S.Lt{}:
      match b:
        case S.Lt{}:
          True{}
        case _:
          False{}
    case S.Eq{}:
      match b:
        case S.Eq{}:
          True{}
        case _:
          False{}
    case S.Bits{}:
      match b:
        case S.Bits{}:
          True{}
        case _:
          False{}
    case S.Nodes{}:
      match b:
        case S.Nodes{}:
          True{}
        case _:
          False{}
    case S.Cells{}:
      match b:
        case S.Cells{}:
          True{}
        case _:
          False{}

# Are two terms the same text.
def eqT(a: S.T, b: S.T) -> Bool:
  match a:
    case S.Same{}:
      match b:
        case S.Same{}:
          True{}
        case _:
          False{}
    case S.Drop{}:
      match b:
        case S.Drop{}:
          True{}
        case _:
          False{}
    case S.Left{}:
      match b:
        case S.Left{}:
          True{}
        case _:
          False{}
    case S.Right{}:
      match b:
        case S.Right{}:
          True{}
        case _:
          False{}
    case S.Both{p, q}:
      match b:
        case S.Both{p2, q2}:
          Bool.and(eqT(p, p2), eqT(q, q2))
        case _:
          False{}
    case S.Then{p, q}:
      match b:
        case S.Then{p2, q2}:
          Bool.and(eqT(p, p2), eqT(q, q2))
        case _:
          False{}
    case S.If{c, p, q}:
      match b:
        case S.If{c2, p2, q2}:
          Bool.and(eqT(c, c2), Bool.and(eqT(p, p2), eqT(q, q2)))
        case _:
          False{}
    case S.Iter{h}:
      match b:
        case S.Iter{h2}:
          eqT(h, h2)
        case _:
          False{}
    case S.Lit{k}:
      match b:
        case S.Lit{k2}:
          Nat.is_eq(k, k2)
        case _:
          False{}
    case S.Prim{o}:
      match b:
        case S.Prim{o2}:
          eqO(o, o2)
        case _:
          False{}

# A term that only takes a part of its datum.
def ispath(t: S.T) -> Bool:
  match t:
    case S.Same{}:
      True{}
    case S.Left{}:
      True{}
    case S.Right{}:
      True{}
    case _:
      False{}

# What the run on shapes says of such a term (as an does).
def apath(t: S.T, +st: St) -> R:
  match t:
    case S.Same{}:
      R{Kc{1n}, Kc{0n}, Kc{0n}, wrap(st, shof(st))}
    case S.Left{}:
      R{Kc{1n}, Kc{0n}, Kc{0n}, wrap(st, lft(shof(st)))}
    case S.Right{}:
      R{Kc{1n}, Kc{1n}, Kc{0n}, wrap(st, rgt(shof(st)))}
    case _:
      R{Inf{}, Inf{}, Inf{}, OAbs{any()}}

# One state that holds what each of two hold, where both are the datum
# the costs are asked of.
def jn(a: St, b: St) -> Maybe<&2, St>:
  match a:
    case Ex{x}:
      match b:
        case Ex{y}:
          Some{Ex{join(False{}, x, y)}}
        case Ab{y}:
          None{}
    case Ab{x}:
      None{}

type Plan is Data:
  PNo{}
  PTails{x: S.T, j: St}
  PWhole{j: St}

def ptk(ok: Bool, x: S.T, j: Maybe<&2, St>) -> Plan:
  match ok:
    case False{}:
      PNo{}
    case True{}:
      match j:
        case None{}:
          PNo{}
        case Some{s}:
          PTails{x, s}

def pwk(ok: Bool, j: Maybe<&2, St>) -> Plan:
  match ok:
    case False{}:
      PNo{}
    case True{}:
      match j:
        case None{}:
          PNo{}
        case Some{s}:
          PWhole{s}

def por(a: Plan, b: Plan) -> Plan:
  match a:
    case PNo{}:
      b
    case PTails{+x, j}:
      PTails{x, j}
    case PWhole{j}:
      PWhole{j}

# Both{p, Then{y, b}}, with sy what y's answer is: the halves are
# Then{x, a} and Then{y, b} with a and b the same, x and y parts of the
# datum (PTails); or p and b are the same (PWhole).
def ptails(p: S.T, +b: S.T, +st: St, +sy: St) -> Plan:
  match p:
    case S.Then{+x, a}:
      ptk(Bool.and(ispath(x), eqT(a, b)), x, jn(next(ro(apath(x, st))), sy))
    case _:
      PNo{}

def plan(+p: S.T, +b: S.T, +st: St, +sy: St) -> Plan:
  por(ptails(p, b, st, sy), pwk(eqT(p, b), jn(st, sy)))

def bq(pl: Plan, +y: S.T, +ry: R, +st: St, fp: St -> R, fb: St -> R) -> R:
  match pl:
    case PNo{}:
      rboth(fp(st), rthen(y, ry, fb(next(ro(ry)))))
    case PTails{+x, j}:
      +rt = fb(j)
      rboth(rthen(x, apath(x, st), rt), rthen(y, ry, rt))
    case PWhole{j}:
      +rp = fp(j)
      rboth(rp, rthen(y, ry, rp))

# The run of t on shapes.
def an(t: S.T, +st: St) -> R:
  match t:
    case S.Same{}:
      R{Kc{1n}, Kc{0n}, Kc{0n}, wrap(st, shof(st))}
    case S.Drop{}:
      R{Kc{1n}, Kc{0n}, Kc{0n}, wrap(st, Nm{zero()})}
    case S.Left{}:
      R{Kc{1n}, Kc{0n}, Kc{0n}, wrap(st, lft(shof(st)))}
    case S.Right{}:
      R{Kc{1n}, Kc{1n}, Kc{0n}, wrap(st, rgt(shof(st)))}
    case S.Both{+p, +q}:
      match q:
        case S.Then{+y, +b}:
          +ry = an(y, st)
          bq(plan(p, b, st, next(ro(ry))), y, ry, st, s => an(p, s), s => an(b, s))
        case +q2:
          rboth(an(p, st), an(q2, st))
    case S.Then{+p, q}:
      +rp = an(p, st)
      rthen(p, rp, an(q, next(ro(rp))))
    case S.If{+c, p, q}:
      rif(c, an(c, st), an(p, st), an(q, st))
    case S.Iter{+h}:
      +i0 = entry(st)
      +r0 = an(h, Ab{i0})
      +i1 = rgt(sh(ro(r0)))
      +j = join(True{}, i1, rgt(sh(ro(an(h, Ab{i1})))))
      +r2 = an(h, Ab{j})
      riter(sleq(rgt(sh(ro(r2))), j), st, i0, r0, j, r2)
    case S.Lit{k}:
      R{Kc{1n}, Kc{1n}, Kc{0n}, wrap(st, Nm{Fin{EK{k}}})}
    case S.Prim{+o}:
      R{Kc{1n}, Kc{S.gives(o)}, Kc{0n}, wrap(st, prim(o, shof(st)))}

# The bound
# ---------

# (steps, cells): the cells are the datum's and the most held beside.
def term(t: Q, p: Q) -> S.T:
  S.Both{tm(t), on(S.Add{}, S.Prim{S.Cells{}}, tm(p))}

def closed(flat: Bool, b: S.T) -> Maybe<&2, S.T>:
  match flat:
    case True{}:
      Some{b}
    case False{}:
      None{}

def check(+b: S.T) -> Maybe<&2, S.T>:
  closed(isz(S.loops(b)), b)

def fin(t: Q, p: Q) -> Maybe<&2, S.T>:
  match t:
    case Inf{}:
      None{}
    case Kc{k}:
      match p:
        case Inf{}:
          None{}
        case Kc{j}:
          check(term(Kc{k}, Kc{j}))
        case Tm{j, f}:
          check(term(Kc{k}, Tm{j, f}))
    case Tm{k, e}:
      match p:
        case Inf{}:
          None{}
        case Kc{j}:
          check(term(Tm{k, e}, Kc{j}))
        case Tm{j, f}:
          check(term(Tm{k, e}, Tm{j, f}))

def result(r: R) -> Maybe<&2, S.T>:
  match r:
    case R{t, m, g, o}:
      fin(t, qadd(m, g))

def bound(t: S.T) -> Maybe<&2, S.T>:
  result(an(t, Ex{any()}))
