import Base
import ../Spec.bend as S
import ./Bound.bend as B
import ./Law.bend as W
import ./Surface.bend as X

# How newtel keeps a datum.
#
# A number is one cell, whatever its value: Num{n}. Any other pair is a
# Cons, and carries its three sizes, so that reading it as a number, its
# nodes and its cells are one step each, as the model prices them:
#   len    the length of its right spine (S.num)
#   nodes  its pairs, all of them (S.nodes)
#   cells  what it takes to hold (S.cells)
# A datum has one form only: a Cons is never a number. `pair` is the only
# way a pair is made, and it keeps that.
type Val is Data:
  Num{n: Nat}
  Cons{len: Nat, nodes: Nat, cells: Nat, a: Val, b: Val}

# 0 of 0, 1 of the rest: the cells of a number.
def unit(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      1n

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def nat(v: Val) -> Nat:
  match v:
    case Num{n}:
      n
    case Cons{l, s, c, a, b}:
      l

def vnodes(v: Val) -> Nat:
  match v:
    case Num{n}:
      n
    case Cons{l, s, c, a, b}:
      s

def vcells(v: Val) -> Nat:
  match v:
    case Num{n}:
      unit(n)
    case Cons{l, s, c, a, b}:
      c

def num(n: Nat) -> Val:
  Num{n}

# The pair of two values. (0, a number) is the next number.
def pair(x: Val, y: Val) -> Val:
  match x y:
    case Num{0n} Num{m}:
      Num{1n+m}
    case Num{0n} Cons{+l, +s, +c, a, b}:
      Cons{1n+l, 1n+s, 1n+c, Num{0n}, Cons{l, s, c, a, b}}
    case Num{1n++p} Num{+m}:
      Cons{1n+m, 2n+Nat.add(p, m), 2n+unit(m), Num{1n+p}, Num{m}}
    case Num{1n++p} Cons{+l, +s, +c, a, b}:
      Cons{1n+l, 2n+Nat.add(p, s), 2n+c, Num{1n+p}, Cons{l, s, c, a, b}}
    case Cons{+k, +t, +d, e, f} Num{+m}:
      Cons{1n+m, 1n+Nat.add(t, m), 1n+Nat.add(d, unit(m)), Cons{k, t, d, e, f}, Num{m}}
    case Cons{+k, +t, +d, e, f} Cons{+l, +s, +c, a, b}:
      Cons{1n+l, 1n+Nat.add(t, s), 1n+Nat.add(d, c), Cons{k, t, d, e, f}, Cons{l, s, c, a, b}}

def val(d: S.D) -> Val:
  match d:
    case S.Atom{}:
      Num{0n}
    case S.Pair{a, b}:
      pair(val(a), val(b))

def data(v: Val) -> S.D:
  match v:
    case Num{n}:
      S.nat(n)
    case Cons{l, s, c, a, b}:
      S.Pair{data(a), data(b)}

def left(v: Val) -> Val:
  match v:
    case Num{n}:
      Num{0n}
    case Cons{l, s, c, a, b}:
      a

def right(v: Val) -> Val:
  match v:
    case Num{n}:
      Num{pred(n)}
    case Cons{l, s, c, a, b}:
      b

# Is it a pair: is it true.
def yes(v: Val) -> Bool:
  match v:
    case Num{0n}:
      False{}
    case Num{1n+p}:
      True{}
    case Cons{l, s, c, a, b}:
      True{}

def truth(c: Bool) -> Val:
  match c:
    case True{}:
      Num{1n}
    case False{}:
      Num{0n}

# The binary digits of n, by halving: as many steps as the answer.
def bits.go(f: Nat, +n: Nat) -> Nat:
  match f n:
    case 0n _:
      0n
    case 1n+g 0n:
      0n
    case 1n+g 1n+m:
      1n+bits.go(g, Nat.div(n, 2n))

def bits(+n: Nat) -> Nat:
  bits.go(n, n)

# The arithmetic o of the numbers x and y.
def arith(o: S.Op, +x: Nat, +y: Nat) -> Val:
  match o:
    case S.Add{}:
      Num{Nat.add(x, y)}
    case S.Sub{}:
      Num{Nat.sub(x, y)}
    case S.Mul{}:
      Num{Nat.mul(x, y)}
    case S.Div{}:
      pair(Num{Nat.div(x, y)}, Num{Nat.mod(x, y)})
    case S.Lt{}:
      truth(Nat.is_lt(x, y))
    case S.Eq{}:
      truth(Nat.is_eq(x, y))
    case S.Bits{}:
      Num{0n}
    case S.Nodes{}:
      Num{0n}
    case S.Cells{}:
      Num{0n}

def binary(o: S.Op, v: Val) -> Val:
  match v:
    case Num{n}:
      arith(o, 0n, pred(n))
    case Cons{l, s, c, a, b}:
      arith(o, nat(a), nat(b))

def op(o: S.Op, v: Val) -> Val:
  match o:
    case S.Bits{}:
      Num{bits(nat(v))}
    case S.Nodes{}:
      Num{vnodes(v)}
    case S.Cells{}:
      Num{vcells(v)}
    case S.Add{}:
      binary(S.Add{}, v)
    case S.Sub{}:
      binary(S.Sub{}, v)
    case S.Mul{}:
      binary(S.Mul{}, v)
    case S.Div{}:
      binary(S.Div{}, v)
    case S.Lt{}:
      binary(S.Lt{}, v)
    case S.Eq{}:
      binary(S.Eq{}, v)

# Numbers in registers
# --------------------

# A loop whose state is one number, or a pair of two, need not make a
# value each turn: its turns run on registers. What a term answers, read
# as a number, is then a G: the arithmetic o of two operands, and c more.
# An operand is one of the three numbers of the datum (X its left, Y its
# right, Z itself, each read as a number), its own constant (K), or 0 (O).
type Ar is Data:
  Plus{}
  Minus{}
  Times{}
  Less{}
  Equal{}

type Sel is Data:
  X{}
  Y{}
  Z{}
  K{}
  O{}

type G is Data:
  Bad{}
  G{o: Ar, a: Sel, ka: Nat, b: Sel, kb: Nat, c: Nat}

def sel(s: Sel, k: Nat, x: Nat, y: Nat, z: Nat) -> Nat:
  match s:
    case X{}:
      x
    case Y{}:
      y
    case Z{}:
      z
    case K{}:
      k
    case O{}:
      0n

def unitb(c: Bool) -> Nat:
  match c:
    case True{}:
      1n
    case False{}:
      0n

def ar(o: Ar, p: Nat, q: Nat) -> Nat:
  match o:
    case Plus{}:
      Nat.add(p, q)
    case Minus{}:
      Nat.sub(p, q)
    case Times{}:
      Nat.mul(p, q)
    case Less{}:
      unitb(Nat.is_lt(p, q))
    case Equal{}:
      unitb(Nat.is_eq(p, q))

def calc(o: Ar, a: Sel, ka: Nat, b: Sel, kb: Nat, c: Nat, +x: Nat, +y: Nat, +z: Nat) -> Nat:
  Nat.add(c, ar(o, sel(a, ka, x, y, z), sel(b, kb, x, y, z)))

def pos(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      True{}

def gsucc(g: G) -> G:
  match g:
    case Bad{}:
      Bad{}
    case G{o, a, ka, b, kb, c}:
      G{o, a, ka, b, kb, 1n+c}

def gprim(o: S.Op, a: Sel, ka: Nat, b: Sel, kb: Nat) -> G:
  match o:
    case S.Add{}:
      G{Plus{}, a, ka, b, kb, 0n}
    case S.Sub{}:
      G{Minus{}, a, ka, b, kb, 0n}
    case S.Mul{}:
      G{Times{}, a, ka, b, kb, 0n}
    case S.Lt{}:
      G{Less{}, a, ka, b, kb, 0n}
    case S.Eq{}:
      G{Equal{}, a, ka, b, kb, 0n}
    case _:
      Bad{}

# A G that is one operand alone, 0 + it: the operand.
type Opd is Data:
  NoOpd{}
  Opd{s: Sel, k: Nat}

def gop(g: G) -> Opd:
  match g:
    case Bad{}:
      NoOpd{}
    case G{o, a, ka, b, kb, c}:
      match o:
        case Plus{}:
          match a:
            case O{}:
              match c:
                case 0n:
                  Opd{b, kb}
                case 1n+p:
                  NoOpd{}
            case _:
              NoOpd{}
        case _:
          NoOpd{}

# o of two operands.
def gjoin(p: Opd, q: Opd, o: S.Op) -> G:
  match p:
    case NoOpd{}:
      Bad{}
    case Opd{a, ka}:
      match q:
        case NoOpd{}:
          Bad{}
        case Opd{b, kb}:
          gprim(o, a, ka, b, kb)

def gthen(q: S.T, a: G, b: G) -> G:
  match q:
    case S.Prim{o}:
      gjoin(gop(a), gop(b), o)
    case _:
      Bad{}

# What t answers, as a number: num(mean(t, d)) is calc of it on the three
# numbers of d, whatever d is. Bad where this does not say.
def gval(t: S.T) -> G:
  match t:
    case S.Same{}:
      G{Plus{}, O{}, 0n, Z{}, 0n, 0n}
    case S.Drop{}:
      G{Plus{}, O{}, 0n, O{}, 0n, 0n}
    case S.Left{}:
      G{Plus{}, O{}, 0n, X{}, 0n, 0n}
    case S.Right{}:
      G{Plus{}, O{}, 0n, Y{}, 0n, 0n}
    case S.Lit{k}:
      G{Plus{}, O{}, 0n, K{}, k, 0n}
    case S.Prim{o}:
      gprim(o, X{}, 0n, Y{}, 0n)
    case S.Both{p, q}:
      gsucc(gval(q))
    case S.Then{p, q}:
      match p:
        case S.Both{a, b}:
          gthen(q, gval(a), gval(b))
        case _:
          Bad{}
    case _:
      Bad{}

def isdrop(t: S.T) -> Bool:
  match t:
    case S.Drop{}:
      True{}
    case _:
      False{}

def notdiv(o: S.Op) -> Bool:
  match o:
    case S.Div{}:
      False{}
    case _:
      True{}

# Does t always answer a number.
def isnum(t: S.T) -> Bool:
  match t:
    case S.Drop{}:
      True{}
    case S.Lit{k}:
      True{}
    case S.Prim{o}:
      notdiv(o)
    case S.Both{p, q}:
      Bool.and(isdrop(p), isnum(q))
    case S.Then{p, q}:
      isnum(q)
    case S.If{c, p, q}:
      Bool.and(isnum(p), isnum(q))
    case _:
      False{}

def iszero(t: S.T) -> Bool:
  match t:
    case S.Drop{}:
      True{}
    case S.Left{}:
      True{}
    case _:
      False{}

# Does t answer a number on every number.
def isnumz(t: S.T) -> Bool:
  match t:
    case S.Same{}:
      True{}
    case S.Left{}:
      True{}
    case S.Right{}:
      True{}
    case S.Drop{}:
      True{}
    case S.Lit{k}:
      True{}
    case S.Prim{o}:
      notdiv(o)
    case S.Both{p, q}:
      Bool.and(iszero(p), isnumz(q))
    case S.Then{p, q}:
      isnum(q)
    case S.If{c, p, q}:
      Bool.and(isnumz(p), isnumz(q))
    case _:
      False{}

def gif(c: Bool, g: G) -> G:
  match c:
    case True{}:
      g
    case False{}:
      Bad{}

# The turns of a loop on two numbers. x and y are its state (x, y), g
# whether it goes on, and the three Gs say go, x and y of the next.
def spinp(n: Nat,
  +o: Ar, +a: Sel, +ka: Nat, +b: Sel, +kb: Nat, +c: Nat,
  +o1: Ar, +a1: Sel, +ka1: Nat, +b1: Sel, +kb1: Nat, +c1: Nat,
  +o2: Ar, +a2: Sel, +ka2: Nat, +b2: Sel, +kb2: Nat, +c2: Nat,
  g: Bool, +x: Nat, +y: Nat) -> Val:
  match n:
    case 0n:
      pair(Num{x}, Num{y})
    case 1n+m:
      match g:
        case False{}:
          pair(Num{x}, Num{y})
        case True{}:
          spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2,
            pos(calc(o, a, ka, b, kb, c, x, y, 1n+y)),
            calc(o1, a1, ka1, b1, kb1, c1, x, y, 1n+y),
            calc(o2, a2, ka2, b2, kb2, c2, x, y, 1n+y))

# Its first turn, from any state: x, y and z are the three numbers of it.
def startp(m: Nat, +g: G, +g1: G, +g2: G, +x: Nat, +y: Nat, +z: Nat) -> Val:
  match g g1 g2:
    case G{o, a, ka, b, kb, c} G{o1, a1, ka1, b1, kb1, c1} G{o2, a2, ka2, b2, kb2, c2}:
      spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2,
        pos(calc(o, a, ka, b, kb, c, x, y, z)),
        calc(o1, a1, ka1, b1, kb1, c1, x, y, z),
        calc(o2, a2, ka2, b2, kb2, c2, x, y, z))
    case _ _ _:
      Num{0n}

# The turns of a loop on one number, z.
def spinz(n: Nat,
  +o: Ar, +a: Sel, +ka: Nat, +b: Sel, +kb: Nat, +c: Nat,
  +o1: Ar, +a1: Sel, +ka1: Nat, +b1: Sel, +kb1: Nat, +c1: Nat,
  g: Bool, +z: Nat) -> Val:
  match n:
    case 0n:
      Num{z}
    case 1n+m:
      match g:
        case False{}:
          Num{z}
        case True{}:
          spinz(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1,
            pos(calc(o, a, ka, b, kb, c, 0n, pred(z), z)),
            calc(o1, a1, ka1, b1, kb1, c1, 0n, pred(z), z))

def startz(n: Nat, +g: G, +g1: G, z: Nat) -> Val:
  match g g1:
    case G{o, a, ka, b, kb, c} G{o1, a1, ka1, b1, kb1, c1}:
      spinz(n, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, True{}, z)
    case _ _:
      Num{0n}

# Code
# ----

# A term made ready to run. The forms of the core, and:
#   Fork   a Both whose two halves are each heavy: `many` runs them side
#          by side
#   If     the test, then Pick on what it answered
#   Enter  a loop's start: its fuel read, once
#   Bin    the arithmetic o of what p and q answer: no pair is made
#   Path   a half of a half: a, then b (true is the left)
#   Loop   a loop's turns
#   Turn   the turns of a loop whose body is Both{g, f}: no pair is made
#   SpinP  the turns of a loop on two numbers, in registers
#   SpinZ  the turns of a loop on one number, where the state is one;
#          else those of `slow`
# h, where a form has it: is there a loop inside (is it heavy).
type Code is Data:
  Bin{h: Bool, o: S.Op, p: Code, q: Code}
  Path{a: Bool, b: Bool}
  Same{}
  Drop{}
  Left{}
  Right{}
  Lit{k: Nat}
  Prim{o: S.Op}
  Both{h: Bool, p: Code, q: Code}
  Then{h: Bool, p: Code, q: Code}
  If{h: Bool, c: Code, s: Code}
  Pick{p: Code, q: Code}
  Enter{l: Code}
  Loop{h: Code}
  Turn{g: Code, f: Code}
  SpinP{g: G, x: G, y: G}
  SpinZ{g: G, f: G, slow: Code}
  Fork{p: Code, q: Code}

def heavy(c: Code) -> Bool:
  match c:
    case Both{h, p, q}:
      h
    case Then{h, p, q}:
      h
    case If{h, c, s}:
      h
    case Enter{l}:
      True{}
    case Bin{h, o, p, q}:
      h
    case Fork{p, q}:
      True{}
    case _:
      False{}

# A Both: a Fork where both halves are heavy.
def both(hp: Bool, hq: Bool, p: Code, q: Code) -> Code:
  match hp hq:
    case True{} True{}:
      Fork{p, q}
    case True{} False{}:
      Both{True{}, p, q}
    case False{} True{}:
      Both{True{}, p, q}
    case False{} False{}:
      Both{False{}, p, q}

def mkboth(+p: Code, +q: Code) -> Code:
  both(heavy(p), heavy(q), p, q)

# Is o an arithmetic of two numbers.
def isbin(o: S.Op) -> Bool:
  match o:
    case S.Bits{}:
      False{}
    case S.Nodes{}:
      False{}
    case S.Cells{}:
      False{}
    case _:
      True{}

def fuse(bin: Bool, +h: Bool, o: S.Op, p: Code, q: Code) -> Code:
  match bin:
    case True{}:
      Bin{h, o, p, q}
    case False{}:
      Then{h, Both{h, p, q}, Prim{o}}

# p, then q. Two shapes are made one form: the arithmetic of a Both (a
# Bin: its pair is not made), and a half of a half (a Path).
def mkthen(p: Code, +q: Code) -> Code:
  match p:
    case Both{+h, a, b}:
      match q:
        case Prim{+o}:
          fuse(isbin(o), h, o, a, b)
        case +q:
          Then{Bool.or(h, heavy(q)), Both{h, a, b}, q}
    case Left{}:
      match q:
        case Left{}:
          Path{True{}, True{}}
        case Right{}:
          Path{True{}, False{}}
        case +q:
          Then{heavy(q), Left{}, q}
    case Right{}:
      match q:
        case Left{}:
          Path{False{}, True{}}
        case Right{}:
          Path{False{}, False{}}
        case +q:
          Then{heavy(q), Right{}, q}
    case +p:
      Then{Bool.or(heavy(p), heavy(q)), p, q}

def mkif(+c: Code, +p: Code, +q: Code) -> Code:
  If{Bool.or(heavy(c), Bool.or(heavy(p), heavy(q))), c, Pick{p, q}}

# The turns of a loop of body c, where c makes a pair: no pair is made.
def turn(c: Code) -> Code:
  match c:
    case Both{h, p, q}:
      Turn{p, q}
    case Fork{p, q}:
      Turn{p, q}
    case +c:
      Loop{c}

def loopz(+gg: G, +gz: G, slow: Code) -> Code:
  match gz:
    case Bad{}:
      slow
    case G{o1, a1, ka1, b1, kb1, c1}:
      SpinZ{gg, G{o1, a1, ka1, b1, kb1, c1}, slow}

# The turns of a loop of body Both{g, f}: on registers where the Gs say
# so (gx and gy of a pair of numbers, else gz of one number), else slow.
def loop(+gg: G, +gx: G, +gy: G, +gz: G, slow: Code) -> Code:
  match gg:
    case Bad{}:
      slow
    case G{o, a, ka, b, kb, c}:
      match gx:
        case Bad{}:
          loopz(G{o, a, ka, b, kb, c}, gz, slow)
        case G{o1, a1, ka1, b1, kb1, c1}:
          match gy:
            case Bad{}:
              loopz(G{o, a, ka, b, kb, c}, gz, slow)
            case G{o2, a2, ka2, b2, kb2, c2}:
              SpinP{G{o, a, ka, b, kb, c}, G{o1, a1, ka1, b1, kb1, c1}, G{o2, a2, ka2, b2, kb2, c2}}

# The turns of the loop of body h, whose code is slow.
def turns(h: S.T, slow: Code) -> Code:
  match h:
    case S.Both{+g, f}:
      match f:
        case S.Both{+p, +q}:
          loop(gval(g), gif(isnum(p), gval(p)), gif(isnum(q), gval(q)), gif(isnumz(S.Both{p, q}), gval(S.Both{p, q})), turn(slow))
        case +f:
          loop(gval(g), Bad{}, Bad{}, gif(isnumz(f), gval(f)), turn(slow))
    case _:
      Loop{slow}

def compile(t: S.T) -> Code:
  match t:
    case S.Same{}:
      Same{}
    case S.Drop{}:
      Drop{}
    case S.Left{}:
      Left{}
    case S.Right{}:
      Right{}
    case S.Both{p, q}:
      mkboth(compile(p), compile(q))
    case S.Then{p, q}:
      mkthen(compile(p), compile(q))
    case S.If{c, p, q}:
      mkif(compile(c), compile(p), compile(q))
    case S.Iter{+h}:
      Enter{turns(h, compile(h))}
    case S.Lit{k}:
      Lit{k}
    case S.Prim{o}:
      Prim{o}

# c on v. par: may a Fork's halves run side by side. n and g are a
# loop's: the turns it has left, and whether it goes on; and g is a
# Pick's: what the test answered.
# A half: the left where a is true, else the right.
def half(a: Bool, v: Val) -> Val:
  match a:
    case True{}:
      left(v)
    case False{}:
      right(v)

def run(+c: Code, +par: Bool, n: Nat, g: Bool, +v: Val) -> Val:
  match c:
    case Same{}:
      v
    case Drop{}:
      Num{0n}
    case Left{}:
      left(v)
    case Right{}:
      right(v)
    case Lit{k}:
      Num{k}
    case Prim{o}:
      op(o, v)
    case Both{h, p, q}:
      pair(run(p, par, 0n, True{}, v), run(q, par, 0n, True{}, v))
    case Then{h, p, q}:
      run(q, par, 0n, True{}, run(p, par, 0n, True{}, v))
    case If{h, c, s}:
      run(s, par, 0n, yes(run(c, par, 0n, True{}, v)), v)
    case Pick{p, q}:
      match g:
        case True{}:
          run(p, par, 0n, True{}, v)
        case False{}:
          run(q, par, 0n, True{}, v)
    case Enter{l}:
      run(l, par, nat(left(v)), yes(left(v)), right(v))
    case Loop{h}:
      match n:
        case 0n:
          v
        case 1n+m:
          match g:
            case True{}:
              +r = run(h, par, 0n, True{}, v)
              run(c, par, m, yes(left(r)), right(r))
            case False{}:
              v
    case Turn{p, q}:
      match n:
        case 0n:
          v
        case 1n+m:
          match g:
            case True{}:
              run(c, par, m, yes(run(p, par, 0n, True{}, v)), run(q, par, 0n, True{}, v))
            case False{}:
              v
    case SpinP{gg, gx, gy}:
      match n:
        case 0n:
          v
        case 1n+m:
          match g:
            case True{}:
              startp(m, gg, gx, gy, nat(left(v)), nat(right(v)), nat(v))
            case False{}:
              v
    case SpinZ{gg, gf, slow}:
      match n:
        case 0n:
          v
        case 1n+m:
          match g:
            case True{}:
              match v:
                case Num{z}:
                  startz(1n+m, gg, gf, z)
                case Cons{l, s, k, a, b}:
                  run(slow, par, 1n+m, True{}, Cons{l, s, k, a, b})
            case False{}:
              v
    case Bin{h, o, p, q}:
      arith(o, nat(run(p, par, 0n, True{}, v)), nat(run(q, par, 0n, True{}, v)))
    case Path{a, b}:
      half(b, half(a, v))
    case Fork{p, q}:
      match par:
        case True{}:
          a b = run(p, par, 0n, True{}, v) run(q, par, 0n, True{}, v)
          pair(a, b)
        case False{}:
          pair(run(p, par, 0n, True{}, v), run(q, par, 0n, True{}, v))

def one(c: Code, v: Val) -> Val:
  run(c, False{}, 0n, True{}, v)

def many(c: Code, v: Val) -> Val:
  run(c, True{}, 0n, True{}, v)

# The counted run
# ---------------

# The term as it is, one form of code for each of its own: what the
# counted run goes through.
def plain(t: S.T) -> Code:
  match t:
    case S.Same{}:
      Same{}
    case S.Drop{}:
      Drop{}
    case S.Left{}:
      Left{}
    case S.Right{}:
      Right{}
    case S.Both{p, q}:
      Both{False{}, plain(p), plain(q)}
    case S.Then{p, q}:
      Then{False{}, plain(p), plain(q)}
    case S.If{c, p, q}:
      If{False{}, plain(c), Pick{plain(p), plain(q)}}
    case S.Iter{h}:
      Enter{Loop{plain(h)}}
    case S.Lit{k}:
      Lit{k}
    case S.Prim{o}:
      Prim{o}

# What a counted run answers: the value, the steps (S.time), the cells
# the answer may keep (S.made) and the most held at once (S.peak).
type Res is Data:
  Res{v: Val, time: Nat, made: Nat, peak: Nat}

def rv(r: Res) -> Val:
  match r:
    case Res{v, t, m, p}:
      v

def rt(r: Res) -> Nat:
  match r:
    case Res{v, t, m, p}:
      t

def rm(r: Res) -> Nat:
  match r:
    case Res{v, t, m, p}:
      m

def rp(r: Res) -> Nat:
  match r:
    case Res{v, t, m, p}:
      p

def rboth(a: Res, b: Res) -> Res:
  match a b:
    case Res{v, t, m, p} Res{w, u, n, q}:
      Res{pair(v, w), 1n+Nat.add(t, u), 1n+Nat.add(m, n), 1n+Nat.add(p, q)}

def rthen(a: Res, b: Res) -> Res:
  match a b:
    case Res{v, t, +m, p} Res{w, u, n, q}:
      Res{w, 1n+Nat.add(t, u), Nat.add(m, n), Nat.max(p, Nat.add(m, q))}

def rif(a: Res, b: Res) -> Res:
  match a b:
    case Res{v, t, m, p} Res{w, u, n, q}:
      Res{w, 1n+Nat.add(t, u), n, Nat.max(p, q)}

# A loop's end, on the state v: ta the steps of its turns, pa their peak.
def rend(ta: Nat, pa: Nat, +v: Val) -> Res:
  Res{v, Nat.add(ta, 1n), vcells(v), Nat.max(pa, vcells(v))}

# The counted run of c on v. n and g as in run; ta and pa are a loop's:
# the steps and the peak of the turns it has run.
def count(+c: Code, n: Nat, g: Bool, ta: Nat, pa: Nat, +v: Val) -> Res:
  match c:
    case Same{}:
      Res{v, 1n, 0n, 0n}
    case Drop{}:
      Res{Num{0n}, 1n, 0n, 0n}
    case Left{}:
      Res{left(v), 1n, 0n, 0n}
    case Right{}:
      Res{right(v), 1n, 1n, 1n}
    case Lit{k}:
      Res{Num{k}, 1n, 1n, 1n}
    case Prim{+o}:
      Res{op(o, v), 1n, S.gives(o), S.gives(o)}
    case Both{h, p, q}:
      rboth(count(p, 0n, True{}, 0n, 0n, v), count(q, 0n, True{}, 0n, 0n, v))
    case Then{h, p, q}:
      +r = count(p, 0n, True{}, 0n, 0n, v)
      rthen(r, count(q, 0n, True{}, 0n, 0n, rv(r)))
    case If{h, c, s}:
      +r = count(c, 0n, True{}, 0n, 0n, v)
      rif(r, count(s, 0n, yes(rv(r)), 0n, 0n, v))
    case Pick{p, q}:
      match g:
        case True{}:
          count(p, 0n, True{}, 0n, 0n, v)
        case False{}:
          count(q, 0n, True{}, 0n, 0n, v)
    case Enter{l}:
      count(l, nat(left(v)), yes(left(v)), 0n, 0n, right(v))
    case Loop{h}:
      match n:
        case 0n:
          rend(ta, pa, v)
        case 1n+m:
          match g:
            case True{}:
              +r = count(h, 0n, True{}, 0n, 0n, v)
              count(c, m, yes(left(rv(r))), Nat.add(ta, 1n+rt(r)), Nat.max(pa, Nat.add(vcells(v), rp(r))), right(rv(r)))
            case False{}:
              rend(ta, pa, v)
    case _:
      Res{v, 0n, 0n, 0n}

def steps(t: S.T, v: Val) -> Nat:
  rt(count(plain(t), 0n, True{}, 0n, 0n, v))

def cells(t: S.T, +v: Val) -> Nat:
  Nat.add(vcells(v), rp(count(plain(t), 0n, True{}, 0n, 0n, v)))

def bound(t: S.T) -> Maybe<&2, S.T>:
  B.bound(t)

def build(text: String) -> Result<&2, &2, String, S.Built>:
  W.seal(X.parse(text))
