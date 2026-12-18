import Base
import ./Spec.bend as S
import ./impl/Newtel.bend as I
import ./impl/Bound.bend as B
import ./impl/Law.bend as W
import ./LAWS.bend as L
import ./impl/Surface.bend as X

# The proofs of newtel's laws (LAWS.bend). Each law is proved by the def
# of its name, `L.name`; the lemmas before it are what it leans on.
# `bend PROOF.bend --verdict` is the gate.

# Values
# ------

law data_pair:
  for x: I.Val
  for y: I.Val
  {I.data(I.pair(x, y)) == S.Pair{I.data(x), I.data(y)} : S.D}

def data_pair(x, y):
  match x y:
    case I.Num{0n} I.Num{m}:
      {==}
    case I.Num{0n} I.Cons{l, s, c, a, b}:
      {==}
    case I.Num{1n+p} I.Num{m}:
      {==}
    case I.Num{1n+p} I.Cons{l, s, c, a, b}:
      {==}
    case I.Cons{k, t, d, e, f} I.Num{m}:
      {==}
    case I.Cons{k, t, d, e, f} I.Cons{l, s, c, a, b}:
      {==}

def L.whole(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      %L.whole(a) : {I.data(I.pair(I.val(a), I.val(b))) == S.Pair{_, b} : S.D}
      %L.whole(b) : {I.data(I.pair(I.val(a), I.val(b))) == S.Pair{I.data(I.val(a)), _} : S.D}
      data_pair(I.val(a), I.val(b))

def L.number(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      %L.number(p) : {I.Num{1n+p} == I.pair(I.Num{0n}, _) : I.Val}
      {==}

def L.pair(x, y):
  {==}

law nat_pair:
  for x: I.Val
  for y: I.Val
  {I.nat(I.pair(x, y)) == 1n+I.nat(y) : Nat}

def nat_pair(x, y):
  match x y:
    case I.Num{0n} I.Num{m}:
      {==}
    case I.Num{0n} I.Cons{l, s, c, a, b}:
      {==}
    case I.Num{1n+p} I.Num{m}:
      {==}
    case I.Num{1n+p} I.Cons{l, s, c, a, b}:
      {==}
    case I.Cons{k, t, d, e, f} I.Num{m}:
      {==}
    case I.Cons{k, t, d, e, f} I.Cons{l, s, c, a, b}:
      {==}

def L.length(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      %L.length(b) : {I.nat(I.pair(I.val(a), I.val(b))) == 1n+_ : Nat}
      nat_pair(I.val(a), I.val(b))

# What follows from a falsehood.
def Is(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

law tf:
  for -A: Type
  for e: {True{} == False{} : Bool}
  A

def tf(A, e):
  Empty.absurd(A, (%e : Is(_); Unit{}))

law ft:
  for -A: Type
  for e: {False{} == True{} : Bool}
  A

def ft(A, e):
  Empty.absurd(A, (%Equal.sym(Bool, False{}, True{}, e) : Is(_); Unit{}))

# Arithmetic
# ----------

law add_zero_r:
  for +a: Nat
  {Nat.add(a, 0n) == a : Nat}

def add_zero_r(a):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %add_zero_r(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

law add_succ_r:
  for +a: Nat
  for +b: Nat
  {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}

def add_succ_r(a, b):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %add_succ_r(p, b) : {1n+Nat.add(p, 1n+b) == 1n+_ : Nat}
      {==}

law num_nat:
  for +n: Nat
  {S.num(S.nat(n)) == n : Nat}

def num_nat(n):
  match n:
    case 0n:
      {==}
    case 1n++p:
      %num_nat(p) : {1n+S.num(S.nat(p)) == 1n+_ : Nat}
      {==}

# Halving is dividing by two.
law half_go:
  for +n: Nat
  for +d: Nat
  {Pair.fst(Nat, Nat, Nat.divmod.go(n, 1n, d, 0n)) == Nat.add(S.half(n), d) : Nat}

def half_go(n, d):
  match n:
    case 0n:
      {==}
    case 1n++p:
      match p:
        case 0n:
          {==}
        case 1n++q:
          %add_succ_r(S.half(q), d) : {Pair.fst(Nat, Nat, Nat.divmod.go(q, 1n, 1n+d, 0n)) == _ : Nat}
          half_go(q, 1n+d)

law half_div:
  for +n: Nat
  {Nat.div(n, 2n) == S.half(n) : Nat}

def half_div(n):
  %add_zero_r(S.half(n)) : {Nat.div(n, 2n) == _ : Nat}
  half_go(n, 0n)

law bits_go:
  for +f: Nat
  for +n: Nat
  {I.bits.go(f, n) == S.bits.go(f, n) : Nat}

def bits_go(f, n):
  match f n:
    case 0n _:
      {==}
    case 1n++g 0n:
      {==}
    case 1n++g 1n++m:
      %bits_go(g, S.half(1n+m)) : {1n+I.bits.go(g, Nat.div(1n+m, 2n)) == 1n+_ : Nat}
      %half_div(1n+m) : {1n+I.bits.go(g, Nat.div(1n+m, 2n)) == 1n+I.bits.go(g, _) : Nat}
      {==}

# Values, again
# -------------

law left_pair:
  for x: I.Val
  for y: I.Val
  {I.left(I.pair(x, y)) == x : I.Val}

def left_pair(x, y):
  match x y:
    case I.Num{0n} I.Num{m}:
      {==}
    case I.Num{0n} I.Cons{l, s, c, a, b}:
      {==}
    case I.Num{1n+p} I.Num{m}:
      {==}
    case I.Num{1n+p} I.Cons{l, s, c, a, b}:
      {==}
    case I.Cons{k, t, d, e, f} I.Num{m}:
      {==}
    case I.Cons{k, t, d, e, f} I.Cons{l, s, c, a, b}:
      {==}

law right_pair:
  for x: I.Val
  for y: I.Val
  {I.right(I.pair(x, y)) == y : I.Val}

def right_pair(x, y):
  match x y:
    case I.Num{0n} I.Num{m}:
      {==}
    case I.Num{0n} I.Cons{l, s, c, a, b}:
      {==}
    case I.Num{1n+p} I.Num{m}:
      {==}
    case I.Num{1n+p} I.Cons{l, s, c, a, b}:
      {==}
    case I.Cons{k, t, d, e, f} I.Num{m}:
      {==}
    case I.Cons{k, t, d, e, f} I.Cons{l, s, c, a, b}:
      {==}

law yes_pair:
  for x: I.Val
  for y: I.Val
  {I.yes(I.pair(x, y)) == True{} : Bool}

def yes_pair(x, y):
  match x y:
    case I.Num{0n} I.Num{m}:
      {==}
    case I.Num{0n} I.Cons{l, s, c, a, b}:
      {==}
    case I.Num{1n+p} I.Num{m}:
      {==}
    case I.Num{1n+p} I.Cons{l, s, c, a, b}:
      {==}
    case I.Cons{k, t, d, e, f} I.Num{m}:
      {==}
    case I.Cons{k, t, d, e, f} I.Cons{l, s, c, a, b}:
      {==}

law nodes_pair:
  for x: I.Val
  for y: I.Val
  {I.vnodes(I.pair(x, y)) == 1n+Nat.add(I.vnodes(x), I.vnodes(y)) : Nat}

def nodes_pair(x, y):
  match x y:
    case I.Num{0n} I.Num{m}:
      {==}
    case I.Num{0n} I.Cons{l, s, c, a, b}:
      {==}
    case I.Num{1n+p} I.Num{m}:
      {==}
    case I.Num{1n+p} I.Cons{l, s, c, a, b}:
      {==}
    case I.Cons{k, t, d, e, f} I.Num{m}:
      {==}
    case I.Cons{k, t, d, e, f} I.Cons{l, s, c, a, b}:
      {==}

# Is the value the atom; is it a number.
def zerov(v: I.Val) -> Bool:
  match v:
    case I.Num{0n}:
      True{}
    case I.Num{1n+p}:
      False{}
    case I.Cons{l, s, c, a, b}:
      False{}

def numv(v: I.Val) -> Bool:
  match v:
    case I.Num{n}:
      True{}
    case I.Cons{l, s, c, a, b}:
      False{}

law cells_pair:
  for x: I.Val
  for y: I.Val
  {I.vcells(I.pair(x, y)) == S.choose(Nat, Bool.and(zerov(x), numv(y)), 1n, 1n+Nat.add(I.vcells(x), I.vcells(y))) : Nat}

def cells_pair(x, y):
  match x y:
    case I.Num{0n} I.Num{m}:
      {==}
    case I.Num{0n} I.Cons{l, s, c, a, b}:
      {==}
    case I.Num{1n+p} I.Num{m}:
      {==}
    case I.Num{1n+p} I.Cons{l, s, c, a, b}:
      {==}
    case I.Cons{k, t, d, e, f} I.Num{m}:
      {==}
    case I.Cons{k, t, d, e, f} I.Cons{l, s, c, a, b}:
      {==}

law numv_pair:
  for x: I.Val
  for y: I.Val
  {numv(I.pair(x, y)) == Bool.and(zerov(x), numv(y)) : Bool}

def numv_pair(x, y):
  match x y:
    case I.Num{0n} I.Num{m}:
      {==}
    case I.Num{0n} I.Cons{l, s, c, a, b}:
      {==}
    case I.Num{1n+p} I.Num{m}:
      {==}
    case I.Num{1n+p} I.Cons{l, s, c, a, b}:
      {==}
    case I.Cons{k, t, d, e, f} I.Num{m}:
      {==}
    case I.Cons{k, t, d, e, f} I.Cons{l, s, c, a, b}:
      {==}

law zerov_pair:
  for x: I.Val
  for y: I.Val
  {zerov(I.pair(x, y)) == False{} : Bool}

def zerov_pair(x, y):
  match x y:
    case I.Num{0n} I.Num{m}:
      {==}
    case I.Num{0n} I.Cons{l, s, c, a, b}:
      {==}
    case I.Num{1n+p} I.Num{m}:
      {==}
    case I.Num{1n+p} I.Cons{l, s, c, a, b}:
      {==}
    case I.Cons{k, t, d, e, f} I.Num{m}:
      {==}
    case I.Cons{k, t, d, e, f} I.Cons{l, s, c, a, b}:
      {==}

law zerov_val:
  for +d: S.D
  {zerov(I.val(d)) == Bool.not(S.yes(d)) : Bool}

def zerov_val(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      zerov_pair(I.val(a), I.val(b))

# A value is a number where its datum is one.
law numv_val:
  for +d: S.D
  {numv(I.val(d)) == S.numeral(d) : Bool}

def numv_val(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      match a:
        case S.Atom{}:
          %numv_val(b) : {numv(I.pair(I.Num{0n}, I.val(b))) == _ : Bool}
          numv_pair(I.Num{0n}, I.val(b))
        case S.Pair{+x, +y}:
          %zerov_pair(I.val(x), I.val(y)) : {numv(I.pair(I.pair(I.val(x), I.val(y)), I.val(b))) == Bool.and(_, numv(I.val(b))) : Bool}
          numv_pair(I.pair(I.val(x), I.val(y)), I.val(b))

law cells_val:
  for +d: S.D
  {I.vcells(I.val(d)) == S.cells(d) : Nat}

def cells_val(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      %cells_val(a) : {I.vcells(I.pair(I.val(a), I.val(b))) == S.choose(Nat, S.numeral(S.Pair{a, b}), 1n, 1n+Nat.add(_, S.cells(b))) : Nat}
      %cells_val(b) : {I.vcells(I.pair(I.val(a), I.val(b))) == S.choose(Nat, S.numeral(S.Pair{a, b}), 1n, 1n+Nat.add(I.vcells(I.val(a)), _)) : Nat}
      %numv_val(S.Pair{a, b}) : {I.vcells(I.pair(I.val(a), I.val(b))) == S.choose(Nat, _, 1n, 1n+Nat.add(I.vcells(I.val(a)), I.vcells(I.val(b)))) : Nat}
      %Equal.sym(Bool, numv(I.pair(I.val(a), I.val(b))), Bool.and(zerov(I.val(a)), numv(I.val(b))), numv_pair(I.val(a), I.val(b))) : {I.vcells(I.pair(I.val(a), I.val(b))) == S.choose(Nat, _, 1n, 1n+Nat.add(I.vcells(I.val(a)), I.vcells(I.val(b)))) : Nat}
      cells_pair(I.val(a), I.val(b))

law nodes_val:
  for +d: S.D
  {I.vnodes(I.val(d)) == S.nodes(d) : Nat}

def nodes_val(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      %nodes_val(a) : {I.vnodes(I.pair(I.val(a), I.val(b))) == 1n+Nat.add(_, S.nodes(b)) : Nat}
      %nodes_val(b) : {I.vnodes(I.pair(I.val(a), I.val(b))) == 1n+Nat.add(I.vnodes(I.val(a)), _) : Nat}
      nodes_pair(I.val(a), I.val(b))

law left_val:
  for d: S.D
  {I.left(I.val(d)) == I.val(S.left(d)) : I.Val}

def left_val(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      left_pair(I.val(a), I.val(b))

law right_val:
  for d: S.D
  {I.right(I.val(d)) == I.val(S.right(d)) : I.Val}

def right_val(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      right_pair(I.val(a), I.val(b))

law yes_val:
  for d: S.D
  {I.yes(I.val(d)) == S.yes(d) : Bool}

def yes_val(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      yes_pair(I.val(a), I.val(b))

law truth_val:
  for c: Bool
  {I.truth(c) == I.val(S.truth(c)) : I.Val}

def truth_val(c):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# The number of the left of a value, and of its right.
law nat_left:
  for +d: S.D
  {I.nat(I.left(I.val(d))) == S.num(S.left(d)) : Nat}

def nat_left(d):
  %L.length(S.left(d)) : {I.nat(I.left(I.val(d))) == _ : Nat}
  %left_val(d) : {I.nat(I.left(I.val(d))) == I.nat(_) : Nat}
  {==}

law nat_right:
  for +d: S.D
  {I.nat(I.right(I.val(d))) == S.num(S.right(d)) : Nat}

def nat_right(d):
  %L.length(S.right(d)) : {I.nat(I.right(I.val(d))) == _ : Nat}
  %right_val(d) : {I.nat(I.right(I.val(d))) == I.nat(_) : Nat}
  {==}

law binary_eq:
  for o: S.Op
  for v: I.Val
  {I.binary(o, v) == I.arith(o, I.nat(I.left(v)), I.nat(I.right(v))) : I.Val}

def binary_eq(o, v):
  match v:
    case I.Num{n}:
      {==}
    case I.Cons{l, s, c, a, b}:
      {==}

law binary_val:
  for +o: S.Op
  for +d: S.D
  {I.binary(o, I.val(d)) == I.arith(o, S.num(S.left(d)), S.num(S.right(d))) : I.Val}

def binary_val(o, d):
  %nat_left(d) : {I.binary(o, I.val(d)) == I.arith(o, _, S.num(S.right(d))) : I.Val}
  %nat_right(d) : {I.binary(o, I.val(d)) == I.arith(o, I.nat(I.left(I.val(d))), _) : I.Val}
  binary_eq(o, I.val(d))

# Arithmetic is the model's.
law op_val:
  for +o: S.Op
  for +d: S.D
  {I.op(o, I.val(d)) == I.val(S.op(o, d)) : I.Val}

def op_val(o, d):
  match o:
    case S.Add{}:
      %L.number(Nat.add(S.num(S.left(d)), S.num(S.right(d)))) : {I.binary(S.Add{}, I.val(d)) == _ : I.Val}
      binary_val(S.Add{}, d)
    case S.Sub{}:
      %L.number(Nat.sub(S.num(S.left(d)), S.num(S.right(d)))) : {I.binary(S.Sub{}, I.val(d)) == _ : I.Val}
      binary_val(S.Sub{}, d)
    case S.Mul{}:
      %L.number(Nat.mul(S.num(S.left(d)), S.num(S.right(d)))) : {I.binary(S.Mul{}, I.val(d)) == _ : I.Val}
      binary_val(S.Mul{}, d)
    case S.Div{}:
      %L.number(Nat.div(S.num(S.left(d)), S.num(S.right(d)))) : {I.binary(S.Div{}, I.val(d)) == I.pair(_, I.val(S.nat(Nat.mod(S.num(S.left(d)), S.num(S.right(d)))))) : I.Val}
      %L.number(Nat.mod(S.num(S.left(d)), S.num(S.right(d)))) : {I.binary(S.Div{}, I.val(d)) == I.pair(I.Num{Nat.div(S.num(S.left(d)), S.num(S.right(d)))}, _) : I.Val}
      binary_val(S.Div{}, d)
    case S.Lt{}:
      %truth_val(Nat.is_lt(S.num(S.left(d)), S.num(S.right(d)))) : {I.binary(S.Lt{}, I.val(d)) == _ : I.Val}
      binary_val(S.Lt{}, d)
    case S.Eq{}:
      %truth_val(Nat.is_eq(S.num(S.left(d)), S.num(S.right(d)))) : {I.binary(S.Eq{}, I.val(d)) == _ : I.Val}
      binary_val(S.Eq{}, d)
    case S.Bits{}:
      %L.number(S.bits(S.num(d))) : {I.Num{I.bits(I.nat(I.val(d)))} == _ : I.Val}
      %L.length(d) : {I.Num{I.bits(I.nat(I.val(d)))} == I.Num{S.bits(_)} : I.Val}
      %bits_go(I.nat(I.val(d)), I.nat(I.val(d))) : {I.Num{I.bits(I.nat(I.val(d)))} == I.Num{_} : I.Val}
      {==}
    case S.Nodes{}:
      %L.number(S.nodes(d)) : {I.Num{I.vnodes(I.val(d))} == _ : I.Val}
      %nodes_val(d) : {I.Num{I.vnodes(I.val(d))} == I.Num{_} : I.Val}
      {==}
    case S.Cells{}:
      %L.number(S.cells(d)) : {I.Num{I.vcells(I.val(d))} == _ : I.Val}
      %cells_val(d) : {I.Num{I.vcells(I.val(d))} == I.Num{_} : I.Val}
      {==}

# Answers
# -------

# A loop that has ended answers its state, whatever fuel is left.
law stop_atom:
  for +h: S.T
  for n: S.D
  {S.mean.go(S.Iter{h}, n, S.Atom{}) == S.Atom{} : S.D}

def stop_atom(h, n):
  match n:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      stop_atom(h, b)

law stop_pair:
  for +h: S.T
  for n: S.D
  for +s: S.D
  {S.mean.go(S.Iter{h}, n, S.Pair{S.Atom{}, s}) == s : S.D}

def stop_pair(h, n, s):
  match n:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      stop_pair(h, b, s)

# A Both's code, Fork or not, makes the pair of what its halves answer.
law both_ok2:
  for hp: Bool
  for hq: Bool
  for par: Bool
  for -p: I.Code
  for -q: I.Code
  for -v: I.Val
  {I.run(I.both(hp, hq, p, q), par, 0n, True{}, v) == I.pair(I.run(p, par, 0n, True{}, v), I.run(q, par, 0n, True{}, v)) : I.Val}

def both_ok2(hp, hq, par, p, q, v):
  match hp hq:
    case True{} True{}:
      match par:
        case True{}:
          {==}
        case False{}:
          {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# A Pick takes the half its test chose.
law pick_ok:
  for -par: Bool
  for -p: I.Code
  for -q: I.Code
  for -v: I.Val
  for x: S.D
  for -mp: S.D
  for -mq: S.D
  for ep: {I.run(p, par, 0n, True{}, v) == I.val(mp) : I.Val}
  for eq: {I.run(q, par, 0n, True{}, v) == I.val(mq) : I.Val}
  {I.run(I.Pick{p, q}, par, 0n, S.yes(x), v) == I.val(S.pick(S.D, x, mp, mq)) : I.Val}

def pick_ok(par, p, q, v, x, mp, mq, ep, eq):
  match x:
    case S.Atom{}:
      eq
    case S.Pair{a, b}:
      ep

# Then
# ----

# The code of a Then answers what its second part does on what its first
# answers: also where the two were made one form (a Bin, a Path).
law mkthen_ok:
  for +par: Bool
  for +p: I.Code
  for +q: I.Code
  for +v: I.Val
  {I.run(q, par, 0n, True{}, I.run(p, par, 0n, True{}, v)) == I.run(I.mkthen(p, q), par, 0n, True{}, v) : I.Val}

def mkthen_ok(par, p, q, v):
  match p:
    case I.Same{}:
      {==}
    case I.Drop{}:
      {==}
    case I.Left{}:
      match q:
        case I.Same{}:
          {==}
        case I.Drop{}:
          {==}
        case I.Left{}:
          {==}
        case I.Right{}:
          {==}
        case I.Lit{k}:
          {==}
        case I.Prim{o}:
          {==}
        case I.Both{h1, p1, q1}:
          {==}
        case I.Then{h1, p1, q1}:
          {==}
        case I.If{h1, c1, s1}:
          {==}
        case I.Pick{p1, q1}:
          {==}
        case I.Enter{l1}:
          {==}
        case I.Loop{h1}:
          {==}
        case I.Turn{g1, f1}:
          {==}
        case I.SpinP{g1, x1, y1}:
          {==}
        case I.SpinZ{g1, f1, s1}:
          {==}
        case I.Fork{p1, q1}:
          {==}
        case I.Bin{h1, o1, p1, q1}:
          {==}
        case I.Path{a1, b1}:
          {==}
    case I.Right{}:
      match q:
        case I.Same{}:
          {==}
        case I.Drop{}:
          {==}
        case I.Left{}:
          {==}
        case I.Right{}:
          {==}
        case I.Lit{k}:
          {==}
        case I.Prim{o}:
          {==}
        case I.Both{h1, p1, q1}:
          {==}
        case I.Then{h1, p1, q1}:
          {==}
        case I.If{h1, c1, s1}:
          {==}
        case I.Pick{p1, q1}:
          {==}
        case I.Enter{l1}:
          {==}
        case I.Loop{h1}:
          {==}
        case I.Turn{g1, f1}:
          {==}
        case I.SpinP{g1, x1, y1}:
          {==}
        case I.SpinZ{g1, f1, s1}:
          {==}
        case I.Fork{p1, q1}:
          {==}
        case I.Bin{h1, o1, p1, q1}:
          {==}
        case I.Path{a1, b1}:
          {==}
    case I.Lit{k}:
      {==}
    case I.Prim{o}:
      {==}
    case I.Both{h, +a, +b}:
      match q:
        case I.Same{}:
          {==}
        case I.Drop{}:
          {==}
        case I.Left{}:
          {==}
        case I.Right{}:
          {==}
        case I.Lit{k}:
          {==}
        case I.Prim{o}:
          match o:
            case S.Add{}:
              %left_pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)) : {I.binary(S.Add{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v))) == I.arith(S.Add{}, I.nat(_), I.nat(I.run(b, par, 0n, True{}, v))) : I.Val}
              %right_pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)) : {I.binary(S.Add{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v))) == I.arith(S.Add{}, I.nat(I.left(I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)))), I.nat(_)) : I.Val}
              binary_eq(S.Add{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)))
            case S.Sub{}:
              %left_pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)) : {I.binary(S.Sub{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v))) == I.arith(S.Sub{}, I.nat(_), I.nat(I.run(b, par, 0n, True{}, v))) : I.Val}
              %right_pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)) : {I.binary(S.Sub{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v))) == I.arith(S.Sub{}, I.nat(I.left(I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)))), I.nat(_)) : I.Val}
              binary_eq(S.Sub{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)))
            case S.Mul{}:
              %left_pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)) : {I.binary(S.Mul{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v))) == I.arith(S.Mul{}, I.nat(_), I.nat(I.run(b, par, 0n, True{}, v))) : I.Val}
              %right_pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)) : {I.binary(S.Mul{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v))) == I.arith(S.Mul{}, I.nat(I.left(I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)))), I.nat(_)) : I.Val}
              binary_eq(S.Mul{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)))
            case S.Div{}:
              %left_pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)) : {I.binary(S.Div{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v))) == I.arith(S.Div{}, I.nat(_), I.nat(I.run(b, par, 0n, True{}, v))) : I.Val}
              %right_pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)) : {I.binary(S.Div{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v))) == I.arith(S.Div{}, I.nat(I.left(I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)))), I.nat(_)) : I.Val}
              binary_eq(S.Div{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)))
            case S.Lt{}:
              %left_pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)) : {I.binary(S.Lt{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v))) == I.arith(S.Lt{}, I.nat(_), I.nat(I.run(b, par, 0n, True{}, v))) : I.Val}
              %right_pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)) : {I.binary(S.Lt{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v))) == I.arith(S.Lt{}, I.nat(I.left(I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)))), I.nat(_)) : I.Val}
              binary_eq(S.Lt{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)))
            case S.Eq{}:
              %left_pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)) : {I.binary(S.Eq{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v))) == I.arith(S.Eq{}, I.nat(_), I.nat(I.run(b, par, 0n, True{}, v))) : I.Val}
              %right_pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)) : {I.binary(S.Eq{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v))) == I.arith(S.Eq{}, I.nat(I.left(I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)))), I.nat(_)) : I.Val}
              binary_eq(S.Eq{}, I.pair(I.run(a, par, 0n, True{}, v), I.run(b, par, 0n, True{}, v)))
            case S.Bits{}:
              {==}
            case S.Nodes{}:
              {==}
            case S.Cells{}:
              {==}
        case I.Both{h1, p1, q1}:
          {==}
        case I.Then{h1, p1, q1}:
          {==}
        case I.If{h1, c1, s1}:
          {==}
        case I.Pick{p1, q1}:
          {==}
        case I.Enter{l1}:
          {==}
        case I.Loop{h1}:
          {==}
        case I.Turn{g1, f1}:
          {==}
        case I.SpinP{g1, x1, y1}:
          {==}
        case I.SpinZ{g1, f1, s1}:
          {==}
        case I.Fork{p1, q1}:
          {==}
        case I.Bin{h1, o1, p1, q1}:
          {==}
        case I.Path{a1, b1}:
          {==}
    case I.Then{h1, p1, q1}:
      {==}
    case I.If{h1, c1, s1}:
      {==}
    case I.Pick{p1, q1}:
      {==}
    case I.Enter{l1}:
      {==}
    case I.Loop{h1}:
      {==}
    case I.Turn{g1, f1}:
      {==}
    case I.SpinP{g1, x1, y1}:
      {==}
    case I.SpinZ{g1, f1, s1}:
      {==}
    case I.Fork{p1, q1}:
      {==}
    case I.Bin{h1, o1, p1, q1}:
      {==}
    case I.Path{a1, b1}:
      {==}

# Numbers in registers
# --------------------

law nat_num:
  for +n: Nat
  {n == S.num(S.nat(n)) : Nat}

def nat_num(n):
  match n:
    case 0n:
      {==}
    case 1n++p:
      %nat_num(p) : {1n+p == 1n+_ : Nat}
      {==}

law unitb_truth:
  for c: Bool
  {I.unitb(c) == S.num(S.truth(c)) : Nat}

def unitb_truth(c):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

law yes_pos:
  for d: S.D
  {I.pos(S.num(d)) == S.yes(d) : Bool}

def yes_pos(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      {==}

law numeral_nat:
  for n: Nat
  {S.numeral(S.nat(n)) == True{} : Bool}

def numeral_nat(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      numeral_nat(p)

law numeral_truth:
  for c: Bool
  {S.numeral(S.truth(c)) == True{} : Bool}

def numeral_truth(c):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

law and_l:
  for x: Bool
  for -y: Bool
  for e: {Bool.and(x, y) == True{} : Bool}
  {x == True{} : Bool}

def and_l(x, y, e):
  match x:
    case True{}:
      {==}
    case False{}:
      e

law and_r:
  for x: Bool
  for -y: Bool
  for e: {Bool.and(x, y) == True{} : Bool}
  {y == True{} : Bool}

def and_r(x, y, e):
  match x:
    case True{}:
      e
    case False{}:
      ft({y == True{} : Bool}, e)

# A number's value is Num of it.
law numval:
  for d: S.D
  for e: {S.numeral(d) == True{} : Bool}
  {I.Num{S.num(d)} == I.val(d) : I.Val}

def numval(d, e):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, +b}:
      match a:
        case S.Atom{}:
          %numval(b, e) : {I.Num{1n+S.num(b)} == I.pair(I.Num{0n}, _) : I.Val}
          {==}
        case S.Pair{x, y}:
          ft({I.Num{1n+S.num(b)} == I.val(S.Pair{S.Pair{x, y}, b}) : I.Val}, e)

# Of a number: its left is the atom, its right the number before.
law left_atom:
  for d: S.D
  for e: {S.numeral(d) == True{} : Bool}
  {S.Atom{} == S.left(d) : S.D}

def left_atom(d, e):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      match a:
        case S.Atom{}:
          {==}
        case S.Pair{x, y}:
          ft({S.Atom{} == S.Pair{x, y} : S.D}, e)

law numl:
  for d: S.D
  for e: {S.numeral(d) == True{} : Bool}
  {0n == S.num(S.left(d)) : Nat}

def numl(d, e):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      match a:
        case S.Atom{}:
          {==}
        case S.Pair{x, y}:
          ft({0n == 1n+S.num(y) : Nat}, e)

law numr:
  for d: S.D
  for e: {S.numeral(d) == True{} : Bool}
  {I.pred(S.num(d)) == S.num(S.right(d)) : Nat}

def numr(d, e):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      {==}

law num_left:
  for d: S.D
  for e: {S.numeral(d) == True{} : Bool}
  {S.numeral(S.left(d)) == True{} : Bool}

def num_left(d, e):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      match a:
        case S.Atom{}:
          {==}
        case S.Pair{x, y}:
          ft({S.numeral(S.Pair{x, y}) == True{} : Bool}, e)

law num_right:
  for d: S.D
  for e: {S.numeral(d) == True{} : Bool}
  {S.numeral(S.right(d)) == True{} : Bool}

def num_right(d, e):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      match a:
        case S.Atom{}:
          e
        case S.Pair{x, y}:
          ft({S.numeral(b) == True{} : Bool}, e)

law pick_num:
  for x: S.D
  for -p: S.D
  for -q: S.D
  for ep: {S.numeral(p) == True{} : Bool}
  for eq: {S.numeral(q) == True{} : Bool}
  {S.numeral(S.pick(S.D, x, p, q)) == True{} : Bool}

def pick_num(x, p, q, ep, eq):
  match x:
    case S.Atom{}:
      eq
    case S.Pair{a, b}:
      ep

# What a G says: of the three numbers of d, the number t answers.
def Good(g: I.G, t: S.T, +d: S.D) -> Type:
  match g:
    case I.Bad{}:
      Unit
    case I.G{o, a, ka, b, kb, c}:
      {I.calc(o, a, ka, b, kb, c, S.num(S.left(d)), S.num(S.right(d)), S.num(d)) == S.num(S.mean(t, d)) : Nat}

def GoodOp(p: I.Opd, t: S.T, +d: S.D) -> Type:
  match p:
    case I.NoOpd{}:
      Unit
    case I.Opd{s, k}:
      {I.sel(s, k, S.num(S.left(d)), S.num(S.right(d)), S.num(d)) == S.num(S.mean(t, d)) : Nat}

law gop_ok:
  for g: I.G
  for -t: S.T
  for -d: S.D
  for h: Good(g, t, d)
  GoodOp(I.gop(g), t, d)

def gop_ok(g, t, d, h):
  match g:
    case I.Bad{}:
      Unit{}
    case I.G{o, a, ka, b, kb, c}:
      match o:
        case I.Plus{}:
          match a:
            case I.X{}:
              Unit{}
            case I.Y{}:
              Unit{}
            case I.Z{}:
              Unit{}
            case I.K{}:
              Unit{}
            case I.O{}:
              match c:
                case 0n:
                  h
                case 1n+p:
                  Unit{}
        case I.Minus{}:
          Unit{}
        case I.Times{}:
          Unit{}
        case I.Less{}:
          Unit{}
        case I.Equal{}:
          Unit{}

law gprim_ok:
  for o: S.Op
  for -a: I.Sel
  for -ka: Nat
  for -b: I.Sel
  for -kb: Nat
  for +ta: S.T
  for +tb: S.T
  for +d: S.D
  for ha: {I.sel(a, ka, S.num(S.left(d)), S.num(S.right(d)), S.num(d)) == S.num(S.mean(ta, d)) : Nat}
  for hb: {I.sel(b, kb, S.num(S.left(d)), S.num(S.right(d)), S.num(d)) == S.num(S.mean(tb, d)) : Nat}
  Good(I.gprim(o, a, ka, b, kb), S.Then{S.Both{ta, tb}, S.Prim{o}}, d)

def gprim_ok(o, a, ka, b, kb, ta, tb, d, ha, hb):
  match o:
    case S.Add{}:
      -sa = I.sel(a, ka, S.num(S.left(d)), S.num(S.right(d)), S.num(d))
      -sb = I.sel(b, kb, S.num(S.left(d)), S.num(S.right(d)), S.num(d))
      -ma = S.num(S.mean(ta, d))
      -mb = S.num(S.mean(tb, d))
      %nat_num(Nat.add(S.num(S.mean(ta, d)), S.num(S.mean(tb, d)))) : {Nat.add(sa, sb) == _ : Nat}
      %ha : {Nat.add(sa, sb) == Nat.add(_, mb) : Nat}
      %hb : {Nat.add(sa, sb) == Nat.add(sa, _) : Nat}
      {==}
    case S.Sub{}:
      -sa = I.sel(a, ka, S.num(S.left(d)), S.num(S.right(d)), S.num(d))
      -sb = I.sel(b, kb, S.num(S.left(d)), S.num(S.right(d)), S.num(d))
      -ma = S.num(S.mean(ta, d))
      -mb = S.num(S.mean(tb, d))
      %nat_num(Nat.sub(S.num(S.mean(ta, d)), S.num(S.mean(tb, d)))) : {Nat.sub(sa, sb) == _ : Nat}
      %ha : {Nat.sub(sa, sb) == Nat.sub(_, mb) : Nat}
      %hb : {Nat.sub(sa, sb) == Nat.sub(sa, _) : Nat}
      {==}
    case S.Mul{}:
      -sa = I.sel(a, ka, S.num(S.left(d)), S.num(S.right(d)), S.num(d))
      -sb = I.sel(b, kb, S.num(S.left(d)), S.num(S.right(d)), S.num(d))
      -ma = S.num(S.mean(ta, d))
      -mb = S.num(S.mean(tb, d))
      %nat_num(Nat.mul(S.num(S.mean(ta, d)), S.num(S.mean(tb, d)))) : {Nat.mul(sa, sb) == _ : Nat}
      %ha : {Nat.mul(sa, sb) == Nat.mul(_, mb) : Nat}
      %hb : {Nat.mul(sa, sb) == Nat.mul(sa, _) : Nat}
      {==}
    case S.Div{}:
      Unit{}
    case S.Lt{}:
      -sa = I.sel(a, ka, S.num(S.left(d)), S.num(S.right(d)), S.num(d))
      -sb = I.sel(b, kb, S.num(S.left(d)), S.num(S.right(d)), S.num(d))
      -ma = S.num(S.mean(ta, d))
      -mb = S.num(S.mean(tb, d))
      %unitb_truth(Nat.is_lt(S.num(S.mean(ta, d)), S.num(S.mean(tb, d)))) : {I.unitb(Nat.is_lt(sa, sb)) == _ : Nat}
      %ha : {I.unitb(Nat.is_lt(sa, sb)) == I.unitb(Nat.is_lt(_, mb)) : Nat}
      %hb : {I.unitb(Nat.is_lt(sa, sb)) == I.unitb(Nat.is_lt(sa, _)) : Nat}
      {==}
    case S.Eq{}:
      -sa = I.sel(a, ka, S.num(S.left(d)), S.num(S.right(d)), S.num(d))
      -sb = I.sel(b, kb, S.num(S.left(d)), S.num(S.right(d)), S.num(d))
      -ma = S.num(S.mean(ta, d))
      -mb = S.num(S.mean(tb, d))
      %unitb_truth(Nat.is_eq(S.num(S.mean(ta, d)), S.num(S.mean(tb, d)))) : {I.unitb(Nat.is_eq(sa, sb)) == _ : Nat}
      %ha : {I.unitb(Nat.is_eq(sa, sb)) == I.unitb(Nat.is_eq(_, mb)) : Nat}
      %hb : {I.unitb(Nat.is_eq(sa, sb)) == I.unitb(Nat.is_eq(sa, _)) : Nat}
      {==}
    case S.Bits{}:
      Unit{}
    case S.Nodes{}:
      Unit{}
    case S.Cells{}:
      Unit{}

law gjoin_ok:
  for p: I.Opd
  for q: I.Opd
  for o: S.Op
  for +ta: S.T
  for +tb: S.T
  for +d: S.D
  for ha: GoodOp(p, ta, d)
  for hb: GoodOp(q, tb, d)
  Good(I.gjoin(p, q, o), S.Then{S.Both{ta, tb}, S.Prim{o}}, d)

def gjoin_ok(p, q, o, ta, tb, d, ha, hb):
  match p:
    case I.NoOpd{}:
      Unit{}
    case I.Opd{a, ka}:
      match q:
        case I.NoOpd{}:
          Unit{}
        case I.Opd{b, kb}:
          gprim_ok(o, a, ka, b, kb, ta, tb, d, ha, hb)

law gsucc_ok:
  for g: I.G
  for -p: S.T
  for -q: S.T
  for -d: S.D
  for h: Good(g, q, d)
  Good(I.gsucc(g), S.Both{p, q}, d)

def gsucc_ok(g, p, q, d, h):
  match g:
    case I.Bad{}:
      Unit{}
    case I.G{o, a, ka, b, kb, c}:
      %h : {1n+I.calc(o, a, ka, b, kb, c, S.num(S.left(d)), S.num(S.right(d)), S.num(d)) == 1n+_ : Nat}
      {==}

# The G of a term says the number the term answers.
law gval_ok:
  for +t: S.T
  for +d: S.D
  Good(I.gval(t), t, d)

def gval_ok(t, d):
  match t:
    case S.Same{}:
      {==}
    case S.Drop{}:
      {==}
    case S.Left{}:
      {==}
    case S.Right{}:
      {==}
    case S.Both{p, +q}:
      gsucc_ok(I.gval(q), p, q, d, gval_ok(q, d))
    case S.Then{p, q}:
      match p:
        case S.Same{}:
          Unit{}
        case S.Drop{}:
          Unit{}
        case S.Left{}:
          Unit{}
        case S.Right{}:
          Unit{}
        case S.Both{+a, +b}:
          match q:
            case S.Same{}:
              Unit{}
            case S.Drop{}:
              Unit{}
            case S.Left{}:
              Unit{}
            case S.Right{}:
              Unit{}
            case S.Both{x, y}:
              Unit{}
            case S.Then{x, y}:
              Unit{}
            case S.If{x, y, z}:
              Unit{}
            case S.Iter{x}:
              Unit{}
            case S.Lit{k}:
              Unit{}
            case S.Prim{o}:
              gjoin_ok(I.gop(I.gval(a)), I.gop(I.gval(b)), o, a, b, d, gop_ok(I.gval(a), a, d, gval_ok(a, d)), gop_ok(I.gval(b), b, d, gval_ok(b, d)))
        case S.Then{x, y}:
          Unit{}
        case S.If{x, y, z}:
          Unit{}
        case S.Iter{x}:
          Unit{}
        case S.Lit{k}:
          Unit{}
        case S.Prim{o}:
          Unit{}
    case S.If{c, p, q}:
      Unit{}
    case S.Iter{h}:
      Unit{}
    case S.Lit{k}:
      nat_num(k)
    case S.Prim{o}:
      match o:
        case S.Add{}:
          gprim_ok(S.Add{}, I.X{}, 0n, I.Y{}, 0n, S.Left{}, S.Right{}, d, {==}, {==})
        case S.Sub{}:
          gprim_ok(S.Sub{}, I.X{}, 0n, I.Y{}, 0n, S.Left{}, S.Right{}, d, {==}, {==})
        case S.Mul{}:
          gprim_ok(S.Mul{}, I.X{}, 0n, I.Y{}, 0n, S.Left{}, S.Right{}, d, {==}, {==})
        case S.Div{}:
          Unit{}
        case S.Lt{}:
          gprim_ok(S.Lt{}, I.X{}, 0n, I.Y{}, 0n, S.Left{}, S.Right{}, d, {==}, {==})
        case S.Eq{}:
          gprim_ok(S.Eq{}, I.X{}, 0n, I.Y{}, 0n, S.Left{}, S.Right{}, d, {==}, {==})
        case S.Bits{}:
          Unit{}
        case S.Nodes{}:
          Unit{}
        case S.Cells{}:
          Unit{}

law gval_at:
  for +t: S.T
  for +d: S.D
  for -o: I.Ar
  for -a: I.Sel
  for -ka: Nat
  for -b: I.Sel
  for -kb: Nat
  for -c: Nat
  for e: {I.gval(t) == I.G{o, a, ka, b, kb, c} : I.G}
  {I.calc(o, a, ka, b, kb, c, S.num(S.left(d)), S.num(S.right(d)), S.num(d)) == S.num(S.mean(t, d)) : Nat}

def gval_at(t, d, o, a, ka, b, kb, c, e):
  %e : Good(_, t, d)
  gval_ok(t, d)

law drop_is:
  for p: S.T
  for e: {I.isdrop(p) == True{} : Bool}
  {S.Drop{} == p : S.T}

def drop_is(p, e):
  match p:
    case S.Same{}:
      ft({S.Drop{} == S.Same{} : S.T}, e)
    case S.Drop{}:
      {==}
    case S.Left{}:
      ft({S.Drop{} == S.Left{} : S.T}, e)
    case S.Right{}:
      ft({S.Drop{} == S.Right{} : S.T}, e)
    case S.Both{x, y}:
      ft({S.Drop{} == S.Both{x, y} : S.T}, e)
    case S.Then{x, y}:
      ft({S.Drop{} == S.Then{x, y} : S.T}, e)
    case S.If{x, y, z}:
      ft({S.Drop{} == S.If{x, y, z} : S.T}, e)
    case S.Iter{x}:
      ft({S.Drop{} == S.Iter{x} : S.T}, e)
    case S.Lit{k}:
      ft({S.Drop{} == S.Lit{k} : S.T}, e)
    case S.Prim{o}:
      ft({S.Drop{} == S.Prim{o} : S.T}, e)

# What arithmetic answers is a number, but Div's.
law prim_num:
  for o: S.Op
  for +d: S.D
  for e: {I.notdiv(o) == True{} : Bool}
  {S.numeral(S.op(o, d)) == True{} : Bool}

def prim_num(o, d, e):
  match o:
    case S.Add{}:
      numeral_nat(Nat.add(S.num(S.left(d)), S.num(S.right(d))))
    case S.Sub{}:
      numeral_nat(Nat.sub(S.num(S.left(d)), S.num(S.right(d))))
    case S.Mul{}:
      numeral_nat(Nat.mul(S.num(S.left(d)), S.num(S.right(d))))
    case S.Div{}:
      ft({S.numeral(S.op(S.Div{}, d)) == True{} : Bool}, e)
    case S.Lt{}:
      numeral_truth(Nat.is_lt(S.num(S.left(d)), S.num(S.right(d))))
    case S.Eq{}:
      numeral_truth(Nat.is_eq(S.num(S.left(d)), S.num(S.right(d))))
    case S.Bits{}:
      numeral_nat(S.bits(S.num(d)))
    case S.Nodes{}:
      numeral_nat(S.nodes(d))
    case S.Cells{}:
      numeral_nat(S.cells(d))

# A term that isnum answers a number.
law isnum_ok:
  for +t: S.T
  for +d: S.D
  for +e: {I.isnum(t) == True{} : Bool}
  {S.numeral(S.mean(t, d)) == True{} : Bool}

def isnum_ok(t, d, e):
  match t:
    case S.Same{}:
      ft({S.numeral(d) == True{} : Bool}, e)
    case S.Drop{}:
      {==}
    case S.Left{}:
      ft({S.numeral(S.left(d)) == True{} : Bool}, e)
    case S.Right{}:
      ft({S.numeral(S.right(d)) == True{} : Bool}, e)
    case S.Both{+p, +q}:
      %drop_is(p, and_l(I.isdrop(p), I.isnum(q), e)) : {S.numeral(S.mean(S.Both{_, q}, d)) == True{} : Bool}
      isnum_ok(q, d, and_r(I.isdrop(p), I.isnum(q), e))
    case S.Then{+p, +q}:
      isnum_ok(q, S.mean(p, d), e)
    case S.If{+c, +p, +q}:
      pick_num(S.mean(c, d), S.mean(p, d), S.mean(q, d), isnum_ok(p, d, and_l(I.isnum(p), I.isnum(q), e)), isnum_ok(q, d, and_r(I.isnum(p), I.isnum(q), e)))
    case S.Iter{h}:
      ft({S.numeral(S.mean(S.Iter{h}, d)) == True{} : Bool}, e)
    case S.Lit{k}:
      numeral_nat(k)
    case S.Prim{o}:
      prim_num(o, d, e)

law zero_ok:
  for p: S.T
  for +d: S.D
  for e: {I.iszero(p) == True{} : Bool}
  for nd: {S.numeral(d) == True{} : Bool}
  {S.Atom{} == S.mean(p, d) : S.D}

def zero_ok(p, d, e, nd):
  match p:
    case S.Same{}:
      ft({S.Atom{} == d : S.D}, e)
    case S.Drop{}:
      {==}
    case S.Left{}:
      left_atom(d, nd)
    case S.Right{}:
      ft({S.Atom{} == S.right(d) : S.D}, e)
    case S.Both{x, y}:
      ft({S.Atom{} == S.mean(S.Both{x, y}, d) : S.D}, e)
    case S.Then{x, y}:
      ft({S.Atom{} == S.mean(S.Then{x, y}, d) : S.D}, e)
    case S.If{x, y, z}:
      ft({S.Atom{} == S.mean(S.If{x, y, z}, d) : S.D}, e)
    case S.Iter{x}:
      ft({S.Atom{} == S.mean(S.Iter{x}, d) : S.D}, e)
    case S.Lit{k}:
      ft({S.Atom{} == S.nat(k) : S.D}, e)
    case S.Prim{o}:
      ft({S.Atom{} == S.op(o, d) : S.D}, e)

# A term that isnumz answers a number on a number.
law isnumz_ok:
  for +t: S.T
  for +d: S.D
  for +e: {I.isnumz(t) == True{} : Bool}
  for +nd: {S.numeral(d) == True{} : Bool}
  {S.numeral(S.mean(t, d)) == True{} : Bool}

def isnumz_ok(t, d, e, nd):
  match t:
    case S.Same{}:
      nd
    case S.Drop{}:
      {==}
    case S.Left{}:
      num_left(d, nd)
    case S.Right{}:
      num_right(d, nd)
    case S.Both{+p, +q}:
      %zero_ok(p, d, and_l(I.iszero(p), I.isnumz(q), e), nd) : {S.numeral(S.Pair{_, S.mean(q, d)}) == True{} : Bool}
      isnumz_ok(q, d, and_r(I.iszero(p), I.isnumz(q), e), nd)
    case S.Then{+p, +q}:
      isnum_ok(q, S.mean(p, d), e)
    case S.If{+c, +p, +q}:
      pick_num(S.mean(c, d), S.mean(p, d), S.mean(q, d), isnumz_ok(p, d, and_l(I.isnumz(p), I.isnumz(q), e), nd), isnumz_ok(q, d, and_r(I.isnumz(p), I.isnumz(q), e), nd))
    case S.Iter{h}:
      ft({S.numeral(S.mean(S.Iter{h}, d)) == True{} : Bool}, e)
    case S.Lit{k}:
      numeral_nat(k)
    case S.Prim{o}:
      prim_num(o, d, e)

# What a gif that is a G says: its test held, and it is the G.
def IsG(g: I.G) -> Type:
  match g:
    case I.Bad{}:
      Empty
    case I.G{o, a, ka, b, kb, c}:
      Unit

law badg:
  for -A: Type
  for -g: I.G
  for e: {I.Bad{} == g : I.G}
  for i: IsG(g)
  A

def badg(A, g, e, i):
  Empty.absurd(A, (%Equal.sym(I.G, I.Bad{}, g, e) : IsG(_); i))

law gif_yes:
  for c: Bool
  for -g: I.G
  for -o: I.Ar
  for -a: I.Sel
  for -ka: Nat
  for -b: I.Sel
  for -kb: Nat
  for -k: Nat
  for e: {I.gif(c, g) == I.G{o, a, ka, b, kb, k} : I.G}
  {c == True{} : Bool}

def gif_yes(c, g, o, a, ka, b, kb, k, e):
  match c:
    case True{}:
      {==}
    case False{}:
      badg({False{} == True{} : Bool}, I.G{o, a, ka, b, kb, k}, e, Unit{})

law gif_is:
  for c: Bool
  for -g: I.G
  for -o: I.Ar
  for -a: I.Sel
  for -ka: Nat
  for -b: I.Sel
  for -kb: Nat
  for -k: Nat
  for e: {I.gif(c, g) == I.G{o, a, ka, b, kb, k} : I.G}
  {g == I.G{o, a, ka, b, kb, k} : I.G}

def gif_is(c, g, o, a, ka, b, kb, k, e):
  match c:
    case True{}:
      e
    case False{}:
      badg({g == I.G{o, a, ka, b, kb, k} : I.G}, I.G{o, a, ka, b, kb, k}, e, Unit{})

# The turns of a loop on one number are the loop's.
law spinz_ok:
  for n: S.D
  for go: S.D
  for +s: S.D
  for +g: S.T
  for +f: S.T
  for -o: I.Ar
  for -a: I.Sel
  for -ka: Nat
  for -b: I.Sel
  for -kb: Nat
  for -c: Nat
  for -o1: I.Ar
  for -a1: I.Sel
  for -ka1: Nat
  for -b1: I.Sel
  for -kb1: Nat
  for -c1: Nat
  for +eg: {I.gval(g) == I.G{o, a, ka, b, kb, c} : I.G}
  for +ef: {I.gval(f) == I.G{o1, a1, ka1, b1, kb1, c1} : I.G}
  for +nf: {I.isnumz(f) == True{} : Bool}
  for +ns: {S.numeral(s) == True{} : Bool}
  {I.spinz(S.num(n), o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, S.yes(go), S.num(s)) == I.val(S.mean.go(S.Iter{S.Both{g, f}}, n, S.Pair{go, s})) : I.Val}

def spinz_ok(n, go, s, g, f, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, eg, ef, nf, ns):
  match n:
    case S.Atom{}:
      numval(s, ns)
    case S.Pair{fa, +fb}:
      match go:
        case S.Atom{}:
          %Equal.sym(S.D, S.mean.go(S.Iter{S.Both{g, f}}, fb, S.Pair{S.Atom{}, s}), s, stop_pair(S.Both{g, f}, fb, s)) : {I.Num{S.num(s)} == I.val(_) : I.Val}
          numval(s, ns)
        case S.Pair{x, y}:
          -z = S.num(s)
          -nl = S.num(S.left(s))
          -nr = S.num(S.right(s))
          -m = S.num(fb)
          -lhs = I.spinz(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, I.pos(I.calc(o, a, ka, b, kb, c, 0n, I.pred(z), z)), I.calc(o1, a1, ka1, b1, kb1, c1, 0n, I.pred(z), z))
          %spinz_ok(fb, S.mean(g, s), S.mean(f, s), g, f, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, eg, ef, nf, isnumz_ok(f, s, nf, ns)) : {lhs == _ : I.Val}
          %gval_at(f, s, o1, a1, ka1, b1, kb1, c1, ef) : {lhs == I.spinz(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, S.yes(S.mean(g, s)), _) : I.Val}
          %yes_pos(S.mean(g, s)) : {lhs == I.spinz(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, _, I.calc(o1, a1, ka1, b1, kb1, c1, nl, nr, z)) : I.Val}
          %gval_at(g, s, o, a, ka, b, kb, c, eg) : {lhs == I.spinz(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, I.pos(_), I.calc(o1, a1, ka1, b1, kb1, c1, nl, nr, z)) : I.Val}
          %numl(s, ns) : {lhs == I.spinz(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, I.pos(I.calc(o, a, ka, b, kb, c, _, nr, z)), I.calc(o1, a1, ka1, b1, kb1, c1, _, nr, z)) : I.Val}
          %numr(s, ns) : {lhs == I.spinz(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, I.pos(I.calc(o, a, ka, b, kb, c, 0n, _, z)), I.calc(o1, a1, ka1, b1, kb1, c1, 0n, _, z)) : I.Val}
          {==}

# The turns of a loop on two numbers are the loop's.
law spinp_ok:
  for n: S.D
  for go: S.D
  for +x: S.D
  for +y: S.D
  for +g: S.T
  for +p: S.T
  for +q: S.T
  for -o: I.Ar
  for -a: I.Sel
  for -ka: Nat
  for -b: I.Sel
  for -kb: Nat
  for -c: Nat
  for -o1: I.Ar
  for -a1: I.Sel
  for -ka1: Nat
  for -b1: I.Sel
  for -kb1: Nat
  for -c1: Nat
  for -o2: I.Ar
  for -a2: I.Sel
  for -ka2: Nat
  for -b2: I.Sel
  for -kb2: Nat
  for -c2: Nat
  for +eg: {I.gval(g) == I.G{o, a, ka, b, kb, c} : I.G}
  for +ep: {I.gval(p) == I.G{o1, a1, ka1, b1, kb1, c1} : I.G}
  for +eq: {I.gval(q) == I.G{o2, a2, ka2, b2, kb2, c2} : I.G}
  for +np: {I.isnum(p) == True{} : Bool}
  for +nq: {I.isnum(q) == True{} : Bool}
  for +nx: {S.numeral(x) == True{} : Bool}
  for +ny: {S.numeral(y) == True{} : Bool}
  {I.spinp(S.num(n), o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, S.yes(go), S.num(x), S.num(y)) == I.val(S.mean.go(S.Iter{S.Both{g, S.Both{p, q}}}, n, S.Pair{go, S.Pair{x, y}})) : I.Val}

def spinp_ok(n, go, x, y, g, p, q, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, eg, ep, eq, np, nq, nx, ny):
  match n:
    case S.Atom{}:
      %numval(x, nx) : {I.pair(I.Num{S.num(x)}, I.Num{S.num(y)}) == I.pair(_, I.val(y)) : I.Val}
      %numval(y, ny) : {I.pair(I.Num{S.num(x)}, I.Num{S.num(y)}) == I.pair(I.Num{S.num(x)}, _) : I.Val}
      {==}
    case S.Pair{fa, +fb}:
      match go:
        case S.Atom{}:
          %Equal.sym(S.D, S.mean.go(S.Iter{S.Both{g, S.Both{p, q}}}, fb, S.Pair{S.Atom{}, S.Pair{x, y}}), S.Pair{x, y}, stop_pair(S.Both{g, S.Both{p, q}}, fb, S.Pair{x, y})) : {I.pair(I.Num{S.num(x)}, I.Num{S.num(y)}) == I.val(_) : I.Val}
          %numval(x, nx) : {I.pair(I.Num{S.num(x)}, I.Num{S.num(y)}) == I.pair(_, I.val(y)) : I.Val}
          %numval(y, ny) : {I.pair(I.Num{S.num(x)}, I.Num{S.num(y)}) == I.pair(I.Num{S.num(x)}, _) : I.Val}
          {==}
        case S.Pair{u, v}:
          -m = S.num(fb)
          -nl = S.num(x)
          -nr = S.num(y)
          -cg = I.calc(o, a, ka, b, kb, c, nl, nr, 1n+nr)
          -cp = I.calc(o1, a1, ka1, b1, kb1, c1, nl, nr, 1n+nr)
          -cq = I.calc(o2, a2, ka2, b2, kb2, c2, nl, nr, 1n+nr)
          -lhs = I.spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, I.pos(cg), cp, cq)
          %spinp_ok(fb, S.mean(g, S.Pair{x, y}), S.mean(p, S.Pair{x, y}), S.mean(q, S.Pair{x, y}), g, p, q, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, eg, ep, eq, np, nq, isnum_ok(p, S.Pair{x, y}, np), isnum_ok(q, S.Pair{x, y}, nq)) : {lhs == _ : I.Val}
          %gval_at(p, S.Pair{x, y}, o1, a1, ka1, b1, kb1, c1, ep) : {lhs == I.spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, S.yes(S.mean(g, S.Pair{x, y})), _, S.num(S.mean(q, S.Pair{x, y}))) : I.Val}
          %gval_at(q, S.Pair{x, y}, o2, a2, ka2, b2, kb2, c2, eq) : {lhs == I.spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, S.yes(S.mean(g, S.Pair{x, y})), cp, _) : I.Val}
          %yes_pos(S.mean(g, S.Pair{x, y})) : {lhs == I.spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, _, cp, cq) : I.Val}
          %gval_at(g, S.Pair{x, y}, o, a, ka, b, kb, c, eg) : {lhs == I.spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, I.pos(_), cp, cq) : I.Val}
          {==}

# The turns of a body that makes a pair, with no pair made, are its turns.
law turn_b:
  for n: Nat
  for gf: Bool
  for +par: Bool
  for -h: Bool
  for +p: I.Code
  for +q: I.Code
  for +v: I.Val
  {I.run(I.Turn{p, q}, par, n, gf, v) == I.run(I.Loop{I.Both{h, p, q}}, par, n, gf, v) : I.Val}

def turn_b(n, gf, par, h, p, q, v):
  match n:
    case 0n:
      {==}
    case 1n+m:
      match gf:
        case False{}:
          {==}
        case True{}:
          -A = I.run(p, par, 0n, True{}, v)
          -B = I.run(q, par, 0n, True{}, v)
          -lhs = I.run(I.Turn{p, q}, par, m, I.yes(A), B)
          %Equal.sym(I.Val, I.left(I.pair(A, B)), A, left_pair(I.run(p, par, 0n, True{}, v), I.run(q, par, 0n, True{}, v))) : {lhs == I.run(I.Loop{I.Both{h, p, q}}, par, m, I.yes(_), I.right(I.pair(A, B))) : I.Val}
          %Equal.sym(I.Val, I.right(I.pair(A, B)), B, right_pair(I.run(p, par, 0n, True{}, v), I.run(q, par, 0n, True{}, v))) : {lhs == I.run(I.Loop{I.Both{h, p, q}}, par, m, I.yes(A), _) : I.Val}
          turn_b(m, I.yes(I.run(p, par, 0n, True{}, v)), par, h, p, q, I.run(q, par, 0n, True{}, v))

law turn_f:
  for n: Nat
  for gf: Bool
  for par: Bool
  for +p: I.Code
  for +q: I.Code
  for +v: I.Val
  {I.run(I.Turn{p, q}, par, n, gf, v) == I.run(I.Loop{I.Fork{p, q}}, par, n, gf, v) : I.Val}

def turn_f(n, gf, par, p, q, v):
  match n:
    case 0n:
      {==}
    case 1n+m:
      match gf:
        case False{}:
          {==}
        case True{}:
          match par:
            case True{}:
              -A = I.run(p, True{}, 0n, True{}, v)
              -B = I.run(q, True{}, 0n, True{}, v)
              -lhs = I.run(I.Turn{p, q}, True{}, m, I.yes(A), B)
              %Equal.sym(I.Val, I.left(I.pair(A, B)), A, left_pair(I.run(p, True{}, 0n, True{}, v), I.run(q, True{}, 0n, True{}, v))) : {lhs == I.run(I.Loop{I.Fork{p, q}}, True{}, m, I.yes(_), I.right(I.pair(A, B))) : I.Val}
              %Equal.sym(I.Val, I.right(I.pair(A, B)), B, right_pair(I.run(p, True{}, 0n, True{}, v), I.run(q, True{}, 0n, True{}, v))) : {lhs == I.run(I.Loop{I.Fork{p, q}}, True{}, m, I.yes(A), _) : I.Val}
              turn_f(m, I.yes(I.run(p, True{}, 0n, True{}, v)), True{}, p, q, I.run(q, True{}, 0n, True{}, v))
            case False{}:
              -A = I.run(p, False{}, 0n, True{}, v)
              -B = I.run(q, False{}, 0n, True{}, v)
              -lhs = I.run(I.Turn{p, q}, False{}, m, I.yes(A), B)
              %Equal.sym(I.Val, I.left(I.pair(A, B)), A, left_pair(I.run(p, False{}, 0n, True{}, v), I.run(q, False{}, 0n, True{}, v))) : {lhs == I.run(I.Loop{I.Fork{p, q}}, False{}, m, I.yes(_), I.right(I.pair(A, B))) : I.Val}
              %Equal.sym(I.Val, I.right(I.pair(A, B)), B, right_pair(I.run(p, False{}, 0n, True{}, v), I.run(q, False{}, 0n, True{}, v))) : {lhs == I.run(I.Loop{I.Fork{p, q}}, False{}, m, I.yes(A), _) : I.Val}
              turn_f(m, I.yes(I.run(p, False{}, 0n, True{}, v)), False{}, p, q, I.run(q, False{}, 0n, True{}, v))

law slow_eq:
  for hp: Bool
  for hq: Bool
  for +par: Bool
  for +p: I.Code
  for +q: I.Code
  for n: Nat
  for gf: Bool
  for +v: I.Val
  {I.run(I.turn(I.both(hp, hq, p, q)), par, n, gf, v) == I.run(I.Loop{I.both(hp, hq, p, q)}, par, n, gf, v) : I.Val}

def slow_eq(hp, hq, par, p, q, n, gf, v):
  match hp hq:
    case True{} True{}:
      turn_f(n, gf, par, p, q, v)
    case True{} False{}:
      turn_b(n, gf, par, True{}, p, q, v)
    case False{} True{}:
      turn_b(n, gf, par, True{}, p, q, v)
    case False{} False{}:
      turn_b(n, gf, par, False{}, p, q, v)

# So the slow turns of a body Both{g, f} answer what its plain turns do.
law slow_ok:
  for +par: Bool
  for +g: S.T
  for +f: S.T
  for n: Nat
  for gf: Bool
  for +v: I.Val
  for -r: I.Val
  for u: {I.run(I.Loop{I.compile(S.Both{g, f})}, par, n, gf, v) == r : I.Val}
  {I.run(I.turn(I.compile(S.Both{g, f})), par, n, gf, v) == r : I.Val}

def slow_ok(par, g, f, n, gf, v, r, u):
  %u : {I.run(I.turn(I.compile(S.Both{g, f})), par, n, gf, v) == _ : I.Val}
  slow_eq(I.heavy(I.compile(g)), I.heavy(I.compile(f)), par, I.compile(g), I.compile(f), n, gf, v)

law num_of:
  for +s: S.D
  for -z: Nat
  for e: {I.Num{z} == I.val(s) : I.Val}
  {S.num(s) == z : Nat}

def num_of(s, z, e):
  %L.length(s) : {_ == z : Nat}
  %e : {I.nat(_) == z : Nat}
  {==}

law numeral_of:
  for +s: S.D
  for -z: Nat
  for e: {I.Num{z} == I.val(s) : I.Val}
  {S.numeral(s) == True{} : Bool}

def numeral_of(s, z, e):
  %numv_val(s) : {_ == True{} : Bool}
  %e : {numv(_) == True{} : Bool}
  {==}

# A SpinZ on a state: its registers where the state is a number, else slow.
law zcase:
  for v: I.Val
  for +par: Bool
  for +g: S.T
  for +f: S.T
  for +fa: S.D
  for +fb: S.D
  for +x: S.D
  for +y: S.D
  for +s: S.D
  for -o: I.Ar
  for -a: I.Sel
  for -ka: Nat
  for -b: I.Sel
  for -kb: Nat
  for -c: Nat
  for -o1: I.Ar
  for -a1: I.Sel
  for -ka1: Nat
  for -b1: I.Sel
  for -kb1: Nat
  for -c1: Nat
  for +eg: {I.gval(g) == I.G{o, a, ka, b, kb, c} : I.G}
  for +ef: {I.gval(f) == I.G{o1, a1, ka1, b1, kb1, c1} : I.G}
  for +nf: {I.isnumz(f) == True{} : Bool}
  for +ev: {v == I.val(s) : I.Val}
  for u: {I.run(I.Loop{I.compile(S.Both{g, f})}, par, 1n+S.num(fb), True{}, I.val(s)) == I.val(S.mean.go(S.Iter{S.Both{g, f}}, S.Pair{fa, fb}, S.Pair{S.Pair{x, y}, s})) : I.Val}
  {I.run(I.SpinZ{I.G{o, a, ka, b, kb, c}, I.G{o1, a1, ka1, b1, kb1, c1}, I.turn(I.compile(S.Both{g, f}))}, par, 1n+S.num(fb), True{}, v) == I.val(S.mean.go(S.Iter{S.Both{g, f}}, S.Pair{fa, fb}, S.Pair{S.Pair{x, y}, s})) : I.Val}

def zcase(v, par, g, f, fa, fb, x, y, s, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, eg, ef, nf, ev, u):
  match v:
    case I.Num{z}:
      -R = I.val(S.mean.go(S.Iter{S.Both{g, f}}, S.Pair{fa, fb}, S.Pair{S.Pair{x, y}, s}))
      %num_of(s, z, ev) : {I.spinz(1n+S.num(fb), o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, True{}, _) == R : I.Val}
      spinz_ok(S.Pair{fa, fb}, S.Pair{x, y}, s, g, f, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, eg, ef, nf, numeral_of(s, z, ev))
    case I.Cons{l, sz, k, e1, e2}:
      -R = I.val(S.mean.go(S.Iter{S.Both{g, f}}, S.Pair{fa, fb}, S.Pair{S.Pair{x, y}, s}))
      %Equal.sym(I.Val, I.Cons{l, sz, k, e1, e2}, I.val(s), ev) : {I.run(I.turn(I.compile(S.Both{g, f})), par, 1n+S.num(fb), True{}, _) == R : I.Val}
      slow_ok(par, g, f, 1n+S.num(fb), True{}, I.val(s), R, u)

law spinz_case:
  for +par: Bool
  for +g: S.T
  for +f: S.T
  for n: S.D
  for d: S.D
  for -o: I.Ar
  for -a: I.Sel
  for -ka: Nat
  for -b: I.Sel
  for -kb: Nat
  for -c: Nat
  for -o1: I.Ar
  for -a1: I.Sel
  for -ka1: Nat
  for -b1: I.Sel
  for -kb1: Nat
  for -c1: Nat
  for +eg: {I.gval(g) == I.G{o, a, ka, b, kb, c} : I.G}
  for +ef: {I.gval(f) == I.G{o1, a1, ka1, b1, kb1, c1} : I.G}
  for +nf: {I.isnumz(f) == True{} : Bool}
  for u: {I.run(I.Loop{I.compile(S.Both{g, f})}, par, S.num(n), S.yes(S.left(d)), I.val(S.right(d))) == I.val(S.mean.go(S.Iter{S.Both{g, f}}, n, d)) : I.Val}
  {I.run(I.SpinZ{I.G{o, a, ka, b, kb, c}, I.G{o1, a1, ka1, b1, kb1, c1}, I.turn(I.compile(S.Both{g, f}))}, par, S.num(n), S.yes(S.left(d)), I.val(S.right(d))) == I.val(S.mean.go(S.Iter{S.Both{g, f}}, n, d)) : I.Val}

def spinz_case(par, g, f, n, d, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, eg, ef, nf, u):
  match n:
    case S.Atom{}:
      {==}
    case S.Pair{+fa, +fb}:
      match d:
        case S.Atom{}:
          %Equal.sym(S.D, S.mean.go(S.Iter{S.Both{g, f}}, fb, S.Atom{}), S.Atom{}, stop_atom(S.Both{g, f}, fb)) : {I.Num{0n} == I.val(_) : I.Val}
          {==}
        case S.Pair{go, +s}:
          match go:
            case S.Atom{}:
              %Equal.sym(S.D, S.mean.go(S.Iter{S.Both{g, f}}, fb, S.Pair{S.Atom{}, s}), s, stop_pair(S.Both{g, f}, fb, s)) : {I.val(s) == I.val(_) : I.Val}
              {==}
            case S.Pair{+x, +y}:
              zcase(I.val(s), par, g, f, fa, fb, x, y, s, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, eg, ef, nf, {==}, u)

law loopz_ok:
  for gz: I.G
  for +par: Bool
  for +g: S.T
  for +f: S.T
  for +n: S.D
  for +d: S.D
  for -o: I.Ar
  for -a: I.Sel
  for -ka: Nat
  for -b: I.Sel
  for -kb: Nat
  for -c: Nat
  for +eg: {I.gval(g) == I.G{o, a, ka, b, kb, c} : I.G}
  for +ez: {I.gif(I.isnumz(f), I.gval(f)) == gz : I.G}
  for u: {I.run(I.Loop{I.compile(S.Both{g, f})}, par, S.num(n), S.yes(S.left(d)), I.val(S.right(d))) == I.val(S.mean.go(S.Iter{S.Both{g, f}}, n, d)) : I.Val}
  {I.run(I.loopz(I.G{o, a, ka, b, kb, c}, gz, I.turn(I.compile(S.Both{g, f}))), par, S.num(n), S.yes(S.left(d)), I.val(S.right(d))) == I.val(S.mean.go(S.Iter{S.Both{g, f}}, n, d)) : I.Val}

def loopz_ok(gz, par, g, f, n, d, o, a, ka, b, kb, c, eg, ez, u):
  match gz:
    case I.Bad{}:
      slow_ok(par, g, f, S.num(n), S.yes(S.left(d)), I.val(S.right(d)), I.val(S.mean.go(S.Iter{S.Both{g, f}}, n, d)), u)
    case I.G{o1, a1, ka1, b1, kb1, c1}:
      spinz_case(par, g, f, n, d, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, eg, gif_is(I.isnumz(f), I.gval(f), o1, a1, ka1, b1, kb1, c1, ez), gif_yes(I.isnumz(f), I.gval(f), o1, a1, ka1, b1, kb1, c1, ez), u)

law spinp_case:
  for +par: Bool
  for +g: S.T
  for +p: S.T
  for +q: S.T
  for n: S.D
  for d: S.D
  for -o: I.Ar
  for -a: I.Sel
  for -ka: Nat
  for -b: I.Sel
  for -kb: Nat
  for -c: Nat
  for -o1: I.Ar
  for -a1: I.Sel
  for -ka1: Nat
  for -b1: I.Sel
  for -kb1: Nat
  for -c1: Nat
  for -o2: I.Ar
  for -a2: I.Sel
  for -ka2: Nat
  for -b2: I.Sel
  for -kb2: Nat
  for -c2: Nat
  for +eg: {I.gval(g) == I.G{o, a, ka, b, kb, c} : I.G}
  for +ep: {I.gval(p) == I.G{o1, a1, ka1, b1, kb1, c1} : I.G}
  for +eq: {I.gval(q) == I.G{o2, a2, ka2, b2, kb2, c2} : I.G}
  for +np: {I.isnum(p) == True{} : Bool}
  for +nq: {I.isnum(q) == True{} : Bool}
  {I.run(I.SpinP{I.G{o, a, ka, b, kb, c}, I.G{o1, a1, ka1, b1, kb1, c1}, I.G{o2, a2, ka2, b2, kb2, c2}}, par, S.num(n), S.yes(S.left(d)), I.val(S.right(d))) == I.val(S.mean.go(S.Iter{S.Both{g, S.Both{p, q}}}, n, d)) : I.Val}

def spinp_case(par, g, p, q, n, d, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, eg, ep, eq, np, nq):
  match n:
    case S.Atom{}:
      {==}
    case S.Pair{fa, +fb}:
      match d:
        case S.Atom{}:
          %Equal.sym(S.D, S.mean.go(S.Iter{S.Both{g, S.Both{p, q}}}, fb, S.Atom{}), S.Atom{}, stop_atom(S.Both{g, S.Both{p, q}}, fb)) : {I.Num{0n} == I.val(_) : I.Val}
          {==}
        case S.Pair{go, +s}:
          match go:
            case S.Atom{}:
              %Equal.sym(S.D, S.mean.go(S.Iter{S.Both{g, S.Both{p, q}}}, fb, S.Pair{S.Atom{}, s}), s, stop_pair(S.Both{g, S.Both{p, q}}, fb, s)) : {I.val(s) == I.val(_) : I.Val}
              {==}
            case S.Pair{u, v}:
              -m = S.num(fb)
              -xl = I.nat(I.left(I.val(s)))
              -xr = I.nat(I.right(I.val(s)))
              -xz = I.nat(I.val(s))
              -nl = S.num(S.left(s))
              -nr = S.num(S.right(s))
              -nz = S.num(s)
              -lhs = I.spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, I.pos(I.calc(o, a, ka, b, kb, c, xl, xr, xz)), I.calc(o1, a1, ka1, b1, kb1, c1, xl, xr, xz), I.calc(o2, a2, ka2, b2, kb2, c2, xl, xr, xz))
              %spinp_ok(fb, S.mean(g, s), S.mean(p, s), S.mean(q, s), g, p, q, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, eg, ep, eq, np, nq, isnum_ok(p, s, np), isnum_ok(q, s, nq)) : {lhs == _ : I.Val}
              %gval_at(p, s, o1, a1, ka1, b1, kb1, c1, ep) : {lhs == I.spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, S.yes(S.mean(g, s)), _, S.num(S.mean(q, s))) : I.Val}
              %gval_at(q, s, o2, a2, ka2, b2, kb2, c2, eq) : {lhs == I.spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, S.yes(S.mean(g, s)), I.calc(o1, a1, ka1, b1, kb1, c1, nl, nr, nz), _) : I.Val}
              %yes_pos(S.mean(g, s)) : {lhs == I.spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, _, I.calc(o1, a1, ka1, b1, kb1, c1, nl, nr, nz), I.calc(o2, a2, ka2, b2, kb2, c2, nl, nr, nz)) : I.Val}
              %gval_at(g, s, o, a, ka, b, kb, c, eg) : {lhs == I.spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, I.pos(_), I.calc(o1, a1, ka1, b1, kb1, c1, nl, nr, nz), I.calc(o2, a2, ka2, b2, kb2, c2, nl, nr, nz)) : I.Val}
              %nat_left(s) : {lhs == I.spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, I.pos(I.calc(o, a, ka, b, kb, c, _, nr, nz)), I.calc(o1, a1, ka1, b1, kb1, c1, _, nr, nz), I.calc(o2, a2, ka2, b2, kb2, c2, _, nr, nz)) : I.Val}
              %nat_right(s) : {lhs == I.spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, I.pos(I.calc(o, a, ka, b, kb, c, xl, _, nz)), I.calc(o1, a1, ka1, b1, kb1, c1, xl, _, nz), I.calc(o2, a2, ka2, b2, kb2, c2, xl, _, nz)) : I.Val}
              %L.length(s) : {lhs == I.spinp(m, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, I.pos(I.calc(o, a, ka, b, kb, c, xl, xr, _)), I.calc(o1, a1, ka1, b1, kb1, c1, xl, xr, _), I.calc(o2, a2, ka2, b2, kb2, c2, xl, xr, _)) : I.Val}
              {==}

# The turns the compiler chose for a body Both{g, Both{p, q}}.
law loop_ok:
  for gg: I.G
  for gx: I.G
  for gy: I.G
  for gz: I.G
  for +par: Bool
  for +g: S.T
  for +p: S.T
  for +q: S.T
  for +n: S.D
  for +d: S.D
  for +eg: {I.gval(g) == gg : I.G}
  for +ex: {I.gif(I.isnum(p), I.gval(p)) == gx : I.G}
  for +ey: {I.gif(I.isnum(q), I.gval(q)) == gy : I.G}
  for +ez: {I.gif(I.isnumz(S.Both{p, q}), I.gval(S.Both{p, q})) == gz : I.G}
  for u: {I.run(I.Loop{I.compile(S.Both{g, S.Both{p, q}})}, par, S.num(n), S.yes(S.left(d)), I.val(S.right(d))) == I.val(S.mean.go(S.Iter{S.Both{g, S.Both{p, q}}}, n, d)) : I.Val}
  {I.run(I.loop(gg, gx, gy, gz, I.turn(I.compile(S.Both{g, S.Both{p, q}}))), par, S.num(n), S.yes(S.left(d)), I.val(S.right(d))) == I.val(S.mean.go(S.Iter{S.Both{g, S.Both{p, q}}}, n, d)) : I.Val}

def loop_ok(gg, gx, gy, gz, par, g, p, q, n, d, eg, ex, ey, ez, u):
  match gg:
    case I.Bad{}:
      slow_ok(par, g, S.Both{p, q}, S.num(n), S.yes(S.left(d)), I.val(S.right(d)), I.val(S.mean.go(S.Iter{S.Both{g, S.Both{p, q}}}, n, d)), u)
    case I.G{o, a, ka, b, kb, c}:
      match gx:
        case I.Bad{}:
          loopz_ok(gz, par, g, S.Both{p, q}, n, d, o, a, ka, b, kb, c, eg, ez, u)
        case I.G{o1, a1, ka1, b1, kb1, c1}:
          match gy:
            case I.Bad{}:
              loopz_ok(gz, par, g, S.Both{p, q}, n, d, o, a, ka, b, kb, c, eg, ez, u)
            case I.G{o2, a2, ka2, b2, kb2, c2}:
              spinp_case(par, g, p, q, n, d, o, a, ka, b, kb, c, o1, a1, ka1, b1, kb1, c1, o2, a2, ka2, b2, kb2, c2, eg, gif_is(I.isnum(p), I.gval(p), o1, a1, ka1, b1, kb1, c1, ex), gif_is(I.isnum(q), I.gval(q), o2, a2, ka2, b2, kb2, c2, ey), gif_yes(I.isnum(p), I.gval(p), o1, a1, ka1, b1, kb1, c1, ex), gif_yes(I.isnum(q), I.gval(q), o2, a2, ka2, b2, kb2, c2, ey))

# And for any other body Both{g, f}.
law loop_ok2:
  for gg: I.G
  for gz: I.G
  for +par: Bool
  for +g: S.T
  for +f: S.T
  for +n: S.D
  for +d: S.D
  for +eg: {I.gval(g) == gg : I.G}
  for +ez: {I.gif(I.isnumz(f), I.gval(f)) == gz : I.G}
  for u: {I.run(I.Loop{I.compile(S.Both{g, f})}, par, S.num(n), S.yes(S.left(d)), I.val(S.right(d))) == I.val(S.mean.go(S.Iter{S.Both{g, f}}, n, d)) : I.Val}
  {I.run(I.loop(gg, I.Bad{}, I.Bad{}, gz, I.turn(I.compile(S.Both{g, f}))), par, S.num(n), S.yes(S.left(d)), I.val(S.right(d))) == I.val(S.mean.go(S.Iter{S.Both{g, f}}, n, d)) : I.Val}

def loop_ok2(gg, gz, par, g, f, n, d, eg, ez, u):
  match gg:
    case I.Bad{}:
      slow_ok(par, g, f, S.num(n), S.yes(S.left(d)), I.val(S.right(d)), I.val(S.mean.go(S.Iter{S.Both{g, f}}, n, d)), u)
    case I.G{o, a, ka, b, kb, c}:
      loopz_ok(gz, par, g, f, n, d, o, a, ka, b, kb, c, eg, ez, u)

# The statement the induction carries: of a loop, its turns from any fuel
# and any (go, state); of any other term, the term.
def runU(par: Bool, t: S.T, n: S.D, +d: S.D) -> I.Val:
  match t:
    case S.Iter{h}:
      I.run(I.Loop{I.compile(h)}, par, S.num(n), S.yes(S.left(d)), I.val(S.right(d)))
    case +t:
      I.run(I.compile(t), par, 0n, True{}, I.val(d))

# The turns the compiler chose answer what the plain turns do.
law turns_ok:
  for +par: Bool
  for +h: S.T
  for +n: S.D
  for +d: S.D
  for u: {I.run(I.Loop{I.compile(h)}, par, S.num(n), S.yes(S.left(d)), I.val(S.right(d))) == I.val(S.mean.go(S.Iter{h}, n, d)) : I.Val}
  {I.run(I.turns(h, I.compile(h)), par, S.num(n), S.yes(S.left(d)), I.val(S.right(d))) == I.val(S.mean.go(S.Iter{h}, n, d)) : I.Val}

def turns_ok(par, h, n, d, u):
  match h:
    case S.Same{}:
      u
    case S.Drop{}:
      u
    case S.Left{}:
      u
    case S.Right{}:
      u
    case S.Both{+g, +f}:
      match f:
        case S.Same{}:
          loop_ok2(I.gval(g), I.gif(I.isnumz(S.Same{}), I.gval(S.Same{})), par, g, S.Same{}, n, d, {==}, {==}, u)
        case S.Drop{}:
          loop_ok2(I.gval(g), I.gif(I.isnumz(S.Drop{}), I.gval(S.Drop{})), par, g, S.Drop{}, n, d, {==}, {==}, u)
        case S.Left{}:
          loop_ok2(I.gval(g), I.gif(I.isnumz(S.Left{}), I.gval(S.Left{})), par, g, S.Left{}, n, d, {==}, {==}, u)
        case S.Right{}:
          loop_ok2(I.gval(g), I.gif(I.isnumz(S.Right{}), I.gval(S.Right{})), par, g, S.Right{}, n, d, {==}, {==}, u)
        case S.Both{+p, +q}:
          loop_ok(I.gval(g), I.gif(I.isnum(p), I.gval(p)), I.gif(I.isnum(q), I.gval(q)), I.gif(I.isnumz(S.Both{p, q}), I.gval(S.Both{p, q})), par, g, p, q, n, d, {==}, {==}, {==}, {==}, u)
        case S.Then{+x, +y}:
          loop_ok2(I.gval(g), I.gif(I.isnumz(S.Then{x, y}), I.gval(S.Then{x, y})), par, g, S.Then{x, y}, n, d, {==}, {==}, u)
        case S.If{+x, +y, +z}:
          loop_ok2(I.gval(g), I.gif(I.isnumz(S.If{x, y, z}), I.gval(S.If{x, y, z})), par, g, S.If{x, y, z}, n, d, {==}, {==}, u)
        case S.Iter{+x}:
          loop_ok2(I.gval(g), I.gif(I.isnumz(S.Iter{x}), I.gval(S.Iter{x})), par, g, S.Iter{x}, n, d, {==}, {==}, u)
        case S.Lit{+k}:
          loop_ok2(I.gval(g), I.gif(I.isnumz(S.Lit{k}), I.gval(S.Lit{k})), par, g, S.Lit{k}, n, d, {==}, {==}, u)
        case S.Prim{+o}:
          loop_ok2(I.gval(g), I.gif(I.isnumz(S.Prim{o}), I.gval(S.Prim{o})), par, g, S.Prim{o}, n, d, {==}, {==}, u)
    case S.Then{p, q}:
      u
    case S.If{c, p, q}:
      u
    case S.Iter{i}:
      u
    case S.Lit{k}:
      u
    case S.Prim{o}:
      u

# From the statement of the induction to the term's own.
law enter:
  for +par: Bool
  for +t: S.T
  for +d: S.D
  for u: {runU(par, t, S.left(d), d) == I.val(S.mean.go(t, S.left(d), d)) : I.Val}
  {I.run(I.compile(t), par, 0n, True{}, I.val(d)) == I.val(S.mean(t, d)) : I.Val}

def enter(par, t, d, u):
  match t:
    case S.Same{}:
      u
    case S.Drop{}:
      u
    case S.Left{}:
      u
    case S.Right{}:
      u
    case S.Both{p, q}:
      u
    case S.Then{p, q}:
      u
    case S.If{c, p, q}:
      u
    case S.Iter{+h}:
      %Equal.sym(Nat, I.nat(I.left(I.val(d))), S.num(S.left(d)), nat_left(d)) : {I.run(I.turns(h, I.compile(h)), par, _, I.yes(I.left(I.val(d))), I.right(I.val(d))) == I.val(S.mean.go(S.Iter{h}, S.left(d), d)) : I.Val}
      %Equal.sym(I.Val, I.left(I.val(d)), I.val(S.left(d)), left_val(d)) : {I.run(I.turns(h, I.compile(h)), par, S.num(S.left(d)), I.yes(_), I.right(I.val(d))) == I.val(S.mean.go(S.Iter{h}, S.left(d), d)) : I.Val}
      %Equal.sym(Bool, I.yes(I.val(S.left(d))), S.yes(S.left(d)), yes_val(S.left(d))) : {I.run(I.turns(h, I.compile(h)), par, S.num(S.left(d)), _, I.right(I.val(d))) == I.val(S.mean.go(S.Iter{h}, S.left(d), d)) : I.Val}
      %Equal.sym(I.Val, I.right(I.val(d)), I.val(S.right(d)), right_val(d)) : {I.run(I.turns(h, I.compile(h)), par, S.num(S.left(d)), S.yes(S.left(d)), _) == I.val(S.mean.go(S.Iter{h}, S.left(d), d)) : I.Val}
      turns_ok(par, h, S.left(d), d, u)
    case S.Lit{k}:
      u
    case S.Prim{o}:
      u

# The induction: on the term, and inside a loop on its fuel.
law run_ok:
  for +par: Bool
  for +t: S.T
  for +n: S.D
  for +d: S.D
  {runU(par, t, n, d) == I.val(S.mean.go(t, n, d)) : I.Val}

def run_ok(par, t, n, d):
  match t:
    case S.Same{}:
      {==}
    case S.Drop{}:
      {==}
    case S.Left{}:
      left_val(d)
    case S.Right{}:
      right_val(d)
    case S.Both{+p, +q}:
      %enter(par, p, d, run_ok(par, p, S.left(d), d)) : {I.run(I.mkboth(I.compile(p), I.compile(q)), par, 0n, True{}, I.val(d)) == I.pair(_, I.val(S.mean(q, d))) : I.Val}
      %enter(par, q, d, run_ok(par, q, S.left(d), d)) : {I.run(I.mkboth(I.compile(p), I.compile(q)), par, 0n, True{}, I.val(d)) == I.pair(I.run(I.compile(p), par, 0n, True{}, I.val(d)), _) : I.Val}
      both_ok2(I.heavy(I.compile(p)), I.heavy(I.compile(q)), par, I.compile(p), I.compile(q), I.val(d))
    case S.Then{+p, +q}:
      %mkthen_ok(par, I.compile(p), I.compile(q), I.val(d)) : {_ == I.val(S.mean.go(S.Then{p, q}, n, d)) : I.Val}
      %enter(par, q, S.mean(p, d), run_ok(par, q, S.left(S.mean(p, d)), S.mean(p, d))) : {I.run(I.compile(q), par, 0n, True{}, I.run(I.compile(p), par, 0n, True{}, I.val(d))) == _ : I.Val}
      %enter(par, p, d, run_ok(par, p, S.left(d), d)) : {I.run(I.compile(q), par, 0n, True{}, I.run(I.compile(p), par, 0n, True{}, I.val(d))) == I.run(I.compile(q), par, 0n, True{}, _) : I.Val}
      {==}
    case S.If{+c, +p, +q}:
      %Equal.sym(I.Val, I.run(I.compile(c), par, 0n, True{}, I.val(d)), I.val(S.mean(c, d)), enter(par, c, d, run_ok(par, c, S.left(d), d))) : {I.run(I.Pick{I.compile(p), I.compile(q)}, par, 0n, I.yes(_), I.val(d)) == I.val(S.pick(S.D, S.mean(c, d), S.mean(p, d), S.mean(q, d))) : I.Val}
      %Equal.sym(Bool, I.yes(I.val(S.mean(c, d))), S.yes(S.mean(c, d)), yes_val(S.mean(c, d))) : {I.run(I.Pick{I.compile(p), I.compile(q)}, par, 0n, _, I.val(d)) == I.val(S.pick(S.D, S.mean(c, d), S.mean(p, d), S.mean(q, d))) : I.Val}
      pick_ok(par, I.compile(p), I.compile(q), I.val(d), S.mean(c, d), S.mean(p, d), S.mean(q, d), enter(par, p, d, run_ok(par, p, S.left(d), d)), enter(par, q, d, run_ok(par, q, S.left(d), d)))
    case S.Iter{+h}:
      match n:
        case S.Atom{}:
          {==}
        case S.Pair{+a, +b}:
          match d:
            case S.Atom{}:
              %Equal.sym(S.D, S.mean.go(S.Iter{h}, b, S.Atom{}), S.Atom{}, stop_atom(h, b)) : {I.Num{0n} == I.val(_) : I.Val}
              {==}
            case S.Pair{+go, +s}:
              match go:
                case S.Atom{}:
                  %Equal.sym(S.D, S.mean.go(S.Iter{h}, b, S.Pair{S.Atom{}, s}), s, stop_pair(h, b, s)) : {I.val(s) == I.val(_) : I.Val}
                  {==}
                case S.Pair{x, y}:
                  %run_ok(par, t, b, S.Pair{S.left(S.mean(h, s)), S.right(S.mean(h, s))}) : {I.run(I.Loop{I.compile(h)}, par, S.num(b), I.yes(I.left(I.run(I.compile(h), par, 0n, True{}, I.val(s)))), I.right(I.run(I.compile(h), par, 0n, True{}, I.val(s)))) == _ : I.Val}
                  %yes_val(S.left(S.mean(h, s))) : {I.run(I.Loop{I.compile(h)}, par, S.num(b), I.yes(I.left(I.run(I.compile(h), par, 0n, True{}, I.val(s)))), I.right(I.run(I.compile(h), par, 0n, True{}, I.val(s)))) == I.run(I.Loop{I.compile(h)}, par, S.num(b), _, I.val(S.right(S.mean(h, s)))) : I.Val}
                  %left_val(S.mean(h, s)) : {I.run(I.Loop{I.compile(h)}, par, S.num(b), I.yes(I.left(I.run(I.compile(h), par, 0n, True{}, I.val(s)))), I.right(I.run(I.compile(h), par, 0n, True{}, I.val(s)))) == I.run(I.Loop{I.compile(h)}, par, S.num(b), I.yes(_), I.val(S.right(S.mean(h, s)))) : I.Val}
                  %right_val(S.mean(h, s)) : {I.run(I.Loop{I.compile(h)}, par, S.num(b), I.yes(I.left(I.run(I.compile(h), par, 0n, True{}, I.val(s)))), I.right(I.run(I.compile(h), par, 0n, True{}, I.val(s)))) == I.run(I.Loop{I.compile(h)}, par, S.num(b), I.yes(I.left(I.val(S.mean(h, s)))), _) : I.Val}
                  %enter(par, h, s, run_ok(par, h, S.left(s), s)) : {I.run(I.Loop{I.compile(h)}, par, S.num(b), I.yes(I.left(I.run(I.compile(h), par, 0n, True{}, I.val(s)))), I.right(I.run(I.compile(h), par, 0n, True{}, I.val(s)))) == I.run(I.Loop{I.compile(h)}, par, S.num(b), I.yes(I.left(_)), I.right(_)) : I.Val}
                  {==}
    case S.Lit{k}:
      L.number(k)
    case S.Prim{o}:
      op_val(o, d)

def L.total(t, d):
  (I.one(I.compile(t), I.val(d)), {==})

def L.one(t, d):
  +t1 = t
  +d1 = d
  enter(False{}, t1, d1, run_ok(False{}, t1, S.left(d1), d1))

def L.many(t, d):
  +t1 = t
  +d1 = d
  enter(True{}, t1, d1, run_ok(True{}, t1, S.left(d1), d1))

# The counted run
# ---------------

law add_assoc:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}

def add_assoc(a, b, c):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %add_assoc(p, b, c) : {1n+Nat.add(Nat.add(p, b), c) == 1n+_ : Nat}
      {==}

law max_assoc:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.max(Nat.max(a, b), c) == Nat.max(a, Nat.max(b, c)) : Nat}

def max_assoc(a, b, c):
  match a:
    case 0n:
      {==}
    case 1n++ap:
      match b:
        case 0n:
          {==}
        case 1n++bp:
          match c:
            case 0n:
              {==}
            case 1n++cp:
              %max_assoc(ap, bp, cp) : {1n+Nat.max(Nat.max(ap, bp), cp) == 1n+_ : Nat}
              {==}

# A loop that has ended takes one step more, and holds its state.
law tstop_atom:
  for +h: S.T
  for n: S.D
  {S.time.go(S.Iter{h}, n, S.Atom{}) == 1n : Nat}

def tstop_atom(h, n):
  match n:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      tstop_atom(h, b)

law tstop_pair:
  for +h: S.T
  for n: S.D
  for +s: S.D
  {S.time.go(S.Iter{h}, n, S.Pair{S.Atom{}, s}) == 1n : Nat}

def tstop_pair(h, n, s):
  match n:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      tstop_pair(h, b, s)

law pstop_atom:
  for +h: S.T
  for n: S.D
  {S.peak.go(S.Iter{h}, n, S.Atom{}) == 0n : Nat}

def pstop_atom(h, n):
  match n:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      pstop_atom(h, b)

law pstop_pair:
  for +h: S.T
  for n: S.D
  for +s: S.D
  {S.peak.go(S.Iter{h}, n, S.Pair{S.Atom{}, s}) == S.cells(s) : Nat}

def pstop_pair(h, n, s):
  match n:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      pstop_pair(h, b, s)

# What the counted run of a term is to answer.
def spec(+t: S.T, +d: S.D) -> I.Res:
  I.Res{I.val(S.mean(t, d)), S.time(t, d), S.made(t, d), S.peak(t, d)}

law cpick_ok:
  for -p: I.Code
  for -q: I.Code
  for -v: I.Val
  for x: S.D
  for -rp: I.Res
  for -rq: I.Res
  for ep: {I.count(p, 0n, True{}, 0n, 0n, v) == rp : I.Res}
  for eq: {I.count(q, 0n, True{}, 0n, 0n, v) == rq : I.Res}
  {I.count(I.Pick{p, q}, 0n, S.yes(x), 0n, 0n, v) == S.pick(I.Res, x, rp, rq) : I.Res}

def cpick_ok(p, q, v, x, rp, rq, ep, eq):
  match x:
    case S.Atom{}:
      eq
    case S.Pair{a, b}:
      ep

# A Res of picks is the pick of two Res.
law res_pick:
  for x: S.D
  for -v: I.Val
  for -w: I.Val
  for -t: Nat
  for -u: Nat
  for -m: Nat
  for -n: Nat
  for -p: Nat
  for -q: Nat
  {S.pick(I.Res, x, I.Res{v, t, m, p}, I.Res{w, u, n, q}) == I.Res{S.pick(I.Val, x, v, w), S.pick(Nat, x, t, u), S.pick(Nat, x, m, n), S.pick(Nat, x, p, q)} : I.Res}

def res_pick(x, v, w, t, u, m, n, p, q):
  match x:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      {==}

law val_pick:
  for x: S.D
  for -p: S.D
  for -q: S.D
  {S.pick(I.Val, x, I.val(p), I.val(q)) == I.val(S.pick(S.D, x, p, q)) : I.Val}

def val_pick(x, p, q):
  match x:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      {==}

# The statement the induction carries: of a loop, its turns from any fuel
# and any (go, state), with the steps and the peak of the turns before.
def cntU(t: S.T, n: S.D, +d: S.D, ta: Nat, pa: Nat) -> I.Res:
  match t:
    case S.Iter{h}:
      I.count(I.Loop{I.plain(h)}, S.num(n), S.yes(S.left(d)), ta, pa, I.val(S.right(d)))
    case +t:
      I.count(I.plain(t), 0n, True{}, 0n, 0n, I.val(d))

def cntS(+t: S.T, +n: S.D, +d: S.D, ta: Nat, pa: Nat) -> I.Res:
  match t:
    case S.Iter{h}:
      I.Res{I.val(S.mean.go(S.Iter{h}, n, d)), Nat.add(ta, S.time.go(S.Iter{h}, n, d)), S.cells(S.mean.go(S.Iter{h}, n, d)), Nat.max(pa, S.peak.go(S.Iter{h}, n, d))}
    case +t:
      I.Res{I.val(S.mean.go(t, n, d)), S.time.go(t, n, d), S.made.go(t, n, d), S.peak.go(t, n, d)}

law center:
  for +t: S.T
  for +d: S.D
  for u: {cntU(t, S.left(d), d, 0n, 0n) == cntS(t, S.left(d), d, 0n, 0n) : I.Res}
  {I.count(I.plain(t), 0n, True{}, 0n, 0n, I.val(d)) == spec(t, d) : I.Res}

def center(t, d, u):
  match t:
    case S.Same{}:
      u
    case S.Drop{}:
      u
    case S.Left{}:
      u
    case S.Right{}:
      u
    case S.Both{p, q}:
      u
    case S.Then{p, q}:
      u
    case S.If{c, p, q}:
      u
    case S.Iter{+h}:
      -R = spec(S.Iter{h}, d)
      %Equal.sym(Nat, I.nat(I.left(I.val(d))), S.num(S.left(d)), nat_left(d)) : {I.count(I.Loop{I.plain(h)}, _, I.yes(I.left(I.val(d))), 0n, 0n, I.right(I.val(d))) == R : I.Res}
      %Equal.sym(I.Val, I.left(I.val(d)), I.val(S.left(d)), left_val(d)) : {I.count(I.Loop{I.plain(h)}, S.num(S.left(d)), I.yes(_), 0n, 0n, I.right(I.val(d))) == R : I.Res}
      %Equal.sym(Bool, I.yes(I.val(S.left(d))), S.yes(S.left(d)), yes_val(S.left(d))) : {I.count(I.Loop{I.plain(h)}, S.num(S.left(d)), _, 0n, 0n, I.right(I.val(d))) == R : I.Res}
      %Equal.sym(I.Val, I.right(I.val(d)), I.val(S.right(d)), right_val(d)) : {I.count(I.Loop{I.plain(h)}, S.num(S.left(d)), S.yes(S.left(d)), 0n, 0n, _) == R : I.Res}
      u
    case S.Lit{k}:
      u
    case S.Prim{o}:
      u

law cnt_ok:
  for +t: S.T
  for +n: S.D
  for +d: S.D
  for +ta: Nat
  for +pa: Nat
  {cntU(t, n, d, ta, pa) == cntS(t, n, d, ta, pa) : I.Res}

def cnt_ok(t, n, d, ta, pa):
  match t:
    case S.Same{}:
      {==}
    case S.Drop{}:
      {==}
    case S.Left{}:
      %left_val(d) : {I.Res{I.left(I.val(d)), 1n, 0n, 0n} == I.Res{_, 1n, 0n, 0n} : I.Res}
      {==}
    case S.Right{}:
      %right_val(d) : {I.Res{I.right(I.val(d)), 1n, 1n, 1n} == I.Res{_, 1n, 1n, 1n} : I.Res}
      {==}
    case S.Both{+p, +q}:
      -cp = I.count(I.plain(p), 0n, True{}, 0n, 0n, I.val(d))
      -cq = I.count(I.plain(q), 0n, True{}, 0n, 0n, I.val(d))
      -R = cntS(S.Both{p, q}, n, d, ta, pa)
      %Equal.sym(I.Res, cp, spec(p, d), center(p, d, cnt_ok(p, S.left(d), d, 0n, 0n))) : {I.rboth(_, cq) == R : I.Res}
      %Equal.sym(I.Res, cq, spec(q, d), center(q, d, cnt_ok(q, S.left(d), d, 0n, 0n))) : {I.rboth(spec(p, d), _) == R : I.Res}
      {==}
    case S.Then{+p, +q}:
      -cp = I.count(I.plain(p), 0n, True{}, 0n, 0n, I.val(d))
      -x = S.mean(p, d)
      -cq = I.count(I.plain(q), 0n, True{}, 0n, 0n, I.val(x))
      -R = cntS(S.Then{p, q}, n, d, ta, pa)
      %Equal.sym(I.Res, cp, spec(p, d), center(p, d, cnt_ok(p, S.left(d), d, 0n, 0n))) : {I.rthen(_, I.count(I.plain(q), 0n, True{}, 0n, 0n, I.rv(_))) == R : I.Res}
      %Equal.sym(I.Res, cq, spec(q, x), center(q, S.mean(p, d), cnt_ok(q, S.left(S.mean(p, d)), S.mean(p, d), 0n, 0n))) : {I.rthen(spec(p, d), _) == R : I.Res}
      {==}
    case S.If{+c, +p, +q}:
      -cc = I.count(I.plain(c), 0n, True{}, 0n, 0n, I.val(d))
      -x = S.mean(c, d)
      -pk = {I.Pick{I.plain(p), I.plain(q)} : I.Code}
      -R = cntS(S.If{c, p, q}, n, d, ta, pa)
      %Equal.sym(I.Res, cc, spec(c, d), center(c, d, cnt_ok(c, S.left(d), d, 0n, 0n))) : {I.rif(_, I.count(pk, 0n, I.yes(I.rv(_)), 0n, 0n, I.val(d))) == R : I.Res}
      %Equal.sym(Bool, I.yes(I.val(x)), S.yes(x), yes_val(S.mean(c, d))) : {I.rif(spec(c, d), I.count(pk, 0n, _, 0n, 0n, I.val(d))) == R : I.Res}
      %Equal.sym(I.Res, I.count(pk, 0n, S.yes(x), 0n, 0n, I.val(d)), S.pick(I.Res, x, spec(p, d), spec(q, d)), cpick_ok(I.plain(p), I.plain(q), I.val(d), S.mean(c, d), spec(p, d), spec(q, d), center(p, d, cnt_ok(p, S.left(d), d, 0n, 0n)), center(q, d, cnt_ok(q, S.left(d), d, 0n, 0n)))) : {I.rif(spec(c, d), _) == R : I.Res}
      %Equal.sym(I.Res, S.pick(I.Res, x, spec(p, d), spec(q, d)), I.Res{S.pick(I.Val, x, I.val(S.mean(p, d)), I.val(S.mean(q, d))), S.pick(Nat, x, S.time(p, d), S.time(q, d)), S.pick(Nat, x, S.made(p, d), S.made(q, d)), S.pick(Nat, x, S.peak(p, d), S.peak(q, d))}, res_pick(S.mean(c, d), I.val(S.mean(p, d)), I.val(S.mean(q, d)), S.time(p, d), S.time(q, d), S.made(p, d), S.made(q, d), S.peak(p, d), S.peak(q, d))) : {I.rif(spec(c, d), _) == R : I.Res}
      %Equal.sym(I.Val, S.pick(I.Val, x, I.val(S.mean(p, d)), I.val(S.mean(q, d))), I.val(S.pick(S.D, x, S.mean(p, d), S.mean(q, d))), val_pick(S.mean(c, d), S.mean(p, d), S.mean(q, d))) : {I.rif(spec(c, d), I.Res{_, S.pick(Nat, x, S.time(p, d), S.time(q, d)), S.pick(Nat, x, S.made(p, d), S.made(q, d)), S.pick(Nat, x, S.peak(p, d), S.peak(q, d))}) == R : I.Res}
      {==}
    case S.Iter{+h}:
      match n:
        case S.Atom{}:
          %cells_val(S.right(d)) : {I.rend(ta, pa, I.val(S.right(d))) == I.Res{I.val(S.right(d)), Nat.add(ta, 1n), _, Nat.max(pa, _)} : I.Res}
          {==}
        case S.Pair{+a, +b}:
          match d:
            case S.Atom{}:
              %Equal.sym(S.D, S.mean.go(S.Iter{h}, b, S.Atom{}), S.Atom{}, stop_atom(h, b)) : {I.rend(ta, pa, I.Num{0n}) == I.Res{I.val(_), Nat.add(ta, S.time.go(S.Iter{h}, b, S.Atom{})), S.cells(_), Nat.max(pa, S.peak.go(S.Iter{h}, b, S.Atom{}))} : I.Res}
              %Equal.sym(Nat, S.time.go(S.Iter{h}, b, S.Atom{}), 1n, tstop_atom(h, b)) : {I.rend(ta, pa, I.Num{0n}) == I.Res{I.Num{0n}, Nat.add(ta, _), 0n, Nat.max(pa, S.peak.go(S.Iter{h}, b, S.Atom{}))} : I.Res}
              %Equal.sym(Nat, S.peak.go(S.Iter{h}, b, S.Atom{}), 0n, pstop_atom(h, b)) : {I.rend(ta, pa, I.Num{0n}) == I.Res{I.Num{0n}, Nat.add(ta, 1n), 0n, Nat.max(pa, _)} : I.Res}
              {==}
            case S.Pair{+go, +s}:
              match go:
                case S.Atom{}:
                  -st = {S.Pair{S.Atom{}, s} : S.D}
                  %Equal.sym(S.D, S.mean.go(S.Iter{h}, b, st), s, stop_pair(h, b, s)) : {I.rend(ta, pa, I.val(s)) == I.Res{I.val(_), Nat.add(ta, S.time.go(S.Iter{h}, b, st)), S.cells(_), Nat.max(pa, S.peak.go(S.Iter{h}, b, st))} : I.Res}
                  %Equal.sym(Nat, S.time.go(S.Iter{h}, b, st), 1n, tstop_pair(h, b, s)) : {I.rend(ta, pa, I.val(s)) == I.Res{I.val(s), Nat.add(ta, _), S.cells(s), Nat.max(pa, S.peak.go(S.Iter{h}, b, st))} : I.Res}
                  %Equal.sym(Nat, S.peak.go(S.Iter{h}, b, st), S.cells(s), pstop_pair(h, b, s)) : {I.rend(ta, pa, I.val(s)) == I.Res{I.val(s), Nat.add(ta, 1n), S.cells(s), Nat.max(pa, _)} : I.Res}
                  %cells_val(s) : {I.rend(ta, pa, I.val(s)) == I.Res{I.val(s), Nat.add(ta, 1n), _, Nat.max(pa, _)} : I.Res}
                  {==}
                case S.Pair{x, y}:
                  -lp = {I.Loop{I.plain(h)} : I.Code}
                  -ch = I.count(I.plain(h), 0n, True{}, 0n, 0n, I.val(s))
                  -r = S.mean(h, s)
                  -th = S.time(h, s)
                  -ph = S.peak(h, s)
                  -dn = {S.Pair{S.left(r), S.right(r)} : S.D}
                  -tn = S.time.go(S.Iter{h}, b, dn)
                  -pn = S.peak.go(S.Iter{h}, b, dn)
                  -mn = S.mean.go(S.Iter{h}, b, dn)
                  -vs = I.vcells(I.val(s))
                  -R = {I.Res{I.val(mn), Nat.add(ta, Nat.add(1n+th, tn)), S.cells(mn), Nat.max(pa, Nat.max(Nat.add(S.cells(s), ph), pn))} : I.Res}
                  %Equal.sym(I.Res, ch, spec(h, s), center(h, s, cnt_ok(h, S.left(s), s, 0n, 0n))) : {I.count(lp, S.num(b), I.yes(I.left(I.rv(_))), Nat.add(ta, 1n+I.rt(_)), Nat.max(pa, Nat.add(vs, I.rp(_))), I.right(I.rv(_))) == R : I.Res}
                  -lhs = I.count(lp, S.num(b), I.yes(I.left(I.val(r))), Nat.add(ta, 1n+th), Nat.max(pa, Nat.add(vs, ph)), I.right(I.val(r)))
                  %add_assoc(ta, 1n+S.time(h, s), S.time.go(S.Iter{h}, b, S.Pair{S.left(S.mean(h, s)), S.right(S.mean(h, s))})) : {lhs == I.Res{I.val(mn), _, S.cells(mn), Nat.max(pa, Nat.max(Nat.add(S.cells(s), ph), pn))} : I.Res}
                  %max_assoc(pa, Nat.add(S.cells(s), S.peak(h, s)), S.peak.go(S.Iter{h}, b, S.Pair{S.left(S.mean(h, s)), S.right(S.mean(h, s))})) : {lhs == I.Res{I.val(mn), Nat.add(Nat.add(ta, 1n+th), tn), S.cells(mn), _} : I.Res}
                  %cnt_ok(t, b, S.Pair{S.left(S.mean(h, s)), S.right(S.mean(h, s))}, Nat.add(ta, 1n+S.time(h, s)), Nat.max(pa, Nat.add(S.cells(s), S.peak(h, s)))) : {lhs == _ : I.Res}
                  %yes_val(S.left(S.mean(h, s))) : {lhs == I.count(lp, S.num(b), _, Nat.add(ta, 1n+th), Nat.max(pa, Nat.add(S.cells(s), ph)), I.val(S.right(r))) : I.Res}
                  %left_val(S.mean(h, s)) : {lhs == I.count(lp, S.num(b), I.yes(_), Nat.add(ta, 1n+th), Nat.max(pa, Nat.add(S.cells(s), ph)), I.val(S.right(r))) : I.Res}
                  %right_val(S.mean(h, s)) : {lhs == I.count(lp, S.num(b), I.yes(I.left(I.val(r))), Nat.add(ta, 1n+th), Nat.max(pa, Nat.add(S.cells(s), ph)), _) : I.Res}
                  %cells_val(s) : {lhs == I.count(lp, S.num(b), I.yes(I.left(I.val(r))), Nat.add(ta, 1n+th), Nat.max(pa, Nat.add(_, ph)), I.right(I.val(r))) : I.Res}
                  {==}
    case S.Lit{k}:
      %L.number(k) : {I.Res{I.Num{k}, 1n, 1n, 1n} == I.Res{_, 1n, 1n, 1n} : I.Res}
      {==}
    case S.Prim{+o}:
      %op_val(o, d) : {I.Res{I.op(o, I.val(d)), 1n, S.gives(o), S.gives(o)} == I.Res{_, 1n, S.gives(o), S.gives(o)} : I.Res}
      {==}

def L.steps(t, d):
  +t1 = t
  +d1 = d
  %Equal.sym(I.Res, I.count(I.plain(t1), 0n, True{}, 0n, 0n, I.val(d1)), spec(t1, d1), center(t1, d1, cnt_ok(t1, S.left(d1), d1, 0n, 0n))) : {I.rt(_) == S.time(t1, d1) : Nat}
  {==}

def L.cells(t, d):
  +t1 = t
  +d1 = d
  %Equal.sym(I.Res, I.count(I.plain(t1), 0n, True{}, 0n, 0n, I.val(d1)), spec(t1, d1), center(t1, d1, cnt_ok(t1, S.left(d1), d1, 0n, 0n))) : {Nat.add(I.vcells(I.val(d1)), I.rp(_)) == S.space(t1, d1) : Nat}
  %cells_val(d1) : {Nat.add(I.vcells(I.val(d1)), S.peak(t1, d1)) == Nat.add(_, S.peak(t1, d1)) : Nat}
  {==}

# The bound
# ---------

# No more than.
law le_refl:
  for a: Nat
  {Nat.is_le(a, a) == True{} : Bool}

def le_refl(a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      le_refl(p)

law le_zero:
  for c: Nat
  {Nat.is_le(0n, c) == True{} : Bool}

def le_zero(c):
  match c:
    case 0n:
      {==}
    case 1n+p:
      {==}

law le_trans:
  for a: Nat
  for b: Nat
  for c: Nat
  for h1: {Nat.is_le(a, b) == True{} : Bool}
  for h2: {Nat.is_le(b, c) == True{} : Bool}
  {Nat.is_le(a, c) == True{} : Bool}

def le_trans(a, b, c, h1, h2):
  match a:
    case 0n:
      le_zero(c)
    case 1n+ap:
      match b:
        case 0n:
          ft({Nat.is_le(1n+ap, c) == True{} : Bool}, h1)
        case 1n+bp:
          match c:
            case 0n:
              h2
            case 1n+cp:
              le_trans(ap, bp, cp, h1, h2)

law le_succ:
  for n: Nat
  {Nat.is_le(n, 1n+n) == True{} : Bool}

def le_succ(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      le_succ(p)

law le_add_l:
  for a: Nat
  for b: Nat
  {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}

def le_add_l(a, b):
  match a:
    case 0n:
      le_zero(b)
    case 1n+p:
      le_add_l(p, b)

law le_add_r:
  for a: Nat
  for +b: Nat
  {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}

def le_add_r(a, b):
  match a:
    case 0n:
      le_refl(b)
    case 1n++p:
      le_trans(b, Nat.add(p, b), 1n+Nat.add(p, b), le_add_r(p, b), le_succ(Nat.add(p, b)))

law le_add:
  for a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  for h1: {Nat.is_le(a, b) == True{} : Bool}
  for h2: {Nat.is_le(c, d) == True{} : Bool}
  {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}

def le_add(a, b, c, d, h1, h2):
  match a:
    case 0n:
      le_trans(c, d, Nat.add(b, d), h2, le_add_r(b, d))
    case 1n+ap:
      match b:
        case 0n:
          ft({Nat.is_le(1n+Nat.add(ap, c), d) == True{} : Bool}, h1)
        case 1n+bp:
          le_add(ap, bp, c, d, h1, h2)

def NotZ(n: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+p:
      Unit

law sz:
  for -A: Type
  for -n: Nat
  for e: {1n+n == 0n : Nat}
  A

def sz(A, n, e):
  Empty.absurd(A, (%e : NotZ(_); Unit{}))

law add_eq0_l:
  for a: Nat
  for -b: Nat
  for e: {Nat.add(a, b) == 0n : Nat}
  {a == 0n : Nat}

def add_eq0_l(a, b, e):
  match a:
    case 0n:
      {==}
    case 1n+p:
      sz({1n+p == 0n : Nat}, Nat.add(p, b), e)

law add_eq0_r:
  for a: Nat
  for -b: Nat
  for e: {Nat.add(a, b) == 0n : Nat}
  {b == 0n : Nat}

def add_eq0_r(a, b, e):
  match a:
    case 0n:
      e
    case 1n+p:
      sz({b == 0n : Nat}, Nat.add(p, b), e)

# A term with no loop takes no more steps than it has forms.
law pick_le:
  for x: S.D
  for +a: Nat
  for +b: Nat
  for +fa: Nat
  for +fb: Nat
  for h1: {Nat.is_le(a, fa) == True{} : Bool}
  for h2: {Nat.is_le(b, fb) == True{} : Bool}
  {Nat.is_le(S.pick(Nat, x, a, b), Nat.add(fa, fb)) == True{} : Bool}

def pick_le(x, a, b, fa, fb, h1, h2):
  match x:
    case S.Atom{}:
      le_trans(b, fb, Nat.add(fa, fb), h2, le_add_r(fa, fb))
    case S.Pair{u, v}:
      le_trans(a, fa, Nat.add(fa, fb), h1, le_add_l(fa, fb))

law flat_time:
  for +b: S.T
  for +d: S.D
  for +e: {S.loops(b) == 0n : Nat}
  {Nat.is_le(S.time(b, d), S.forms(b)) == True{} : Bool}

def flat_time(b, d, e):
  match b:
    case S.Same{}:
      {==}
    case S.Drop{}:
      {==}
    case S.Left{}:
      {==}
    case S.Right{}:
      {==}
    case S.Both{+p, +q}:
      le_add(S.time(p, d), S.forms(p), S.time(q, d), S.forms(q), flat_time(p, d, add_eq0_l(S.loops(p), S.loops(q), e)), flat_time(q, d, add_eq0_r(S.loops(p), S.loops(q), e)))
    case S.Then{+p, +q}:
      le_add(S.time(p, d), S.forms(p), S.time(q, S.mean(p, d)), S.forms(q), flat_time(p, d, add_eq0_l(S.loops(p), S.loops(q), e)), flat_time(q, S.mean(p, d), add_eq0_r(S.loops(p), S.loops(q), e)))
    case S.If{+c, +p, +q}:
      le_add(S.time(c, d), S.forms(c), S.pick(Nat, S.mean(c, d), S.time(p, d), S.time(q, d)), Nat.add(S.forms(p), S.forms(q)), flat_time(c, d, add_eq0_l(S.loops(c), Nat.add(S.loops(p), S.loops(q)), e)), pick_le(S.mean(c, d), S.time(p, d), S.time(q, d), S.forms(p), S.forms(q), flat_time(p, d, add_eq0_l(S.loops(p), S.loops(q), add_eq0_r(S.loops(c), Nat.add(S.loops(p), S.loops(q)), e))), flat_time(q, d, add_eq0_r(S.loops(p), S.loops(q), add_eq0_r(S.loops(c), Nat.add(S.loops(p), S.loops(q)), e)))))
    case S.Iter{h}:
      sz({Nat.is_le(S.time(S.Iter{h}, d), 1n+S.forms(h)) == True{} : Bool}, S.loops(h), e)
    case S.Lit{k}:
      {==}
    case S.Prim{o}:
      {==}

# A bound is checked to have no loop before it is given.
def unsome(m: Maybe<&2, S.T>, d: S.T) -> S.T:
  match m:
    case None{}:
      d
    case Some{x}:
      x

def IsNone(m: Maybe<&2, S.T>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{x}:
      Empty

law none_some:
  for -A: Type
  for -b: S.T
  for e: {None{} == Some{b} : Maybe<&2, S.T>}
  A

def none_some(A, b, e):
  Empty.absurd(A, (%e : IsNone(_); Unit{}))

law isz_ok:
  for n: Nat
  for e: {B.isz(n) == True{} : Bool}
  {n == 0n : Nat}

def isz_ok(n, e):
  match n:
    case 0n:
      {==}
    case 1n+p:
      ft({1n+p == 0n : Nat}, e)

law closed_flag:
  for +b0: S.T
  for f: Bool
  for -b: S.T
  for ef: {B.isz(S.loops(b0)) == f : Bool}
  for e: {B.closed(f, b0) == Some{b} : Maybe<&2, S.T>}
  {S.loops(b) == 0n : Nat}

def closed_flag(b0, f, b, ef, e):
  match f:
    case True{}:
      %e : {S.loops(unsome(_, b0)) == 0n : Nat}
      isz_ok(S.loops(b0), ef)
    case False{}:
      none_some({S.loops(b) == 0n : Nat}, b, e)

law closed_check:
  for +b0: S.T
  for -b: S.T
  for e: {B.check(b0) == Some{b} : Maybe<&2, S.T>}
  {S.loops(b) == 0n : Nat}

def closed_check(b0, b, e):
  closed_flag(b0, B.isz(S.loops(b0)), b, {==}, e)

law closed_fin:
  for t: B.Q
  for p: B.Q
  for -b: S.T
  for e: {B.fin(t, p) == Some{b} : Maybe<&2, S.T>}
  {S.loops(b) == 0n : Nat}

def closed_fin(t, p, b, e):
  match t:
    case B.Inf{}:
      none_some({S.loops(b) == 0n : Nat}, b, e)
    case B.Kc{k}:
      match p:
        case B.Inf{}:
          none_some({S.loops(b) == 0n : Nat}, b, e)
        case B.Kc{j}:
          closed_check(B.term(B.Kc{k}, B.Kc{j}), b, e)
        case B.Tm{j, f}:
          closed_check(B.term(B.Kc{k}, B.Tm{j, f}), b, e)
    case B.Tm{k, x}:
      match p:
        case B.Inf{}:
          none_some({S.loops(b) == 0n : Nat}, b, e)
        case B.Kc{j}:
          closed_check(B.term(B.Tm{k, x}, B.Kc{j}), b, e)
        case B.Tm{j, f}:
          closed_check(B.term(B.Tm{k, x}, B.Tm{j, f}), b, e)

law closed_res:
  for r: B.R
  for -b: S.T
  for e: {B.result(r) == Some{b} : Maybe<&2, S.T>}
  {S.loops(b) == 0n : Nat}

def closed_res(r, b, e):
  match r:
    case B.R{t, m, g, o}:
      closed_fin(t, B.qadd(m, g), b, e)

def L.closed(t, b, e):
  closed_res(B.an(t, B.Ex{B.any()}), b, e)

def L.ahead(t, b, d, e):
  +b1 = b
  flat_time(b1, d, closed_res(B.an(t, B.Ex{B.any()}), b1, e))

# Sums and maxima, rearranged.
law add_comm:
  for a: Nat
  for +b: Nat
  {Nat.add(a, b) == Nat.add(b, a) : Nat}

def add_comm(a, b):
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add_zero_r(b))
    case 1n++p:
      %Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add_succ_r(b, p)) : {1n+Nat.add(p, b) == _ : Nat}
      %add_comm(p, b) : {1n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

law add_swap_r:
  for i: Nat
  for +j: Nat
  for +n: Nat
  {Nat.add(Nat.add(i, j), n) == Nat.add(Nat.add(i, n), j) : Nat}

def add_swap_r(i, j, n):
  match i:
    case 0n:
      add_comm(j, n)
    case 1n+p:
      %add_swap_r(p, j, n) : {1n+Nat.add(Nat.add(p, j), n) == 1n+_ : Nat}
      {==}

law add_left_comm:
  for j: Nat
  for +a: Nat
  for +b: Nat
  {Nat.add(j, Nat.add(a, b)) == Nat.add(a, Nat.add(j, b)) : Nat}

def add_left_comm(j, a, b):
  match j:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.add(a, 1n+Nat.add(p, b)), 1n+Nat.add(a, Nat.add(p, b)), add_succ_r(a, Nat.add(p, b))) : {1n+Nat.add(p, Nat.add(a, b)) == _ : Nat}
      %add_left_comm(p, a, b) : {1n+Nat.add(p, Nat.add(a, b)) == 1n+_ : Nat}
      {==}

law add_shuffle:
  for i: Nat
  for +j: Nat
  for +a: Nat
  for +b: Nat
  {Nat.add(Nat.add(i, j), Nat.add(a, b)) == Nat.add(Nat.add(i, a), Nat.add(j, b)) : Nat}

def add_shuffle(i, j, a, b):
  match i:
    case 0n:
      add_left_comm(j, a, b)
    case 1n+p:
      %add_shuffle(p, j, a, b) : {1n+Nat.add(Nat.add(p, j), Nat.add(a, b)) == 1n+_ : Nat}
      {==}

law sub_zero:
  for n: Nat
  {Nat.sub(n, 0n) == n : Nat}

def sub_zero(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

# (a - b) + b is the larger of the two.
law sub_add_max:
  for +a: Nat
  for +b: Nat
  {Nat.add(Nat.sub(a, b), b) == Nat.max(a, b) : Nat}

def sub_add_max(a, b):
  match a:
    case 0n:
      {==}
    case 1n++ap:
      match b:
        case 0n:
          add_zero_r(1n+ap)
        case 1n++bp:
          %Equal.sym(Nat, Nat.add(Nat.sub(ap, bp), 1n+bp), 1n+Nat.add(Nat.sub(ap, bp), bp), add_succ_r(Nat.sub(ap, bp), bp)) : {_ == 1n+Nat.max(ap, bp) : Nat}
          %sub_add_max(ap, bp) : {1n+Nat.add(Nat.sub(ap, bp), bp) == 1n+_ : Nat}
          {==}

law max_le:
  for a: Nat
  for b: Nat
  for h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.max(a, b) == b : Nat}

def max_le(a, b, h):
  match a:
    case 0n:
      {==}
    case 1n+ap:
      match b:
        case 0n:
          ft({1n+ap == 0n : Nat}, h)
        case 1n+bp:
          %max_le(ap, bp, h) : {1n+Nat.max(ap, bp) == 1n+_ : Nat}
          {==}

law max_comm:
  for a: Nat
  for b: Nat
  {Nat.max(a, b) == Nat.max(b, a) : Nat}

def max_comm(a, b):
  match a:
    case 0n:
      match b:
        case 0n:
          {==}
        case 1n+bp:
          {==}
    case 1n+ap:
      match b:
        case 0n:
          {==}
        case 1n+bp:
          %max_comm(ap, bp) : {1n+Nat.max(ap, bp) == 1n+_ : Nat}
          {==}

law sub_le0:
  for a: Nat
  for b: Nat
  for h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.sub(a, b) == 0n : Nat}

def sub_le0(a, b, h):
  match a:
    case 0n:
      {==}
    case 1n+ap:
      match b:
        case 0n:
          ft({1n+ap == 0n : Nat}, h)
        case 1n+bp:
          sub_le0(ap, bp, h)

law sub_add_le:
  for i: Nat
  for j: Nat
  for n: Nat
  for h: {Nat.is_le(j, i) == True{} : Bool}
  {Nat.add(Nat.sub(i, j), n) == Nat.sub(Nat.add(i, n), j) : Nat}

def sub_add_le(i, j, n, h):
  match i:
    case 0n:
      match j:
        case 0n:
          Equal.sym(Nat, Nat.sub(n, 0n), n, sub_zero(n))
        case 1n+jp:
          ft({n == Nat.sub(n, 1n+jp) : Nat}, h)
    case 1n+ip:
      match j:
        case 0n:
          {==}
        case 1n+jp:
          sub_add_le(ip, jp, n, h)

# Costs, as terms
# ---------------

law on_c:
  for -o: S.Op
  for -e: S.T
  for -f: S.T
  for he: {S.loops(e) == 0n : Nat}
  for hf: {S.loops(f) == 0n : Nat}
  {S.loops(B.on(o, e, f)) == 0n : Nat}

def on_c(o, e, f, he, hf):
  %Equal.sym(Nat, S.loops(e), 0n, he) : {Nat.add(Nat.add(_, S.loops(f)), 0n) == 0n : Nat}
  %Equal.sym(Nat, S.loops(f), 0n, hf) : {Nat.add(Nat.add(0n, _), 0n) == 0n : Nat}
  {==}

law maxt_c:
  for -e: S.T
  for -f: S.T
  for he: {S.loops(e) == 0n : Nat}
  for hf: {S.loops(f) == 0n : Nat}
  {S.loops(B.maxt(e, f)) == 0n : Nat}

def maxt_c(e, f, he, hf):
  %Equal.sym(Nat, S.loops(e), 0n, he) : {Nat.add(Nat.add(_, S.loops(f)), 0n) == 0n : Nat}
  %Equal.sym(Nat, S.loops(f), 0n, hf) : {Nat.add(Nat.add(0n, _), 0n) == 0n : Nat}
  {==}

law on_add_v:
  for +e: S.T
  for +f: S.T
  for +d: S.D
  {S.num(S.mean(B.on(S.Add{}, e, f), d)) == Nat.add(S.num(S.mean(e, d)), S.num(S.mean(f, d))) : Nat}

def on_add_v(e, f, d):
  num_nat(Nat.add(S.num(S.mean(e, d)), S.num(S.mean(f, d))))

law on_sub_v:
  for +e: S.T
  for +f: S.T
  for +d: S.D
  {S.num(S.mean(B.on(S.Sub{}, e, f), d)) == Nat.sub(S.num(S.mean(e, d)), S.num(S.mean(f, d))) : Nat}

def on_sub_v(e, f, d):
  num_nat(Nat.sub(S.num(S.mean(e, d)), S.num(S.mean(f, d))))

law on_mul_v:
  for +e: S.T
  for +f: S.T
  for +d: S.D
  {S.num(S.mean(B.on(S.Mul{}, e, f), d)) == Nat.mul(S.num(S.mean(e, d)), S.num(S.mean(f, d))) : Nat}

def on_mul_v(e, f, d):
  num_nat(Nat.mul(S.num(S.mean(e, d)), S.num(S.mean(f, d))))

law maxt_v:
  for +a: S.T
  for +b: S.T
  for +d: S.D
  {S.num(S.mean(B.maxt(a, b), d)) == Nat.max(S.num(S.mean(a, d)), S.num(S.mean(b, d))) : Nat}

def maxt_v(a, b, d):
  %nat_num(Nat.add(S.num(S.nat(Nat.sub(S.num(S.mean(a, d)), S.num(S.mean(b, d))))), S.num(S.mean(b, d)))) : {_ == Nat.max(S.num(S.mean(a, d)), S.num(S.mean(b, d))) : Nat}
  %nat_num(Nat.sub(S.num(S.mean(a, d)), S.num(S.mean(b, d)))) : {Nat.add(_, S.num(S.mean(b, d))) == Nat.max(S.num(S.mean(a, d)), S.num(S.mean(b, d))) : Nat}
  sub_add_max(S.num(S.mean(a, d)), S.num(S.mean(b, d)))

law addt_v:
  for k: Nat
  for +e: S.T
  for +d: S.D
  {S.num(S.mean(B.addt(k, e), d)) == Nat.add(k, S.num(S.mean(e, d))) : Nat}

def addt_v(k, e, d):
  match k:
    case 0n:
      {==}
    case 1n++p:
      %nat_num(Nat.add(S.num(S.nat(p)), S.num(S.mean(e, d)))) : {1n+_ == 1n+Nat.add(p, S.num(S.mean(e, d))) : Nat}
      %nat_num(p) : {1n+Nat.add(_, S.num(S.mean(e, d))) == 1n+Nat.add(p, S.num(S.mean(e, d))) : Nat}
      {==}

law addt_c:
  for k: Nat
  for -e: S.T
  for he: {S.loops(e) == 0n : Nat}
  {S.loops(B.addt(k, e)) == 0n : Nat}

def addt_c(k, e, he):
  match k:
    case 0n:
      he
    case 1n+p:
      on_c(S.Add{}, S.Lit{1n+p}, e, {==}, he)

# Two facts at once. (A pair of proofs that may be used more than once.)
type And<-A: Data, -B: Data> is Data:
  Conj{l: A, r: B}

# A cost that is known, has no loop, and is x on the datum d.
def QE(q: B.Q, x: Nat, +d: S.D) -> Data:
  match q:
    case B.Inf{}:
      Empty
    case B.Kc{k}:
      {k == x : Nat}
    case B.Tm{k, +e}:
      And<{Nat.add(k, S.num(S.mean(e, d))) == x : Nat}, {S.loops(e) == 0n : Nat}>

law tm_v:
  for q: B.Q
  for -x: Nat
  for +d: S.D
  for h: QE(q, x, d)
  {S.num(S.mean(B.tm(q), d)) == x : Nat}

def tm_v(q, x, d, h):
  match q:
    case B.Inf{}:
      match h:
    case B.Kc{+k}:
      %h : {S.num(S.nat(k)) == _ : Nat}
      num_nat(k)
    case B.Tm{+k, +e}:
      match h:
        case Conj{hv, hc}:
          %hv : {S.num(S.mean(B.addt(k, e), d)) == _ : Nat}
          addt_v(k, e, d)

law tm_c:
  for q: B.Q
  for -x: Nat
  for -d: S.D
  for h: QE(q, x, d)
  {S.loops(B.tm(q)) == 0n : Nat}

def tm_c(q, x, d, h):
  match q:
    case B.Inf{}:
      match h:
    case B.Kc{k}:
      {==}
    case B.Tm{k, e}:
      match h:
        case Conj{hv, hc}:
          addt_c(k, e, hc)

law qadd_e:
  for a: B.Q
  for b: B.Q
  for -x: Nat
  for -y: Nat
  for +d: S.D
  for ha: QE(a, x, d)
  for hb: QE(b, y, d)
  QE(B.qadd(a, b), Nat.add(x, y), d)

def qadd_e(a, b, x, y, d, ha, hb):
  match a:
    case B.Inf{}:
      match ha:
    case B.Kc{+i}:
      match b:
        case B.Inf{}:
          match hb:
        case B.Kc{+j}:
          %ha : {Nat.add(i, j) == Nat.add(_, y) : Nat}
          %hb : {Nat.add(i, j) == Nat.add(i, _) : Nat}
          {==}
        case B.Tm{+j, +f}:
          match hb:
            case Conj{hv, hc}:
              Conj{(%ha : {Nat.add(Nat.add(i, j), S.num(S.mean(f, d))) == Nat.add(_, y) : Nat}; %hv : {Nat.add(Nat.add(i, j), S.num(S.mean(f, d))) == Nat.add(i, _) : Nat}; add_assoc(i, j, S.num(S.mean(f, d)))), hc}
    case B.Tm{+i, +e}:
      match b:
        case B.Inf{}:
          match hb:
        case B.Kc{+j}:
          match ha:
            case Conj{hv, hc}:
              Conj{(%hv : {Nat.add(Nat.add(i, j), S.num(S.mean(e, d))) == Nat.add(_, y) : Nat}; %hb : {Nat.add(Nat.add(i, j), S.num(S.mean(e, d))) == Nat.add(Nat.add(i, S.num(S.mean(e, d))), _) : Nat}; add_swap_r(i, j, S.num(S.mean(e, d)))), hc}
        case B.Tm{+j, +f}:
          match ha:
            case Conj{hv, hc}:
              match hb:
                case Conj{hw, hd}:
                  Conj{(%hv : {Nat.add(Nat.add(i, j), S.num(S.mean(B.on(S.Add{}, e, f), d))) == Nat.add(_, y) : Nat}; %hw : {Nat.add(Nat.add(i, j), S.num(S.mean(B.on(S.Add{}, e, f), d))) == Nat.add(Nat.add(i, S.num(S.mean(e, d))), _) : Nat}; %Equal.sym(Nat, S.num(S.mean(B.on(S.Add{}, e, f), d)), Nat.add(S.num(S.mean(e, d)), S.num(S.mean(f, d))), on_add_v(e, f, d)) : {Nat.add(Nat.add(i, j), _) == Nat.add(Nat.add(i, S.num(S.mean(e, d))), Nat.add(j, S.num(S.mean(f, d)))) : Nat}; add_shuffle(i, j, S.num(S.mean(e, d)), S.num(S.mean(f, d)))), on_c(S.Add{}, e, f, hc, hd)}

law qmaxk_e:
  for le: Bool
  for +i: Nat
  for +j: Nat
  for +f: S.T
  for +d: S.D
  for el: {Nat.is_le(i, j) == le : Bool}
  for hc: {S.loops(f) == 0n : Nat}
  QE(B.qmaxk(le, i, j, f), Nat.max(i, Nat.add(j, S.num(S.mean(f, d)))), d)

def qmaxk_e(le, i, j, f, d, el, hc):
  match le:
    case True{}:
      Conj{Equal.sym(Nat, Nat.max(i, Nat.add(j, S.num(S.mean(f, d)))), Nat.add(j, S.num(S.mean(f, d))), max_le(i, Nat.add(j, S.num(S.mean(f, d))), le_trans(i, j, Nat.add(j, S.num(S.mean(f, d))), el, le_add_l(j, S.num(S.mean(f, d)))))), hc}
    case False{}:
      Conj{(%addt_v(j, f, d) : {S.num(S.mean(B.maxt(S.Lit{i}, B.addt(j, f)), d)) == Nat.max(i, _) : Nat}; %num_nat(i) : {S.num(S.mean(B.maxt(S.Lit{i}, B.addt(j, f)), d)) == Nat.max(_, S.num(S.mean(B.addt(j, f), d))) : Nat}; maxt_v(S.Lit{i}, B.addt(j, f), d)), maxt_c(S.Lit{i}, B.addt(j, f), {==}, addt_c(j, f, hc))}

law qmax_e:
  for a: B.Q
  for b: B.Q
  for -x: Nat
  for -y: Nat
  for +d: S.D
  for ha: QE(a, x, d)
  for hb: QE(b, y, d)
  QE(B.qmax(a, b), Nat.max(x, y), d)

def qmax_e(a, b, x, y, d, ha, hb):
  match a:
    case B.Inf{}:
      match ha:
    case B.Kc{+i}:
      match b:
        case B.Inf{}:
          match hb:
        case B.Kc{+j}:
          %ha : {Nat.max(i, j) == Nat.max(_, y) : Nat}
          %hb : {Nat.max(i, j) == Nat.max(i, _) : Nat}
          {==}
        case B.Tm{+j, +f}:
          match hb:
            case Conj{hv, hc}:
              %ha : QE(B.qmaxk(Nat.is_le(i, j), i, j, f), Nat.max(_, y), d)
              %hv : QE(B.qmaxk(Nat.is_le(i, j), i, j, f), Nat.max(i, _), d)
              qmaxk_e(Nat.is_le(i, j), i, j, f, d, {==}, hc)
    case B.Tm{+i, +e}:
      match b:
        case B.Inf{}:
          match hb:
        case B.Kc{+j}:
          match ha:
            case Conj{hv, hc}:
              %hv : QE(B.qmaxk(Nat.is_le(j, i), j, i, e), Nat.max(_, y), d)
              %hb : QE(B.qmaxk(Nat.is_le(j, i), j, i, e), Nat.max(Nat.add(i, S.num(S.mean(e, d))), _), d)
              %max_comm(j, Nat.add(i, S.num(S.mean(e, d)))) : QE(B.qmaxk(Nat.is_le(j, i), j, i, e), _, d)
              qmaxk_e(Nat.is_le(j, i), j, i, e, d, {==}, hc)
        case B.Tm{+j, +f}:
          match ha:
            case Conj{hv, hc}:
              match hb:
                case Conj{hw, hd}:
                  Conj{(%hv : {S.num(S.mean(B.maxt(B.addt(i, e), B.addt(j, f)), d)) == Nat.max(_, y) : Nat}; %hw : {S.num(S.mean(B.maxt(B.addt(i, e), B.addt(j, f)), d)) == Nat.max(Nat.add(i, S.num(S.mean(e, d))), _) : Nat}; %addt_v(i, e, d) : {S.num(S.mean(B.maxt(B.addt(i, e), B.addt(j, f)), d)) == Nat.max(_, Nat.add(j, S.num(S.mean(f, d)))) : Nat}; %addt_v(j, f, d) : {S.num(S.mean(B.maxt(B.addt(i, e), B.addt(j, f)), d)) == Nat.max(S.num(S.mean(B.addt(i, e), d)), _) : Nat}; maxt_v(B.addt(i, e), B.addt(j, f), d)), maxt_c(B.addt(i, e), B.addt(j, f), addt_c(i, e, hc), addt_c(j, f, hd))}

law qsubk_e:
  for le: Bool
  for +i: Nat
  for +j: Nat
  for +f: S.T
  for +d: S.D
  for el: {Nat.is_le(i, j) == le : Bool}
  for hc: {S.loops(f) == 0n : Nat}
  QE(B.qsubk(le, i, j, f), Nat.sub(i, Nat.add(j, S.num(S.mean(f, d)))), d)

def qsubk_e(le, i, j, f, d, el, hc):
  match le:
    case True{}:
      Equal.sym(Nat, Nat.sub(i, Nat.add(j, S.num(S.mean(f, d)))), 0n, sub_le0(i, Nat.add(j, S.num(S.mean(f, d))), le_trans(i, j, Nat.add(j, S.num(S.mean(f, d))), el, le_add_l(j, S.num(S.mean(f, d))))))
    case False{}:
      Conj{(%addt_v(j, f, d) : {S.num(S.mean(B.on(S.Sub{}, S.Lit{i}, B.addt(j, f)), d)) == Nat.sub(i, _) : Nat}; %num_nat(i) : {S.num(S.mean(B.on(S.Sub{}, S.Lit{i}, B.addt(j, f)), d)) == Nat.sub(_, S.num(S.mean(B.addt(j, f), d))) : Nat}; on_sub_v(S.Lit{i}, B.addt(j, f), d)), on_c(S.Sub{}, S.Lit{i}, B.addt(j, f), {==}, addt_c(j, f, hc))}

law qsubt_e:
  for le: Bool
  for +i: Nat
  for +e: S.T
  for +j: Nat
  for +d: S.D
  for el: {Nat.is_le(j, i) == le : Bool}
  for hc: {S.loops(e) == 0n : Nat}
  QE(B.qsubt(le, i, e, j), Nat.sub(Nat.add(i, S.num(S.mean(e, d))), j), d)

def qsubt_e(le, i, e, j, d, el, hc):
  match le:
    case True{}:
      Conj{sub_add_le(i, j, S.num(S.mean(e, d)), el), hc}
    case False{}:
      Conj{(%addt_v(i, e, d) : {S.num(S.mean(B.on(S.Sub{}, B.addt(i, e), S.Lit{j}), d)) == Nat.sub(_, j) : Nat}; %num_nat(j) : {S.num(S.mean(B.on(S.Sub{}, B.addt(i, e), S.Lit{j}), d)) == Nat.sub(S.num(S.mean(B.addt(i, e), d)), _) : Nat}; on_sub_v(B.addt(i, e), S.Lit{j}, d)), on_c(S.Sub{}, B.addt(i, e), S.Lit{j}, addt_c(i, e, hc), {==})}

law qsub_e:
  for a: B.Q
  for b: B.Q
  for -x: Nat
  for -y: Nat
  for +d: S.D
  for ha: QE(a, x, d)
  for hb: QE(b, y, d)
  QE(B.qsub(a, b), Nat.sub(x, y), d)

def qsub_e(a, b, x, y, d, ha, hb):
  match a:
    case B.Inf{}:
      match ha:
    case B.Kc{+i}:
      match b:
        case B.Inf{}:
          match hb:
        case B.Kc{+j}:
          %ha : {Nat.sub(i, j) == Nat.sub(_, y) : Nat}
          %hb : {Nat.sub(i, j) == Nat.sub(i, _) : Nat}
          {==}
        case B.Tm{+j, +f}:
          match hb:
            case Conj{hv, hc}:
              %ha : QE(B.qsubk(Nat.is_le(i, j), i, j, f), Nat.sub(_, y), d)
              %hv : QE(B.qsubk(Nat.is_le(i, j), i, j, f), Nat.sub(i, _), d)
              qsubk_e(Nat.is_le(i, j), i, j, f, d, {==}, hc)
    case B.Tm{+i, +e}:
      match b:
        case B.Inf{}:
          match hb:
        case B.Kc{+j}:
          match ha:
            case Conj{hv, hc}:
              %hv : QE(B.qsubt(Nat.is_le(j, i), i, e, j), Nat.sub(_, y), d)
              %hb : QE(B.qsubt(Nat.is_le(j, i), i, e, j), Nat.sub(Nat.add(i, S.num(S.mean(e, d))), _), d)
              qsubt_e(Nat.is_le(j, i), i, e, j, d, {==}, hc)
        case B.Tm{+j, +f}:
          match ha:
            case Conj{hv, hc}:
              match hb:
                case Conj{hw, hd}:
                  Conj{(%hv : {S.num(S.mean(B.on(S.Sub{}, B.addt(i, e), B.addt(j, f)), d)) == Nat.sub(_, y) : Nat}; %hw : {S.num(S.mean(B.on(S.Sub{}, B.addt(i, e), B.addt(j, f)), d)) == Nat.sub(Nat.add(i, S.num(S.mean(e, d))), _) : Nat}; %addt_v(i, e, d) : {S.num(S.mean(B.on(S.Sub{}, B.addt(i, e), B.addt(j, f)), d)) == Nat.sub(_, Nat.add(j, S.num(S.mean(f, d)))) : Nat}; %addt_v(j, f, d) : {S.num(S.mean(B.on(S.Sub{}, B.addt(i, e), B.addt(j, f)), d)) == Nat.sub(S.num(S.mean(B.addt(i, e), d)), _) : Nat}; on_sub_v(B.addt(i, e), B.addt(j, f), d)), on_c(S.Sub{}, B.addt(i, e), B.addt(j, f), addt_c(i, e, hc), addt_c(j, f, hd))}

law qafter_e:
  for -p: S.T
  for q: B.Q
  for -x: Nat
  for -d: S.D
  for h: QE(q, x, S.mean(p, d))
  for hp: {S.loops(p) == 0n : Nat}
  QE(B.qafter(p, q), x, d)

def qafter_e(p, q, x, d, h, hp):
  match q:
    case B.Inf{}:
      match h:
    case B.Kc{k}:
      h
    case B.Tm{k, e}:
      match h:
        case Conj{hv, hc}:
          Conj{hv, (%Equal.sym(Nat, S.loops(p), 0n, hp) : {Nat.add(_, S.loops(e)) == 0n : Nat}; hc)}

law pick_v:
  for m: S.D
  for -ta: S.D
  for -tb: S.D
  for -x: Nat
  for -y: Nat
  for ea: {S.num(ta) == x : Nat}
  for eb: {S.num(tb) == y : Nat}
  {S.num(S.pick(S.D, m, ta, tb)) == S.pick(Nat, m, x, y) : Nat}

def pick_v(m, ta, tb, x, y, ea, eb):
  match m:
    case S.Atom{}:
      eb
    case S.Pair{u, v}:
      ea

law pick_same:
  for m: S.D
  for -i: Nat
  {S.pick(Nat, m, i, i) == i : Nat}

def pick_same(m, i):
  match m:
    case S.Atom{}:
      {==}
    case S.Pair{u, v}:
      {==}

law eq_ok:
  for i: Nat
  for j: Nat
  for e: {Nat.is_eq(i, j) == True{} : Bool}
  {i == j : Nat}

def eq_ok(i, j, e):
  match i:
    case 0n:
      match j:
        case 0n:
          {==}
        case 1n+jp:
          ft({0n == 1n+jp : Nat}, e)
    case 1n+ip:
      match j:
        case 0n:
          ft({1n+ip == 0n : Nat}, e)
        case 1n+jp:
          %eq_ok(ip, jp, e) : {1n+ip == 1n+_ : Nat}
          {==}

law if_c:
  for -c: S.T
  for -p: S.T
  for -q: S.T
  for hc: {S.loops(c) == 0n : Nat}
  for hp: {S.loops(p) == 0n : Nat}
  for hq: {S.loops(q) == 0n : Nat}
  {S.loops(S.If{c, p, q}) == 0n : Nat}

def if_c(c, p, q, hc, hp, hq):
  %Equal.sym(Nat, S.loops(c), 0n, hc) : {Nat.add(_, Nat.add(S.loops(p), S.loops(q))) == 0n : Nat}
  %Equal.sym(Nat, S.loops(p), 0n, hp) : {Nat.add(_, S.loops(q)) == 0n : Nat}
  hq

law qpickk_e:
  for eq: Bool
  for +c: S.T
  for +i: Nat
  for +j: Nat
  for +d: S.D
  for ee: {Nat.is_eq(i, j) == eq : Bool}
  for hc: {S.loops(c) == 0n : Nat}
  QE(B.qpickk(eq, c, i, j), S.pick(Nat, S.mean(c, d), i, j), d)

def qpickk_e(eq, c, i, j, d, ee, hc):
  match eq:
    case True{}:
      %eq_ok(i, j, ee) : {i == S.pick(Nat, S.mean(c, d), i, _) : Nat}
      Equal.sym(Nat, S.pick(Nat, S.mean(c, d), i, i), i, pick_same(S.mean(c, d), i))
    case False{}:
      Conj{pick_v(S.mean(c, d), S.nat(i), S.nat(j), i, j, num_nat(i), num_nat(j)), if_c(c, S.Lit{i}, S.Lit{j}, hc, {==}, {==})}

law qpick_e:
  for +c: S.T
  for a: B.Q
  for b: B.Q
  for -x: Nat
  for -y: Nat
  for +d: S.D
  for ha: QE(a, x, d)
  for hb: QE(b, y, d)
  for hc: {S.loops(c) == 0n : Nat}
  QE(B.qpick(c, a, b), S.pick(Nat, S.mean(c, d), x, y), d)

def qpick_e(c, a, b, x, y, d, ha, hb, hc):
  match a:
    case B.Inf{}:
      match ha:
    case B.Kc{+i}:
      match b:
        case B.Inf{}:
          match hb:
        case B.Kc{+j}:
          %ha : QE(B.qpickk(Nat.is_eq(i, j), c, i, j), S.pick(Nat, S.mean(c, d), _, y), d)
          %hb : QE(B.qpickk(Nat.is_eq(i, j), c, i, j), S.pick(Nat, S.mean(c, d), i, _), d)
          qpickk_e(Nat.is_eq(i, j), c, i, j, d, {==}, hc)
        case B.Tm{+j, +f}:
          match hb:
            case Conj{hv, hd}:
              Conj{pick_v(S.mean(c, d), S.nat(i), S.mean(B.addt(j, f), d), x, y, (%ha : {S.num(S.nat(i)) == _ : Nat}; num_nat(i)), (%hv : {S.num(S.mean(B.addt(j, f), d)) == _ : Nat}; addt_v(j, f, d))), if_c(c, S.Lit{i}, B.addt(j, f), hc, {==}, addt_c(j, f, hd))}
    case B.Tm{+i, +e}:
      match b:
        case B.Inf{}:
          match hb:
        case B.Kc{+j}:
          match ha:
            case Conj{hv, hd}:
              Conj{pick_v(S.mean(c, d), S.mean(B.addt(i, e), d), S.nat(j), x, y, (%hv : {S.num(S.mean(B.addt(i, e), d)) == _ : Nat}; addt_v(i, e, d)), (%hb : {S.num(S.nat(j)) == _ : Nat}; num_nat(j))), if_c(c, B.addt(i, e), S.Lit{j}, hc, addt_c(i, e, hd), {==})}
        case B.Tm{+j, +f}:
          match ha:
            case Conj{hv, hd}:
              match hb:
                case Conj{hw, he}:
                  Conj{pick_v(S.mean(c, d), S.mean(B.addt(i, e), d), S.mean(B.addt(j, f), d), x, y, (%hv : {S.num(S.mean(B.addt(i, e), d)) == _ : Nat}; addt_v(i, e, d)), (%hw : {S.num(S.mean(B.addt(j, f), d)) == _ : Nat}; addt_v(j, f, d))), if_c(c, B.addt(i, e), B.addt(j, f), hc, addt_c(i, e, hd), addt_c(j, f, he))}

# A term with no loop
# -------------------

def IsEx(st: B.St) -> Data:
  match st:
    case B.Ex{s}:
      Unit
    case B.Ab{a}:
      Empty

def IsFlat(o: B.Out) -> Data:
  match o:
    case B.OFlat{s}:
      Unit
    case B.OAbs{a}:
      Empty

# How many cells a term with no loop holds at its peak beside those its
# answer may keep: what B.an's g says.
def gap(+t: S.T, +d: S.D) -> Nat:
  match t:
    case S.Both{p, q}:
      Nat.add(gap(p, d), gap(q, d))
    case S.Then{+p, +q}:
      Nat.max(Nat.sub(gap(p, d), S.made(q, S.mean(p, d))), gap(q, S.mean(p, d)))
    case S.If{+c, +p, +q}:
      Nat.max(Nat.sub(Nat.add(S.made(c, d), gap(c, d)), S.pick(Nat, S.mean(c, d), S.made(p, d), S.made(q, d))), S.pick(Nat, S.mean(c, d), gap(p, d), gap(q, d)))
    case _:
      0n

law max_split0:
  for b: Nat
  for g: Nat
  for -h: Nat
  {Nat.add(b, Nat.max(Nat.sub(g, b), h)) == Nat.max(g, Nat.add(b, h)) : Nat}

def max_split0(b, g, h):
  match b:
    case 0n:
      %sub_zero(g) : {Nat.max(Nat.sub(g, 0n), h) == Nat.max(_, h) : Nat}
      {==}
    case 1n+bp:
      match g:
        case 0n:
          {==}
        case 1n+gp:
          %max_split0(bp, gp, h) : {1n+Nat.add(bp, Nat.max(Nat.sub(gp, bp), h)) == 1n+_ : Nat}
          {==}

law max_split:
  for a: Nat
  for b: Nat
  for g: Nat
  for -h: Nat
  {Nat.add(Nat.add(a, b), Nat.max(Nat.sub(g, b), h)) == Nat.max(Nat.add(a, g), Nat.add(a, Nat.add(b, h))) : Nat}

def max_split(a, b, g, h):
  match a:
    case 0n:
      max_split0(b, g, h)
    case 1n+p:
      %max_split(p, b, g, h) : {1n+Nat.add(Nat.add(p, b), Nat.max(Nat.sub(g, b), h)) == 1n+_ : Nat}
      {==}

law if_gap:
  for m: S.D
  for a: Nat
  for mp: Nat
  for mq: Nat
  for -gp: Nat
  for -gq: Nat
  {Nat.add(S.pick(Nat, m, mp, mq), Nat.max(Nat.sub(a, S.pick(Nat, m, mp, mq)), S.pick(Nat, m, gp, gq))) == Nat.max(a, S.pick(Nat, m, Nat.add(mp, gp), Nat.add(mq, gq))) : Nat}

def if_gap(m, a, mp, mq, gp, gq):
  match m:
    case S.Atom{}:
      max_split0(mq, a, gq)
    case S.Pair{u, v}:
      max_split0(mp, a, gp)

# made + gap is the peak.
law made_gap:
  for +t: S.T
  for +d: S.D
  for +e: {S.loops(t) == 0n : Nat}
  {Nat.add(S.made(t, d), gap(t, d)) == S.peak(t, d) : Nat}

def made_gap(t, d, e):
  match t:
    case S.Same{}:
      {==}
    case S.Drop{}:
      {==}
    case S.Left{}:
      {==}
    case S.Right{}:
      {==}
    case S.Both{+p, +q}:
      %made_gap(p, d, add_eq0_l(S.loops(p), S.loops(q), e)) : {1n+Nat.add(Nat.add(S.made(p, d), S.made(q, d)), Nat.add(gap(p, d), gap(q, d))) == 1n+Nat.add(_, S.peak(q, d)) : Nat}
      %made_gap(q, d, add_eq0_r(S.loops(p), S.loops(q), e)) : {1n+Nat.add(Nat.add(S.made(p, d), S.made(q, d)), Nat.add(gap(p, d), gap(q, d))) == 1n+Nat.add(Nat.add(S.made(p, d), gap(p, d)), _) : Nat}
      %add_shuffle(S.made(p, d), S.made(q, d), gap(p, d), gap(q, d)) : {1n+Nat.add(Nat.add(S.made(p, d), S.made(q, d)), Nat.add(gap(p, d), gap(q, d))) == 1n+_ : Nat}
      {==}
    case S.Then{+p, +q}:
      %made_gap(p, d, add_eq0_l(S.loops(p), S.loops(q), e)) : {Nat.add(Nat.add(S.made(p, d), S.made(q, S.mean(p, d))), Nat.max(Nat.sub(gap(p, d), S.made(q, S.mean(p, d))), gap(q, S.mean(p, d)))) == Nat.max(_, Nat.add(S.made(p, d), S.peak(q, S.mean(p, d)))) : Nat}
      %made_gap(q, S.mean(p, d), add_eq0_r(S.loops(p), S.loops(q), e)) : {Nat.add(Nat.add(S.made(p, d), S.made(q, S.mean(p, d))), Nat.max(Nat.sub(gap(p, d), S.made(q, S.mean(p, d))), gap(q, S.mean(p, d)))) == Nat.max(Nat.add(S.made(p, d), gap(p, d)), Nat.add(S.made(p, d), _)) : Nat}
      max_split(S.made(p, d), S.made(q, S.mean(p, d)), gap(p, d), gap(q, S.mean(p, d)))
    case S.If{+c, +p, +q}:
      %made_gap(c, d, add_eq0_l(S.loops(c), Nat.add(S.loops(p), S.loops(q)), e)) : {Nat.add(S.pick(Nat, S.mean(c, d), S.made(p, d), S.made(q, d)), Nat.max(Nat.sub(Nat.add(S.made(c, d), gap(c, d)), S.pick(Nat, S.mean(c, d), S.made(p, d), S.made(q, d))), S.pick(Nat, S.mean(c, d), gap(p, d), gap(q, d)))) == Nat.max(_, S.pick(Nat, S.mean(c, d), S.peak(p, d), S.peak(q, d))) : Nat}
      %made_gap(p, d, add_eq0_l(S.loops(p), S.loops(q), add_eq0_r(S.loops(c), Nat.add(S.loops(p), S.loops(q)), e))) : {Nat.add(S.pick(Nat, S.mean(c, d), S.made(p, d), S.made(q, d)), Nat.max(Nat.sub(Nat.add(S.made(c, d), gap(c, d)), S.pick(Nat, S.mean(c, d), S.made(p, d), S.made(q, d))), S.pick(Nat, S.mean(c, d), gap(p, d), gap(q, d)))) == Nat.max(Nat.add(S.made(c, d), gap(c, d)), S.pick(Nat, S.mean(c, d), _, S.peak(q, d))) : Nat}
      %made_gap(q, d, add_eq0_r(S.loops(p), S.loops(q), add_eq0_r(S.loops(c), Nat.add(S.loops(p), S.loops(q)), e))) : {Nat.add(S.pick(Nat, S.mean(c, d), S.made(p, d), S.made(q, d)), Nat.max(Nat.sub(Nat.add(S.made(c, d), gap(c, d)), S.pick(Nat, S.mean(c, d), S.made(p, d), S.made(q, d))), S.pick(Nat, S.mean(c, d), gap(p, d), gap(q, d)))) == Nat.max(Nat.add(S.made(c, d), gap(c, d)), S.pick(Nat, S.mean(c, d), Nat.add(S.made(p, d), gap(p, d)), _)) : Nat}
      if_gap(S.mean(c, d), Nat.add(S.made(c, d), gap(c, d)), S.made(p, d), S.made(q, d), gap(p, d), gap(q, d))
    case S.Iter{h}:
      sz({Nat.add(S.made(S.Iter{h}, d), 0n) == S.peak(S.Iter{h}, d) : Nat}, S.loops(h), e)
    case S.Lit{k}:
      {==}
    case S.Prim{+o}:
      add_zero_r(S.gives(o))

# What B.an says of a term with no loop: its very steps and cells.
def FlatR(r: B.R, +t: S.T, +d: S.D) -> Data:
  match r:
    case B.R{tq, mq, gq, o}:
      And<QE(tq, S.time(t, d), d), And<QE(mq, S.made(t, d), d), And<QE(gq, gap(t, d), d), IsFlat(o)>>>

law oboth_flat:
  for o1: B.Out
  for o2: B.Out
  for h1: IsFlat(o1)
  for h2: IsFlat(o2)
  IsFlat(B.oboth(o1, o2))

def oboth_flat(o1, o2, h1, h2):
  match o1:
    case B.OFlat{x}:
      match o2:
        case B.OFlat{y}:
          Unit{}
        case B.OAbs{y}:
          match h2:
    case B.OAbs{x}:
      match h1:

law rboth_flat:
  for rp: B.R
  for rq: B.R
  for -p: S.T
  for -q: S.T
  for +d: S.D
  for hp: FlatR(rp, p, d)
  for hq: FlatR(rq, q, d)
  FlatR(B.rboth(rp, rq), S.Both{p, q}, d)

def rboth_flat(rp, rq, p, q, d, hp, hq):
  match rp:
    case B.R{+t1, +m1, +g1, o1}:
      match rq:
        case B.R{+t2, +m2, +g2, o2}:
          match hp:
            case Conj{ht1, Conj{hm1, Conj{hg1, hf1}}}:
              match hq:
                case Conj{ht2, Conj{hm2, Conj{hg2, hf2}}}:
                  Conj{qadd_e(B.Kc{1n}, B.qadd(t1, t2), 1n, Nat.add(S.time(p, d), S.time(q, d)), d, {==}, qadd_e(t1, t2, S.time(p, d), S.time(q, d), d, ht1, ht2)), Conj{qadd_e(B.Kc{1n}, B.qadd(m1, m2), 1n, Nat.add(S.made(p, d), S.made(q, d)), d, {==}, qadd_e(m1, m2, S.made(p, d), S.made(q, d), d, hm1, hm2)), Conj{qadd_e(g1, g2, gap(p, d), gap(q, d), d, hg1, hg2), oboth_flat(o1, o2, hf1, hf2)}}}

law othen_flat:
  for o: B.Out
  for h: IsFlat(o)
  IsFlat(B.othen(o))

def othen_flat(o, h):
  match o:
    case B.OFlat{s}:
      Unit{}
    case B.OAbs{a}:
      match h:

law rthen_flat:
  for +p: S.T
  for -q: S.T
  for +d: S.D
  for rp: B.R
  for rq: B.R
  for hp: FlatR(rp, p, d)
  for hq: FlatR(rq, q, S.mean(p, d))
  for +ep: {S.loops(p) == 0n : Nat}
  FlatR(B.rthen(p, rp, rq), S.Then{p, q}, d)

def rthen_flat(p, q, d, rp, rq, hp, hq, ep):
  match rp:
    case B.R{+t1, +m1, +g1, o1}:
      match o1:
        case B.OFlat{s}:
          match rq:
            case B.R{+t2, +m2, +g2, o2}:
              match hp:
                case Conj{ht1, Conj{hm1, Conj{hg1, hf1}}}:
                  match hq:
                    case Conj{ht2, Conj{+hm2, Conj{hg2, hf2}}}:
                      Conj{qadd_e(B.Kc{1n}, B.qadd(t1, B.qafter(p, t2)), 1n, Nat.add(S.time(p, d), S.time(q, S.mean(p, d))), d, {==}, qadd_e(t1, B.qafter(p, t2), S.time(p, d), S.time(q, S.mean(p, d)), d, ht1, qafter_e(p, t2, S.time(q, S.mean(p, d)), d, ht2, ep))), Conj{qadd_e(m1, B.qafter(p, m2), S.made(p, d), S.made(q, S.mean(p, d)), d, hm1, qafter_e(p, m2, S.made(q, S.mean(p, d)), d, hm2, ep)), Conj{qmax_e(B.qsub(g1, B.qafter(p, m2)), B.qafter(p, g2), Nat.sub(gap(p, d), S.made(q, S.mean(p, d))), gap(q, S.mean(p, d)), d, qsub_e(g1, B.qafter(p, m2), gap(p, d), S.made(q, S.mean(p, d)), d, hg1, qafter_e(p, m2, S.made(q, S.mean(p, d)), d, hm2, ep)), qafter_e(p, g2, gap(q, S.mean(p, d)), d, hg2, ep)), othen_flat(o2, hf2)}}}
        case B.OAbs{s}:
          match hp:
            case Conj{ht1, Conj{hm1, Conj{hg1, hf1}}}:
              match hf1:

law oif_flat:
  for -s: B.Sh
  for o1: B.Out
  for o2: B.Out
  for h1: IsFlat(o1)
  for h2: IsFlat(o2)
  IsFlat(B.oif(B.OFlat{s}, o1, o2))

def oif_flat(s, o1, o2, h1, h2):
  match o1:
    case B.OFlat{x}:
      match o2:
        case B.OFlat{y}:
          Unit{}
        case B.OAbs{y}:
          match h2:
    case B.OAbs{x}:
      match h1:

law rif_flat:
  for +c: S.T
  for -p: S.T
  for -q: S.T
  for +d: S.D
  for rc: B.R
  for rp: B.R
  for rq: B.R
  for hc: FlatR(rc, c, d)
  for hp: FlatR(rp, p, d)
  for hq: FlatR(rq, q, d)
  for +ec: {S.loops(c) == 0n : Nat}
  FlatR(B.rif(c, rc, rp, rq), S.If{c, p, q}, d)

def rif_flat(c, p, q, d, rc, rp, rq, hc, hp, hq, ec):
  match rc:
    case B.R{+t0, +m0, +g0, o0}:
      match o0:
        case B.OFlat{s}:
          match rp:
            case B.R{+t1, +m1, +g1, o1}:
              match rq:
                case B.R{+t2, +m2, +g2, o2}:
                  match hc:
                    case Conj{ht0, Conj{hm0, Conj{hg0, hf0}}}:
                      match hp:
                        case Conj{ht1, Conj{+hm1, Conj{hg1, hf1}}}:
                          match hq:
                            case Conj{ht2, Conj{+hm2, Conj{hg2, hf2}}}:
                              Conj{qadd_e(B.Kc{1n}, B.qadd(t0, B.qpick(c, t1, t2)), 1n, Nat.add(S.time(c, d), S.pick(Nat, S.mean(c, d), S.time(p, d), S.time(q, d))), d, {==}, qadd_e(t0, B.qpick(c, t1, t2), S.time(c, d), S.pick(Nat, S.mean(c, d), S.time(p, d), S.time(q, d)), d, ht0, qpick_e(c, t1, t2, S.time(p, d), S.time(q, d), d, ht1, ht2, ec))), Conj{qpick_e(c, m1, m2, S.made(p, d), S.made(q, d), d, hm1, hm2, ec), Conj{qmax_e(B.qsub(B.qadd(m0, g0), B.qpick(c, m1, m2)), B.qpick(c, g1, g2), Nat.sub(Nat.add(S.made(c, d), gap(c, d)), S.pick(Nat, S.mean(c, d), S.made(p, d), S.made(q, d))), S.pick(Nat, S.mean(c, d), gap(p, d), gap(q, d)), d, qsub_e(B.qadd(m0, g0), B.qpick(c, m1, m2), Nat.add(S.made(c, d), gap(c, d)), S.pick(Nat, S.mean(c, d), S.made(p, d), S.made(q, d)), d, qadd_e(m0, g0, S.made(c, d), gap(c, d), d, hm0, hg0), qpick_e(c, m1, m2, S.made(p, d), S.made(q, d), d, hm1, hm2, ec)), qpick_e(c, g1, g2, gap(p, d), gap(q, d), d, hg1, hg2, ec)), oif_flat(s, o1, o2, hf1, hf2)}}}
        case B.OAbs{s}:
          match hc:
            case Conj{ht0, Conj{hm0, Conj{hg0, hf0}}}:
              match hf0:

law flat_out:
  for r: B.R
  for -t: S.T
  for -d: S.D
  for h: FlatR(r, t, d)
  IsEx(B.next(B.ro(r)))

def flat_out(r, t, d, h):
  match r:
    case B.R{tq, mq, gq, o}:
      match o:
        case B.OFlat{s}:
          Unit{}
        case B.OAbs{a}:
          match h:
            case Conj{ht, Conj{hm, Conj{hg, hf}}}:
              match hf:


# Sharing: the Both of B.an that runs a term once for two halves
# ---------------------------------------------------------------

law eqO_ok:
  for a: S.Op
  for b: S.Op
  for e: {B.eqO(a, b) == True{} : Bool}
  {a == b : S.Op}

def eqO_ok(a, b, e):
  match a:
    case S.Add{}:
      match b:
        case S.Add{}:
          {==}
        case S.Sub{}:
          ft({S.Add{} == S.Sub{} : S.Op}, e)
        case S.Mul{}:
          ft({S.Add{} == S.Mul{} : S.Op}, e)
        case S.Div{}:
          ft({S.Add{} == S.Div{} : S.Op}, e)
        case S.Lt{}:
          ft({S.Add{} == S.Lt{} : S.Op}, e)
        case S.Eq{}:
          ft({S.Add{} == S.Eq{} : S.Op}, e)
        case S.Bits{}:
          ft({S.Add{} == S.Bits{} : S.Op}, e)
        case S.Nodes{}:
          ft({S.Add{} == S.Nodes{} : S.Op}, e)
        case S.Cells{}:
          ft({S.Add{} == S.Cells{} : S.Op}, e)
    case S.Sub{}:
      match b:
        case S.Add{}:
          ft({S.Sub{} == S.Add{} : S.Op}, e)
        case S.Sub{}:
          {==}
        case S.Mul{}:
          ft({S.Sub{} == S.Mul{} : S.Op}, e)
        case S.Div{}:
          ft({S.Sub{} == S.Div{} : S.Op}, e)
        case S.Lt{}:
          ft({S.Sub{} == S.Lt{} : S.Op}, e)
        case S.Eq{}:
          ft({S.Sub{} == S.Eq{} : S.Op}, e)
        case S.Bits{}:
          ft({S.Sub{} == S.Bits{} : S.Op}, e)
        case S.Nodes{}:
          ft({S.Sub{} == S.Nodes{} : S.Op}, e)
        case S.Cells{}:
          ft({S.Sub{} == S.Cells{} : S.Op}, e)
    case S.Mul{}:
      match b:
        case S.Add{}:
          ft({S.Mul{} == S.Add{} : S.Op}, e)
        case S.Sub{}:
          ft({S.Mul{} == S.Sub{} : S.Op}, e)
        case S.Mul{}:
          {==}
        case S.Div{}:
          ft({S.Mul{} == S.Div{} : S.Op}, e)
        case S.Lt{}:
          ft({S.Mul{} == S.Lt{} : S.Op}, e)
        case S.Eq{}:
          ft({S.Mul{} == S.Eq{} : S.Op}, e)
        case S.Bits{}:
          ft({S.Mul{} == S.Bits{} : S.Op}, e)
        case S.Nodes{}:
          ft({S.Mul{} == S.Nodes{} : S.Op}, e)
        case S.Cells{}:
          ft({S.Mul{} == S.Cells{} : S.Op}, e)
    case S.Div{}:
      match b:
        case S.Add{}:
          ft({S.Div{} == S.Add{} : S.Op}, e)
        case S.Sub{}:
          ft({S.Div{} == S.Sub{} : S.Op}, e)
        case S.Mul{}:
          ft({S.Div{} == S.Mul{} : S.Op}, e)
        case S.Div{}:
          {==}
        case S.Lt{}:
          ft({S.Div{} == S.Lt{} : S.Op}, e)
        case S.Eq{}:
          ft({S.Div{} == S.Eq{} : S.Op}, e)
        case S.Bits{}:
          ft({S.Div{} == S.Bits{} : S.Op}, e)
        case S.Nodes{}:
          ft({S.Div{} == S.Nodes{} : S.Op}, e)
        case S.Cells{}:
          ft({S.Div{} == S.Cells{} : S.Op}, e)
    case S.Lt{}:
      match b:
        case S.Add{}:
          ft({S.Lt{} == S.Add{} : S.Op}, e)
        case S.Sub{}:
          ft({S.Lt{} == S.Sub{} : S.Op}, e)
        case S.Mul{}:
          ft({S.Lt{} == S.Mul{} : S.Op}, e)
        case S.Div{}:
          ft({S.Lt{} == S.Div{} : S.Op}, e)
        case S.Lt{}:
          {==}
        case S.Eq{}:
          ft({S.Lt{} == S.Eq{} : S.Op}, e)
        case S.Bits{}:
          ft({S.Lt{} == S.Bits{} : S.Op}, e)
        case S.Nodes{}:
          ft({S.Lt{} == S.Nodes{} : S.Op}, e)
        case S.Cells{}:
          ft({S.Lt{} == S.Cells{} : S.Op}, e)
    case S.Eq{}:
      match b:
        case S.Add{}:
          ft({S.Eq{} == S.Add{} : S.Op}, e)
        case S.Sub{}:
          ft({S.Eq{} == S.Sub{} : S.Op}, e)
        case S.Mul{}:
          ft({S.Eq{} == S.Mul{} : S.Op}, e)
        case S.Div{}:
          ft({S.Eq{} == S.Div{} : S.Op}, e)
        case S.Lt{}:
          ft({S.Eq{} == S.Lt{} : S.Op}, e)
        case S.Eq{}:
          {==}
        case S.Bits{}:
          ft({S.Eq{} == S.Bits{} : S.Op}, e)
        case S.Nodes{}:
          ft({S.Eq{} == S.Nodes{} : S.Op}, e)
        case S.Cells{}:
          ft({S.Eq{} == S.Cells{} : S.Op}, e)
    case S.Bits{}:
      match b:
        case S.Add{}:
          ft({S.Bits{} == S.Add{} : S.Op}, e)
        case S.Sub{}:
          ft({S.Bits{} == S.Sub{} : S.Op}, e)
        case S.Mul{}:
          ft({S.Bits{} == S.Mul{} : S.Op}, e)
        case S.Div{}:
          ft({S.Bits{} == S.Div{} : S.Op}, e)
        case S.Lt{}:
          ft({S.Bits{} == S.Lt{} : S.Op}, e)
        case S.Eq{}:
          ft({S.Bits{} == S.Eq{} : S.Op}, e)
        case S.Bits{}:
          {==}
        case S.Nodes{}:
          ft({S.Bits{} == S.Nodes{} : S.Op}, e)
        case S.Cells{}:
          ft({S.Bits{} == S.Cells{} : S.Op}, e)
    case S.Nodes{}:
      match b:
        case S.Add{}:
          ft({S.Nodes{} == S.Add{} : S.Op}, e)
        case S.Sub{}:
          ft({S.Nodes{} == S.Sub{} : S.Op}, e)
        case S.Mul{}:
          ft({S.Nodes{} == S.Mul{} : S.Op}, e)
        case S.Div{}:
          ft({S.Nodes{} == S.Div{} : S.Op}, e)
        case S.Lt{}:
          ft({S.Nodes{} == S.Lt{} : S.Op}, e)
        case S.Eq{}:
          ft({S.Nodes{} == S.Eq{} : S.Op}, e)
        case S.Bits{}:
          ft({S.Nodes{} == S.Bits{} : S.Op}, e)
        case S.Nodes{}:
          {==}
        case S.Cells{}:
          ft({S.Nodes{} == S.Cells{} : S.Op}, e)
    case S.Cells{}:
      match b:
        case S.Add{}:
          ft({S.Cells{} == S.Add{} : S.Op}, e)
        case S.Sub{}:
          ft({S.Cells{} == S.Sub{} : S.Op}, e)
        case S.Mul{}:
          ft({S.Cells{} == S.Mul{} : S.Op}, e)
        case S.Div{}:
          ft({S.Cells{} == S.Div{} : S.Op}, e)
        case S.Lt{}:
          ft({S.Cells{} == S.Lt{} : S.Op}, e)
        case S.Eq{}:
          ft({S.Cells{} == S.Eq{} : S.Op}, e)
        case S.Bits{}:
          ft({S.Cells{} == S.Bits{} : S.Op}, e)
        case S.Nodes{}:
          ft({S.Cells{} == S.Nodes{} : S.Op}, e)
        case S.Cells{}:
          {==}

# Two terms that are the same text are the same.
law eqT_ok:
  for a: S.T
  for b: S.T
  for +e: {B.eqT(a, b) == True{} : Bool}
  {a == b : S.T}

def eqT_ok(a, b, e):
  match a:
    case S.Same{}:
      match b:
        case S.Same{}:
          {==}
        case S.Drop{}:
          ft({S.Same{} == S.Drop{} : S.T}, e)
        case S.Left{}:
          ft({S.Same{} == S.Left{} : S.T}, e)
        case S.Right{}:
          ft({S.Same{} == S.Right{} : S.T}, e)
        case S.Both{+p2, +q2}:
          ft({S.Same{} == S.Both{p2, q2} : S.T}, e)
        case S.Then{+p2, +q2}:
          ft({S.Same{} == S.Then{p2, q2} : S.T}, e)
        case S.If{+c2, +p2, +q2}:
          ft({S.Same{} == S.If{c2, p2, q2} : S.T}, e)
        case S.Iter{+h2}:
          ft({S.Same{} == S.Iter{h2} : S.T}, e)
        case S.Lit{+k2}:
          ft({S.Same{} == S.Lit{k2} : S.T}, e)
        case S.Prim{+o2}:
          ft({S.Same{} == S.Prim{o2} : S.T}, e)
    case S.Drop{}:
      match b:
        case S.Same{}:
          ft({S.Drop{} == S.Same{} : S.T}, e)
        case S.Drop{}:
          {==}
        case S.Left{}:
          ft({S.Drop{} == S.Left{} : S.T}, e)
        case S.Right{}:
          ft({S.Drop{} == S.Right{} : S.T}, e)
        case S.Both{+p2, +q2}:
          ft({S.Drop{} == S.Both{p2, q2} : S.T}, e)
        case S.Then{+p2, +q2}:
          ft({S.Drop{} == S.Then{p2, q2} : S.T}, e)
        case S.If{+c2, +p2, +q2}:
          ft({S.Drop{} == S.If{c2, p2, q2} : S.T}, e)
        case S.Iter{+h2}:
          ft({S.Drop{} == S.Iter{h2} : S.T}, e)
        case S.Lit{+k2}:
          ft({S.Drop{} == S.Lit{k2} : S.T}, e)
        case S.Prim{+o2}:
          ft({S.Drop{} == S.Prim{o2} : S.T}, e)
    case S.Left{}:
      match b:
        case S.Same{}:
          ft({S.Left{} == S.Same{} : S.T}, e)
        case S.Drop{}:
          ft({S.Left{} == S.Drop{} : S.T}, e)
        case S.Left{}:
          {==}
        case S.Right{}:
          ft({S.Left{} == S.Right{} : S.T}, e)
        case S.Both{+p2, +q2}:
          ft({S.Left{} == S.Both{p2, q2} : S.T}, e)
        case S.Then{+p2, +q2}:
          ft({S.Left{} == S.Then{p2, q2} : S.T}, e)
        case S.If{+c2, +p2, +q2}:
          ft({S.Left{} == S.If{c2, p2, q2} : S.T}, e)
        case S.Iter{+h2}:
          ft({S.Left{} == S.Iter{h2} : S.T}, e)
        case S.Lit{+k2}:
          ft({S.Left{} == S.Lit{k2} : S.T}, e)
        case S.Prim{+o2}:
          ft({S.Left{} == S.Prim{o2} : S.T}, e)
    case S.Right{}:
      match b:
        case S.Same{}:
          ft({S.Right{} == S.Same{} : S.T}, e)
        case S.Drop{}:
          ft({S.Right{} == S.Drop{} : S.T}, e)
        case S.Left{}:
          ft({S.Right{} == S.Left{} : S.T}, e)
        case S.Right{}:
          {==}
        case S.Both{+p2, +q2}:
          ft({S.Right{} == S.Both{p2, q2} : S.T}, e)
        case S.Then{+p2, +q2}:
          ft({S.Right{} == S.Then{p2, q2} : S.T}, e)
        case S.If{+c2, +p2, +q2}:
          ft({S.Right{} == S.If{c2, p2, q2} : S.T}, e)
        case S.Iter{+h2}:
          ft({S.Right{} == S.Iter{h2} : S.T}, e)
        case S.Lit{+k2}:
          ft({S.Right{} == S.Lit{k2} : S.T}, e)
        case S.Prim{+o2}:
          ft({S.Right{} == S.Prim{o2} : S.T}, e)
    case S.Both{+p1, +q1}:
      match b:
        case S.Same{}:
          ft({S.Both{p1, q1} == S.Same{} : S.T}, e)
        case S.Drop{}:
          ft({S.Both{p1, q1} == S.Drop{} : S.T}, e)
        case S.Left{}:
          ft({S.Both{p1, q1} == S.Left{} : S.T}, e)
        case S.Right{}:
          ft({S.Both{p1, q1} == S.Right{} : S.T}, e)
        case S.Both{+p2, +q2}:
          %eqT_ok(p1, p2, and_l(B.eqT(p1, p2), B.eqT(q1, q2), e)) : {S.Both{p1, q1} == S.Both{_, q2} : S.T}
          %eqT_ok(q1, q2, and_r(B.eqT(p1, p2), B.eqT(q1, q2), e)) : {S.Both{p1, q1} == S.Both{p1, _} : S.T}
          {==}
        case S.Then{+p2, +q2}:
          ft({S.Both{p1, q1} == S.Then{p2, q2} : S.T}, e)
        case S.If{+c2, +p2, +q2}:
          ft({S.Both{p1, q1} == S.If{c2, p2, q2} : S.T}, e)
        case S.Iter{+h2}:
          ft({S.Both{p1, q1} == S.Iter{h2} : S.T}, e)
        case S.Lit{+k2}:
          ft({S.Both{p1, q1} == S.Lit{k2} : S.T}, e)
        case S.Prim{+o2}:
          ft({S.Both{p1, q1} == S.Prim{o2} : S.T}, e)
    case S.Then{+p1, +q1}:
      match b:
        case S.Same{}:
          ft({S.Then{p1, q1} == S.Same{} : S.T}, e)
        case S.Drop{}:
          ft({S.Then{p1, q1} == S.Drop{} : S.T}, e)
        case S.Left{}:
          ft({S.Then{p1, q1} == S.Left{} : S.T}, e)
        case S.Right{}:
          ft({S.Then{p1, q1} == S.Right{} : S.T}, e)
        case S.Both{+p2, +q2}:
          ft({S.Then{p1, q1} == S.Both{p2, q2} : S.T}, e)
        case S.Then{+p2, +q2}:
          %eqT_ok(p1, p2, and_l(B.eqT(p1, p2), B.eqT(q1, q2), e)) : {S.Then{p1, q1} == S.Then{_, q2} : S.T}
          %eqT_ok(q1, q2, and_r(B.eqT(p1, p2), B.eqT(q1, q2), e)) : {S.Then{p1, q1} == S.Then{p1, _} : S.T}
          {==}
        case S.If{+c2, +p2, +q2}:
          ft({S.Then{p1, q1} == S.If{c2, p2, q2} : S.T}, e)
        case S.Iter{+h2}:
          ft({S.Then{p1, q1} == S.Iter{h2} : S.T}, e)
        case S.Lit{+k2}:
          ft({S.Then{p1, q1} == S.Lit{k2} : S.T}, e)
        case S.Prim{+o2}:
          ft({S.Then{p1, q1} == S.Prim{o2} : S.T}, e)
    case S.If{+c1, +p1, +q1}:
      match b:
        case S.Same{}:
          ft({S.If{c1, p1, q1} == S.Same{} : S.T}, e)
        case S.Drop{}:
          ft({S.If{c1, p1, q1} == S.Drop{} : S.T}, e)
        case S.Left{}:
          ft({S.If{c1, p1, q1} == S.Left{} : S.T}, e)
        case S.Right{}:
          ft({S.If{c1, p1, q1} == S.Right{} : S.T}, e)
        case S.Both{+p2, +q2}:
          ft({S.If{c1, p1, q1} == S.Both{p2, q2} : S.T}, e)
        case S.Then{+p2, +q2}:
          ft({S.If{c1, p1, q1} == S.Then{p2, q2} : S.T}, e)
        case S.If{+c2, +p2, +q2}:
          %eqT_ok(c1, c2, and_l(B.eqT(c1, c2), Bool.and(B.eqT(p1, p2), B.eqT(q1, q2)), e)) : {S.If{c1, p1, q1} == S.If{_, p2, q2} : S.T}
          %eqT_ok(p1, p2, and_l(B.eqT(p1, p2), B.eqT(q1, q2), and_r(B.eqT(c1, c2), Bool.and(B.eqT(p1, p2), B.eqT(q1, q2)), e))) : {S.If{c1, p1, q1} == S.If{c1, _, q2} : S.T}
          %eqT_ok(q1, q2, and_r(B.eqT(p1, p2), B.eqT(q1, q2), and_r(B.eqT(c1, c2), Bool.and(B.eqT(p1, p2), B.eqT(q1, q2)), e))) : {S.If{c1, p1, q1} == S.If{c1, p1, _} : S.T}
          {==}
        case S.Iter{+h2}:
          ft({S.If{c1, p1, q1} == S.Iter{h2} : S.T}, e)
        case S.Lit{+k2}:
          ft({S.If{c1, p1, q1} == S.Lit{k2} : S.T}, e)
        case S.Prim{+o2}:
          ft({S.If{c1, p1, q1} == S.Prim{o2} : S.T}, e)
    case S.Iter{+h1}:
      match b:
        case S.Same{}:
          ft({S.Iter{h1} == S.Same{} : S.T}, e)
        case S.Drop{}:
          ft({S.Iter{h1} == S.Drop{} : S.T}, e)
        case S.Left{}:
          ft({S.Iter{h1} == S.Left{} : S.T}, e)
        case S.Right{}:
          ft({S.Iter{h1} == S.Right{} : S.T}, e)
        case S.Both{+p2, +q2}:
          ft({S.Iter{h1} == S.Both{p2, q2} : S.T}, e)
        case S.Then{+p2, +q2}:
          ft({S.Iter{h1} == S.Then{p2, q2} : S.T}, e)
        case S.If{+c2, +p2, +q2}:
          ft({S.Iter{h1} == S.If{c2, p2, q2} : S.T}, e)
        case S.Iter{+h2}:
          %eqT_ok(h1, h2, e) : {S.Iter{h1} == S.Iter{_} : S.T}
          {==}
        case S.Lit{+k2}:
          ft({S.Iter{h1} == S.Lit{k2} : S.T}, e)
        case S.Prim{+o2}:
          ft({S.Iter{h1} == S.Prim{o2} : S.T}, e)
    case S.Lit{+k1}:
      match b:
        case S.Same{}:
          ft({S.Lit{k1} == S.Same{} : S.T}, e)
        case S.Drop{}:
          ft({S.Lit{k1} == S.Drop{} : S.T}, e)
        case S.Left{}:
          ft({S.Lit{k1} == S.Left{} : S.T}, e)
        case S.Right{}:
          ft({S.Lit{k1} == S.Right{} : S.T}, e)
        case S.Both{+p2, +q2}:
          ft({S.Lit{k1} == S.Both{p2, q2} : S.T}, e)
        case S.Then{+p2, +q2}:
          ft({S.Lit{k1} == S.Then{p2, q2} : S.T}, e)
        case S.If{+c2, +p2, +q2}:
          ft({S.Lit{k1} == S.If{c2, p2, q2} : S.T}, e)
        case S.Iter{+h2}:
          ft({S.Lit{k1} == S.Iter{h2} : S.T}, e)
        case S.Lit{+k2}:
          %eq_ok(k1, k2, e) : {S.Lit{k1} == S.Lit{_} : S.T}
          {==}
        case S.Prim{+o2}:
          ft({S.Lit{k1} == S.Prim{o2} : S.T}, e)
    case S.Prim{+o1}:
      match b:
        case S.Same{}:
          ft({S.Prim{o1} == S.Same{} : S.T}, e)
        case S.Drop{}:
          ft({S.Prim{o1} == S.Drop{} : S.T}, e)
        case S.Left{}:
          ft({S.Prim{o1} == S.Left{} : S.T}, e)
        case S.Right{}:
          ft({S.Prim{o1} == S.Right{} : S.T}, e)
        case S.Both{+p2, +q2}:
          ft({S.Prim{o1} == S.Both{p2, q2} : S.T}, e)
        case S.Then{+p2, +q2}:
          ft({S.Prim{o1} == S.Then{p2, q2} : S.T}, e)
        case S.If{+c2, +p2, +q2}:
          ft({S.Prim{o1} == S.If{c2, p2, q2} : S.T}, e)
        case S.Iter{+h2}:
          ft({S.Prim{o1} == S.Iter{h2} : S.T}, e)
        case S.Lit{+k2}:
          ft({S.Prim{o1} == S.Lit{k2} : S.T}, e)
        case S.Prim{+o2}:
          %eqO_ok(o1, o2, e) : {S.Prim{o1} == S.Prim{_} : S.T}
          {==}

law nos:
  for -A: Type
  for -j: B.St
  for e: {None{} == Some{j} : Maybe<&2, B.St>}
  A

def IsNoneSt(m: Maybe<&2, B.St>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{x}:
      Empty

def nos(A, j, e):
  Empty.absurd(A, (%e : IsNoneSt(_); Unit{}))

def IsExM(m: Maybe<&2, B.St>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{s}:
      IsEx(s)

# What two states are joined into is the datum the costs are asked of.
law jn_ex:
  for a: B.St
  for b: B.St
  for -j: B.St
  for e: {B.jn(a, b) == Some{j} : Maybe<&2, B.St>}
  IsEx(j)

def jn_ex(a, b, j, e):
  match a:
    case B.Ex{x}:
      match b:
        case B.Ex{y}:
          (%e : IsExM(_); Unit{})
        case B.Ab{y}:
          nos(IsEx(j), j, e)
    case B.Ab{x}:
      nos(IsEx(j), j, e)

law path_flat:
  for +x: S.T
  for st: B.St
  for -d: S.D
  for hs: IsEx(st)
  for e: {B.ispath(x) == True{} : Bool}
  FlatR(B.apath(x, st), x, d)

def path_flat(x, st, d, hs, e):
  match x:
    case S.Same{}:
      match st:
        case B.Ex{s}:
          Conj{{==}, Conj{{==}, Conj{{==}, Unit{}}}}
        case B.Ab{a}:
          match hs:
    case S.Drop{}:
      ft(FlatR(B.apath(S.Drop{}, st), S.Drop{}, d), e)
    case S.Left{}:
      match st:
        case B.Ex{s}:
          Conj{{==}, Conj{{==}, Conj{{==}, Unit{}}}}
        case B.Ab{a}:
          match hs:
    case S.Right{}:
      match st:
        case B.Ex{s}:
          Conj{{==}, Conj{{==}, Conj{{==}, Unit{}}}}
        case B.Ab{a}:
          match hs:
    case S.Both{+p1, +q1}:
      ft(FlatR(B.apath(S.Both{p1, q1}, st), S.Both{p1, q1}, d), e)
    case S.Then{+p1, +q1}:
      ft(FlatR(B.apath(S.Then{p1, q1}, st), S.Then{p1, q1}, d), e)
    case S.If{+c1, +p1, +q1}:
      ft(FlatR(B.apath(S.If{c1, p1, q1}, st), S.If{c1, p1, q1}, d), e)
    case S.Iter{+h1}:
      ft(FlatR(B.apath(S.Iter{h1}, st), S.Iter{h1}, d), e)
    case S.Lit{+k1}:
      ft(FlatR(B.apath(S.Lit{k1}, st), S.Lit{k1}, d), e)
    case S.Prim{+o1}:
      ft(FlatR(B.apath(S.Prim{o1}, st), S.Prim{o1}, d), e)

# What flat_ok says of a term, as a function.
def IHF(+t: S.T) -> Type:
  @+st: B.St -> @+d: S.D -> @+hs: IsEx(st) -> @+e: {S.loops(t) == 0n : Nat} -> FlatR(B.an(t, st), t, d)

law fno:
  for +p: S.T
  for +y: S.T
  for +b: S.T
  for +st: B.St
  for +d: S.D
  for +hs: IsEx(st)
  for +ep: {S.loops(p) == 0n : Nat}
  for +ey: {S.loops(y) == 0n : Nat}
  for +eb: {S.loops(b) == 0n : Nat}
  for ihp: IHF(p)
  for ihy: IHF(y)
  for ihb: IHF(b)
  FlatR(B.rboth(B.an(p, st), B.rthen(y, B.an(y, st), B.an(b, B.next(B.ro(B.an(y, st)))))), S.Both{p, S.Then{y, b}}, d)

def fno(p, y, b, st, d, hs, ep, ey, eb, ihp, ihy, ihb):
  +hy = ihy(st, d, hs, ey)
  rboth_flat(B.an(p, st), B.rthen(y, B.an(y, st), B.an(b, B.next(B.ro(B.an(y, st))))), p, S.Then{y, b}, d, ihp(st, d, hs, ep), rthen_flat(y, b, d, B.an(y, st), B.an(b, B.next(B.ro(B.an(y, st)))), hy, ihb(B.next(B.ro(B.an(y, st))), S.mean(y, d), flat_out(B.an(y, st), y, d, hy), eb), ey))

law fwhole:
  for +p: S.T
  for +y: S.T
  for +b: S.T
  for +st: B.St
  for +j: B.St
  for +d: S.D
  for +eqpb: {p == b : S.T}
  for +em: {B.jn(st, B.next(B.ro(B.an(y, st)))) == Some{j} : Maybe<&2, B.St>}
  for +hs: IsEx(st)
  for +ep: {S.loops(p) == 0n : Nat}
  for +ey: {S.loops(y) == 0n : Nat}
  for +eb: {S.loops(b) == 0n : Nat}
  for ihp: IHF(p)
  for ihy: IHF(y)
  for ihb: IHF(b)
  FlatR(B.rboth(B.an(p, j), B.rthen(y, B.an(y, st), B.an(p, j))), S.Both{p, S.Then{y, b}}, d)

def fwhole(p, y, b, st, j, d, eqpb, em, hs, ep, ey, eb, ihp, ihy, ihb):
  +jx = jn_ex(st, B.next(B.ro(B.an(y, st))), j, em)
  +hy = ihy(st, d, hs, ey)
  rboth_flat(B.an(p, j), B.rthen(y, B.an(y, st), B.an(p, j)), p, S.Then{y, b}, d, ihp(j, d, jx, ep), rthen_flat(y, b, d, B.an(y, st), B.an(p, j), hy, (%Equal.sym(S.T, p, b, eqpb) : FlatR(B.an(_, j), b, S.mean(y, d)); ihb(j, S.mean(y, d), jx, eb)), ey))

law ftails:
  for +x: S.T
  for +a: S.T
  for +y: S.T
  for +b: S.T
  for +st: B.St
  for +j: B.St
  for +d: S.D
  for +e1: {Bool.and(B.ispath(x), B.eqT(a, b)) == True{} : Bool}
  for +em: {B.jn(B.next(B.ro(B.apath(x, st))), B.next(B.ro(B.an(y, st)))) == Some{j} : Maybe<&2, B.St>}
  for +hs: IsEx(st)
  for +ep: {S.loops(S.Then{x, a}) == 0n : Nat}
  for +ey: {S.loops(y) == 0n : Nat}
  for +eb: {S.loops(b) == 0n : Nat}
  for ihy: IHF(y)
  for ihb1: IHF(b)
  for ihb2: IHF(b)
  FlatR(B.rboth(B.rthen(x, B.apath(x, st), B.an(b, j)), B.rthen(y, B.an(y, st), B.an(b, j))), S.Both{S.Then{x, a}, S.Then{y, b}}, d)

def ftails(x, a, y, b, st, j, d, e1, em, hs, ep, ey, eb, ihy, ihb1, ihb2):
  +jx = jn_ex(B.next(B.ro(B.apath(x, st))), B.next(B.ro(B.an(y, st))), j, em)
  +hy = ihy(st, d, hs, ey)
  rboth_flat(B.rthen(x, B.apath(x, st), B.an(b, j)), B.rthen(y, B.an(y, st), B.an(b, j)), S.Then{x, a}, S.Then{y, b}, d, rthen_flat(x, a, d, B.apath(x, st), B.an(b, j), path_flat(x, st, d, hs, and_l(B.ispath(x), B.eqT(a, b), e1)), (%Equal.sym(S.T, a, b, eqT_ok(a, b, and_r(B.ispath(x), B.eqT(a, b), e1))) : FlatR(B.an(b, j), _, S.mean(x, d)); ihb2(j, S.mean(x, d), jx, eb)), add_eq0_l(S.loops(x), S.loops(a), ep)), rthen_flat(y, b, d, B.an(y, st), B.an(b, j), hy, ihb1(j, S.mean(y, d), jx, eb), ey))

law fwk:
  for +p: S.T
  for +y: S.T
  for +b: S.T
  for +st: B.St
  for +d: S.D
  for c2: Bool
  for m2: Maybe<&2, B.St>
  for +e2: {B.eqT(p, b) == c2 : Bool}
  for +em2: {B.jn(st, B.next(B.ro(B.an(y, st)))) == m2 : Maybe<&2, B.St>}
  for +hs: IsEx(st)
  for +ep: {S.loops(p) == 0n : Nat}
  for +ey: {S.loops(y) == 0n : Nat}
  for +eb: {S.loops(b) == 0n : Nat}
  for ihp: IHF(p)
  for ihy: IHF(y)
  for ihb: IHF(b)
  FlatR(B.bq(B.pwk(c2, m2), y, B.an(y, st), st, s => B.an(p, s), s => B.an(b, s)), S.Both{p, S.Then{y, b}}, d)

def fwk(p, y, b, st, d, c2, m2, e2, em2, hs, ep, ey, eb, ihp, ihy, ihb):
  match c2:
    case True{}:
      match m2:
        case Some{+j}:
          fwhole(p, y, b, st, j, d, eqT_ok(p, b, e2), em2, hs, ep, ey, eb, ihp, ihy, ihb)
        case None{}:
          fno(p, y, b, st, d, hs, ep, ey, eb, ihp, ihy, ihb)
    case False{}:
      fno(p, y, b, st, d, hs, ep, ey, eb, ihp, ihy, ihb)

law ftt:
  for +x: S.T
  for +a: S.T
  for +y: S.T
  for +b: S.T
  for +st: B.St
  for +d: S.D
  for c1: Bool
  for m1: Maybe<&2, B.St>
  for c2: Bool
  for m2: Maybe<&2, B.St>
  for +e1: {Bool.and(B.ispath(x), B.eqT(a, b)) == c1 : Bool}
  for +em1: {B.jn(B.next(B.ro(B.apath(x, st))), B.next(B.ro(B.an(y, st)))) == m1 : Maybe<&2, B.St>}
  for +e2: {B.eqT(S.Then{x, a}, b) == c2 : Bool}
  for +em2: {B.jn(st, B.next(B.ro(B.an(y, st)))) == m2 : Maybe<&2, B.St>}
  for +hs: IsEx(st)
  for +ep: {S.loops(S.Then{x, a}) == 0n : Nat}
  for +ey: {S.loops(y) == 0n : Nat}
  for +eb: {S.loops(b) == 0n : Nat}
  for ihp: IHF(S.Then{x, a})
  for ihy: IHF(y)
  for ihb1: IHF(b)
  for ihb2: IHF(b)
  FlatR(B.bq(B.por(B.ptk(c1, x, m1), B.pwk(c2, m2)), y, B.an(y, st), st, s => B.an(S.Then{x, a}, s), s => B.an(b, s)), S.Both{S.Then{x, a}, S.Then{y, b}}, d)

def ftt(x, a, y, b, st, d, c1, m1, c2, m2, e1, em1, e2, em2, hs, ep, ey, eb, ihp, ihy, ihb1, ihb2):
  match c1:
    case True{}:
      match m1:
        case Some{+j}:
          ftails(x, a, y, b, st, j, d, e1, em1, hs, ep, ey, eb, ihy, ihb1, ihb2)
        case None{}:
          fwk(S.Then{x, a}, y, b, st, d, c2, m2, e2, em2, hs, ep, ey, eb, ihp, ihy, ihb1)
    case False{}:
      fwk(S.Then{x, a}, y, b, st, d, c2, m2, e2, em2, hs, ep, ey, eb, ihp, ihy, ihb1)

law flat_bq:
  for +p: S.T
  for +y: S.T
  for +b: S.T
  for +st: B.St
  for +d: S.D
  for +hs: IsEx(st)
  for +e: {S.loops(S.Both{p, S.Then{y, b}}) == 0n : Nat}
  for ihp: IHF(p)
  for ihy: IHF(y)
  for ihb1: IHF(b)
  for ihb2: IHF(b)
  FlatR(B.an(S.Both{p, S.Then{y, b}}, st), S.Both{p, S.Then{y, b}}, d)

def flat_bq(p, y, b, st, d, hs, e, ihp, ihy, ihb1, ihb2):
  match p:
    case S.Same{}:
      fwk(p, y, b, st, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, hs, add_eq0_l(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e), add_eq0_l(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), add_eq0_r(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), ihp, ihy, ihb1)
    case S.Drop{}:
      fwk(p, y, b, st, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, hs, add_eq0_l(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e), add_eq0_l(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), add_eq0_r(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), ihp, ihy, ihb1)
    case S.Left{}:
      fwk(p, y, b, st, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, hs, add_eq0_l(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e), add_eq0_l(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), add_eq0_r(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), ihp, ihy, ihb1)
    case S.Right{}:
      fwk(p, y, b, st, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, hs, add_eq0_l(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e), add_eq0_l(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), add_eq0_r(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), ihp, ihy, ihb1)
    case S.Both{+p1, +q1}:
      fwk(p, y, b, st, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, hs, add_eq0_l(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e), add_eq0_l(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), add_eq0_r(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), ihp, ihy, ihb1)
    case S.Then{+p1, +q1}:
      ftt(p1, q1, y, b, st, d, Bool.and(B.ispath(p1), B.eqT(q1, b)), B.jn(B.next(B.ro(B.apath(p1, st))), B.next(B.ro(B.an(y, st)))), B.eqT(S.Then{p1, q1}, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, {==}, {==}, hs, add_eq0_l(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e), add_eq0_l(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), add_eq0_r(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), ihp, ihy, ihb1, ihb2)
    case S.If{+c1, +p1, +q1}:
      fwk(p, y, b, st, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, hs, add_eq0_l(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e), add_eq0_l(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), add_eq0_r(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), ihp, ihy, ihb1)
    case S.Iter{+h1}:
      fwk(p, y, b, st, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, hs, add_eq0_l(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e), add_eq0_l(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), add_eq0_r(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), ihp, ihy, ihb1)
    case S.Lit{+k1}:
      fwk(p, y, b, st, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, hs, add_eq0_l(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e), add_eq0_l(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), add_eq0_r(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), ihp, ihy, ihb1)
    case S.Prim{+o1}:
      fwk(p, y, b, st, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, hs, add_eq0_l(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e), add_eq0_l(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), add_eq0_r(S.loops(y), S.loops(b), add_eq0_r(S.loops(p), Nat.add(S.loops(y), S.loops(b)), e)), ihp, ihy, ihb1)

law flat_ok:
  for +t: S.T
  for +st: B.St
  for +d: S.D
  for +hs: IsEx(st)
  for +e: {S.loops(t) == 0n : Nat}
  FlatR(B.an(t, st), t, d)

def flat_ok(t, st, d, hs, e):
  match t:
    case S.Same{}:
      match st:
        case B.Ex{s}:
          Conj{{==}, Conj{{==}, Conj{{==}, Unit{}}}}
        case B.Ab{a}:
          match hs:
    case S.Drop{}:
      match st:
        case B.Ex{s}:
          Conj{{==}, Conj{{==}, Conj{{==}, Unit{}}}}
        case B.Ab{a}:
          match hs:
    case S.Left{}:
      match st:
        case B.Ex{s}:
          Conj{{==}, Conj{{==}, Conj{{==}, Unit{}}}}
        case B.Ab{a}:
          match hs:
    case S.Right{}:
      match st:
        case B.Ex{s}:
          Conj{{==}, Conj{{==}, Conj{{==}, Unit{}}}}
        case B.Ab{a}:
          match hs:
    case S.Both{+p, +q}:
      match q:
        case S.Same{}:
          rboth_flat(B.an(p, st), B.an(q, st), p, q, d, flat_ok(p, st, d, hs, add_eq0_l(S.loops(p), S.loops(q), e)), flat_ok(q, st, d, hs, add_eq0_r(S.loops(p), S.loops(q), e)))
        case S.Drop{}:
          rboth_flat(B.an(p, st), B.an(q, st), p, q, d, flat_ok(p, st, d, hs, add_eq0_l(S.loops(p), S.loops(q), e)), flat_ok(q, st, d, hs, add_eq0_r(S.loops(p), S.loops(q), e)))
        case S.Left{}:
          rboth_flat(B.an(p, st), B.an(q, st), p, q, d, flat_ok(p, st, d, hs, add_eq0_l(S.loops(p), S.loops(q), e)), flat_ok(q, st, d, hs, add_eq0_r(S.loops(p), S.loops(q), e)))
        case S.Right{}:
          rboth_flat(B.an(p, st), B.an(q, st), p, q, d, flat_ok(p, st, d, hs, add_eq0_l(S.loops(p), S.loops(q), e)), flat_ok(q, st, d, hs, add_eq0_r(S.loops(p), S.loops(q), e)))
        case S.Both{+p2, +q2}:
          rboth_flat(B.an(p, st), B.an(q, st), p, q, d, flat_ok(p, st, d, hs, add_eq0_l(S.loops(p), S.loops(q), e)), flat_ok(q, st, d, hs, add_eq0_r(S.loops(p), S.loops(q), e)))
        case S.Then{+p2, +q2}:
          flat_bq(p, p2, q2, st, d, hs, e, (+s2 => +d2 => +h2 => +e2 => flat_ok(p, s2, d2, h2, e2)), (+s2 => +d2 => +h2 => +e2 => flat_ok(p2, s2, d2, h2, e2)), (+s2 => +d2 => +h2 => +e2 => flat_ok(q2, s2, d2, h2, e2)), (+s2 => +d2 => +h2 => +e2 => flat_ok(q2, s2, d2, h2, e2)))
        case S.If{+c2, +p2, +q2}:
          rboth_flat(B.an(p, st), B.an(q, st), p, q, d, flat_ok(p, st, d, hs, add_eq0_l(S.loops(p), S.loops(q), e)), flat_ok(q, st, d, hs, add_eq0_r(S.loops(p), S.loops(q), e)))
        case S.Iter{+h2}:
          rboth_flat(B.an(p, st), B.an(q, st), p, q, d, flat_ok(p, st, d, hs, add_eq0_l(S.loops(p), S.loops(q), e)), flat_ok(q, st, d, hs, add_eq0_r(S.loops(p), S.loops(q), e)))
        case S.Lit{+k2}:
          rboth_flat(B.an(p, st), B.an(q, st), p, q, d, flat_ok(p, st, d, hs, add_eq0_l(S.loops(p), S.loops(q), e)), flat_ok(q, st, d, hs, add_eq0_r(S.loops(p), S.loops(q), e)))
        case S.Prim{+o2}:
          rboth_flat(B.an(p, st), B.an(q, st), p, q, d, flat_ok(p, st, d, hs, add_eq0_l(S.loops(p), S.loops(q), e)), flat_ok(q, st, d, hs, add_eq0_r(S.loops(p), S.loops(q), e)))
    case S.Then{+p, +q}:
      rthen_flat(p, q, d, B.an(p, st), B.an(q, B.next(B.ro(B.an(p, st)))), flat_ok(p, st, d, hs, add_eq0_l(S.loops(p), S.loops(q), e)), flat_ok(q, B.next(B.ro(B.an(p, st))), S.mean(p, d), flat_out(B.an(p, st), p, d, flat_ok(p, st, d, hs, add_eq0_l(S.loops(p), S.loops(q), e))), add_eq0_r(S.loops(p), S.loops(q), e)), add_eq0_l(S.loops(p), S.loops(q), e))
    case S.If{+c, +p, +q}:
      rif_flat(c, p, q, d, B.an(c, st), B.an(p, st), B.an(q, st), flat_ok(c, st, d, hs, add_eq0_l(S.loops(c), Nat.add(S.loops(p), S.loops(q)), e)), flat_ok(p, st, d, hs, add_eq0_l(S.loops(p), S.loops(q), add_eq0_r(S.loops(c), Nat.add(S.loops(p), S.loops(q)), e))), flat_ok(q, st, d, hs, add_eq0_r(S.loops(p), S.loops(q), add_eq0_r(S.loops(c), Nat.add(S.loops(p), S.loops(q)), e))), add_eq0_l(S.loops(c), Nat.add(S.loops(p), S.loops(q)), e))
    case S.Iter{h}:
      sz(FlatR(B.an(S.Iter{h}, st), S.Iter{h}, d), S.loops(h), e)
    case S.Lit{k}:
      match st:
        case B.Ex{s}:
          Conj{{==}, Conj{{==}, Conj{{==}, Unit{}}}}
        case B.Ab{a}:
          match hs:
    case S.Prim{o}:
      match st:
        case B.Ex{s}:
          Conj{{==}, Conj{{==}, Conj{{==}, Unit{}}}}
        case B.Ab{a}:
          match hs:

# The bound of a term with no loop.
def bterm(r: B.R) -> S.T:
  match r:
    case B.R{t, m, g, o}:
      B.term(t, B.qadd(m, g))

law check_ok:
  for -b: S.T
  for e: {S.loops(b) == 0n : Nat}
  {B.check(b) == Some{b} : Maybe<&2, S.T>}

def check_ok(b, e):
  %Equal.sym(Nat, S.loops(b), 0n, e) : {B.closed(B.isz(_), b) == Some{b} : Maybe<&2, S.T>}
  {==}

law term_c:
  for tq: B.Q
  for pq: B.Q
  for -x: Nat
  for -y: Nat
  for -d: S.D
  for ht: QE(tq, x, d)
  for hp: QE(pq, y, d)
  {S.loops(B.term(tq, pq)) == 0n : Nat}

def term_c(tq, pq, x, y, d, ht, hp):
  %Equal.sym(Nat, S.loops(B.tm(tq)), 0n, tm_c(tq, x, d, ht)) : {Nat.add(_, Nat.add(S.loops(B.tm(pq)), 0n)) == 0n : Nat}
  %Equal.sym(Nat, S.loops(B.tm(pq)), 0n, tm_c(pq, y, d, hp)) : {Nat.add(_, 0n) == 0n : Nat}
  {==}

law fin_ok:
  for tq: B.Q
  for pq: B.Q
  for -x: Nat
  for -y: Nat
  for -d: S.D
  for ht: QE(tq, x, d)
  for hp: QE(pq, y, d)
  {B.fin(tq, pq) == Some{B.term(tq, pq)} : Maybe<&2, S.T>}

def fin_ok(tq, pq, x, y, d, ht, hp):
  match tq:
    case B.Inf{}:
      match ht:
    case B.Kc{+k}:
      match pq:
        case B.Inf{}:
          match hp:
        case B.Kc{+j}:
          check_ok(B.term(B.Kc{k}, B.Kc{j}), term_c(B.Kc{k}, B.Kc{j}, x, y, d, ht, hp))
        case B.Tm{+j, +f}:
          check_ok(B.term(B.Kc{k}, B.Tm{j, f}), term_c(B.Kc{k}, B.Tm{j, f}, x, y, d, ht, hp))
    case B.Tm{+k, +e}:
      match pq:
        case B.Inf{}:
          match hp:
        case B.Kc{+j}:
          check_ok(B.term(B.Tm{k, e}, B.Kc{j}), term_c(B.Tm{k, e}, B.Kc{j}, x, y, d, ht, hp))
        case B.Tm{+j, +f}:
          check_ok(B.term(B.Tm{k, e}, B.Tm{j, f}), term_c(B.Tm{k, e}, B.Tm{j, f}, x, y, d, ht, hp))

law res_flat:
  for r: B.R
  for -t: S.T
  for +d: S.D
  for h: FlatR(r, t, d)
  {B.result(r) == Some{bterm(r)} : Maybe<&2, S.T>}

def res_flat(r, t, d, h):
  match r:
    case B.R{+tq, +mq, +gq, o}:
      match h:
        case Conj{ht, Conj{hm, Conj{hg, hf}}}:
          fin_ok(tq, B.qadd(mq, gq), S.time(t, d), Nat.add(S.made(t, d), gap(t, d)), d, ht, qadd_e(mq, gq, S.made(t, d), gap(t, d), d, hm, hg))

def L.flat(t, e):
  +t1 = t
  +e1 = e
  (bterm(B.an(t1, B.Ex{B.any()})), res_flat(B.an(t1, B.Ex{B.any()}), t1, S.Atom{}, flat_ok(t1, B.Ex{B.any()}, S.Atom{}, Unit{}, e1)))

law said_time_ok:
  for r: B.R
  for -t: S.T
  for +d: S.D
  for h: FlatR(r, t, d)
  {S.said_time(bterm(r), d) == S.time(t, d) : Nat}

def said_time_ok(r, t, d, h):
  match r:
    case B.R{+tq, mq, gq, o}:
      match h:
        case Conj{ht, rest}:
          tm_v(tq, S.time(t, d), d, ht)

law said_space_ok:
  for r: B.R
  for +t: S.T
  for +d: S.D
  for h: FlatR(r, t, d)
  for +e: {S.loops(t) == 0n : Nat}
  {S.said_space(bterm(r), d) == S.space(t, d) : Nat}

def said_space_ok(r, t, d, h, e):
  match r:
    case B.R{tq, +mq, +gq, o}:
      match h:
        case Conj{ht, Conj{hm, Conj{hg, hf}}}:
          %nat_num(Nat.add(S.num(S.nat(S.cells(d))), S.num(S.mean(B.tm(B.qadd(mq, gq)), d)))) : {_ == Nat.add(S.cells(d), S.peak(t, d)) : Nat}
          %nat_num(S.cells(d)) : {Nat.add(_, S.num(S.mean(B.tm(B.qadd(mq, gq)), d))) == Nat.add(S.cells(d), S.peak(t, d)) : Nat}
          %made_gap(t, d, e) : {Nat.add(S.cells(d), S.num(S.mean(B.tm(B.qadd(mq, gq)), d))) == Nat.add(S.cells(d), _) : Nat}
          %tm_v(B.qadd(mq, gq), Nat.add(S.made(t, d), gap(t, d)), d, qadd_e(mq, gq, S.made(t, d), gap(t, d), d, hm, hg)) : {Nat.add(S.cells(d), S.num(S.mean(B.tm(B.qadd(mq, gq)), d))) == Nat.add(S.cells(d), _) : Nat}
          {==}

# The bound a flat term has is the one above.
law same_bound:
  for +r: B.R
  for -t: S.T
  for +d: S.D
  for -b: S.T
  for h: FlatR(r, t, d)
  for f: {B.result(r) == Some{b} : Maybe<&2, S.T>}
  {Some{bterm(r)} == Some{b} : Maybe<&2, S.T>}

def same_bound(r, t, d, b, h, f):
  Equal.trans(Maybe<&2, S.T>, Some{bterm(r)}, B.result(r), Some{b}, Equal.sym(Maybe<&2, S.T>, B.result(r), Some{bterm(r)}, res_flat(r, t, d, h)), f)

def L.exact_time(t, b, d, e, f):
  +t1 = t
  +d1 = d
  +e1 = e
  %same_bound(B.an(t1, B.Ex{B.any()}), t1, d1, b, flat_ok(t1, B.Ex{B.any()}, d1, Unit{}, e1), f) : {S.said_time(unsome(_, S.Same{}), d1) == S.time(t1, d1) : Nat}
  said_time_ok(B.an(t1, B.Ex{B.any()}), t1, d1, flat_ok(t1, B.Ex{B.any()}, d1, Unit{}, e1))

def L.exact_space(t, b, d, e, f):
  +t1 = t
  +d1 = d
  +e1 = e
  %same_bound(B.an(t1, B.Ex{B.any()}), t1, d1, b, flat_ok(t1, B.Ex{B.any()}, d1, Unit{}, e1), f) : {S.said_space(unsome(_, S.Same{}), d1) == S.space(t1, d1) : Nat}
  said_space_ok(B.an(t1, B.Ex{B.any()}), t1, d1, flat_ok(t1, B.Ex{B.any()}, d1, Unit{}, e1), e1)

# A term with loops
# -----------------

# More of no more than.
law le_max_l:
  for a: Nat
  for b: Nat
  {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}

def le_max_l(a, b):
  match a:
    case 0n:
      le_zero(b)
    case 1n+ap:
      match b:
        case 0n:
          le_refl(ap)
        case 1n+bp:
          le_max_l(ap, bp)

law le_max_r:
  for a: Nat
  for b: Nat
  {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}

def le_max_r(a, b):
  match a:
    case 0n:
      le_refl(b)
    case 1n+ap:
      match b:
        case 0n:
          {==}
        case 1n+bp:
          le_max_r(ap, bp)

law max_lub:
  for a: Nat
  for b: Nat
  for c: Nat
  for ha: {Nat.is_le(a, c) == True{} : Bool}
  for hb: {Nat.is_le(b, c) == True{} : Bool}
  {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}

def max_lub(a, b, c, ha, hb):
  match a:
    case 0n:
      hb
    case 1n+ap:
      match b:
        case 0n:
          ha
        case 1n+bp:
          match c:
            case 0n:
              ha
            case 1n+cp:
              max_lub(ap, bp, cp, ha, hb)

law le_max:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  for h1: {Nat.is_le(a, b) == True{} : Bool}
  for h2: {Nat.is_le(c, d) == True{} : Bool}
  {Nat.is_le(Nat.max(a, c), Nat.max(b, d)) == True{} : Bool}

def le_max(a, b, c, d, h1, h2):
  max_lub(a, c, Nat.max(b, d), le_trans(a, b, Nat.max(b, d), h1, le_max_l(b, d)), le_trans(c, d, Nat.max(b, d), h2, le_max_r(b, d)))

law le_mul:
  for a: Nat
  for b: Nat
  for +c: Nat
  for +d: Nat
  for h1: {Nat.is_le(a, b) == True{} : Bool}
  for +h2: {Nat.is_le(c, d) == True{} : Bool}
  {Nat.is_le(Nat.mul(a, c), Nat.mul(b, d)) == True{} : Bool}

def le_mul(a, b, c, d, h1, h2):
  match a:
    case 0n:
      le_zero(Nat.mul(b, d))
    case 1n++ap:
      match b:
        case 0n:
          ft({Nat.is_le(Nat.add(c, Nat.mul(ap, c)), 0n) == True{} : Bool}, h1)
        case 1n++bp:
          le_add(c, d, Nat.mul(ap, c), Nat.mul(bp, d), h2, le_mul(ap, bp, c, d, h1, h2))

law sub_le:
  for a: Nat
  for b: Nat
  {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}

def sub_le(a, b):
  match a:
    case 0n:
      {==}
    case 1n++ap:
      match b:
        case 0n:
          le_refl(ap)
        case 1n++bp:
          le_trans(Nat.sub(ap, bp), ap, 1n+ap, sub_le(ap, bp), le_succ(ap))

# A split on an `or`.
law orsplit:
  for p: Bool
  for -q: Bool
  for -A: Type
  for h: {Bool.or(p, q) == True{} : Bool}
  for l: {p == True{} : Bool} -> A
  for r: {q == True{} : Bool} -> A
  A

def orsplit(p, q, A, h, l, r):
  match p:
    case True{}:
      l({==})
    case False{}:
      r(h)

# What a size is, for the C and the M given.
def ev(e: B.E, +c: Nat, +m: Nat) -> Nat:
  match e:
    case B.EK{k}:
      k
    case B.EC{}:
      c
    case B.EM{}:
      m
    case B.EMax{a, b}:
      Nat.max(ev(a, c, m), ev(b, c, m))
    case B.EAdd{a, b}:
      Nat.add(ev(a, c, m), ev(b, c, m))
    case B.EMul{a, b}:
      Nat.mul(ev(a, c, m), ev(b, c, m))

# x is no more than the size b.
def Bnd(x: Nat, b: B.Bd, +c: Nat, +m: Nat) -> Data:
  match b:
    case B.Top{}:
      Unit
    case B.Fin{e}:
      {Nat.is_le(x, ev(e, c, m)) == True{} : Bool}

law bnd_le:
  for x: Nat
  for y: Nat
  for b: B.Bd
  for +c: Nat
  for +m: Nat
  for h1: {Nat.is_le(x, y) == True{} : Bool}
  for h2: Bnd(y, b, c, m)
  Bnd(x, b, c, m)

def bnd_le(x, y, b, c, m, h1, h2):
  match b:
    case B.Top{}:
      Unit{}
    case B.Fin{e}:
      le_trans(x, y, ev(e, c, m), h1, h2)

law lek_ok:
  for +i: Nat
  for b: B.E
  for +c: Nat
  for +m: Nat
  for h: {B.lek(i, b) == True{} : Bool}
  {Nat.is_le(i, ev(b, c, m)) == True{} : Bool}

def lek_ok(i, b, c, m, h):
  match b:
    case B.EK{j}:
      h
    case B.EC{}:
      %Equal.sym(Nat, i, 0n, isz_ok(i, h)) : {Nat.is_le(_, c) == True{} : Bool}
      le_zero(c)
    case B.EM{}:
      %Equal.sym(Nat, i, 0n, isz_ok(i, h)) : {Nat.is_le(_, m) == True{} : Bool}
      le_zero(m)
    case B.EMax{+x, +y}:
      orsplit(B.lek(i, x), B.lek(i, y), {Nat.is_le(i, Nat.max(ev(x, c, m), ev(y, c, m))) == True{} : Bool}, h, e => le_trans(i, ev(x, c, m), Nat.max(ev(x, c, m), ev(y, c, m)), lek_ok(i, x, c, m, e), le_max_l(ev(x, c, m), ev(y, c, m))), e => le_trans(i, ev(y, c, m), Nat.max(ev(x, c, m), ev(y, c, m)), lek_ok(i, y, c, m, e), le_max_r(ev(x, c, m), ev(y, c, m))))
    case B.EAdd{+x, +y}:
      orsplit(B.lek(i, x), B.lek(i, y), {Nat.is_le(i, Nat.add(ev(x, c, m), ev(y, c, m))) == True{} : Bool}, h, e => le_trans(i, ev(x, c, m), Nat.add(ev(x, c, m), ev(y, c, m)), lek_ok(i, x, c, m, e), le_add_l(ev(x, c, m), ev(y, c, m))), e => le_trans(i, ev(y, c, m), Nat.add(ev(x, c, m), ev(y, c, m)), lek_ok(i, y, c, m, e), le_add_r(ev(x, c, m), ev(y, c, m))))
    case B.EMul{+x, +y}:
      %Equal.sym(Nat, i, 0n, isz_ok(i, h)) : {Nat.is_le(_, Nat.mul(ev(x, c, m), ev(y, c, m))) == True{} : Bool}
      le_zero(Nat.mul(ev(x, c, m), ev(y, c, m)))

law lec_ok:
  for b: B.E
  for +c: Nat
  for +m: Nat
  for h: {B.lec(b) == True{} : Bool}
  {Nat.is_le(c, ev(b, c, m)) == True{} : Bool}

def lec_ok(b, c, m, h):
  match b:
    case B.EK{j}:
      ft({Nat.is_le(c, j) == True{} : Bool}, h)
    case B.EC{}:
      le_refl(c)
    case B.EM{}:
      ft({Nat.is_le(c, m) == True{} : Bool}, h)
    case B.EMax{+x, +y}:
      orsplit(B.lec(x), B.lec(y), {Nat.is_le(c, Nat.max(ev(x, c, m), ev(y, c, m))) == True{} : Bool}, h, e => le_trans(c, ev(x, c, m), Nat.max(ev(x, c, m), ev(y, c, m)), lec_ok(x, c, m, e), le_max_l(ev(x, c, m), ev(y, c, m))), e => le_trans(c, ev(y, c, m), Nat.max(ev(x, c, m), ev(y, c, m)), lec_ok(y, c, m, e), le_max_r(ev(x, c, m), ev(y, c, m))))
    case B.EAdd{+x, +y}:
      orsplit(B.lec(x), B.lec(y), {Nat.is_le(c, Nat.add(ev(x, c, m), ev(y, c, m))) == True{} : Bool}, h, e => le_trans(c, ev(x, c, m), Nat.add(ev(x, c, m), ev(y, c, m)), lec_ok(x, c, m, e), le_add_l(ev(x, c, m), ev(y, c, m))), e => le_trans(c, ev(y, c, m), Nat.add(ev(x, c, m), ev(y, c, m)), lec_ok(y, c, m, e), le_add_r(ev(x, c, m), ev(y, c, m))))
    case B.EMul{x, y}:
      ft({Nat.is_le(c, Nat.mul(ev(x, c, m), ev(y, c, m))) == True{} : Bool}, h)

law lem_ok:
  for b: B.E
  for +c: Nat
  for +m: Nat
  for h: {B.lem(b) == True{} : Bool}
  {Nat.is_le(m, ev(b, c, m)) == True{} : Bool}

def lem_ok(b, c, m, h):
  match b:
    case B.EK{j}:
      ft({Nat.is_le(m, j) == True{} : Bool}, h)
    case B.EC{}:
      ft({Nat.is_le(m, c) == True{} : Bool}, h)
    case B.EM{}:
      le_refl(m)
    case B.EMax{+x, +y}:
      orsplit(B.lem(x), B.lem(y), {Nat.is_le(m, Nat.max(ev(x, c, m), ev(y, c, m))) == True{} : Bool}, h, e => le_trans(m, ev(x, c, m), Nat.max(ev(x, c, m), ev(y, c, m)), lem_ok(x, c, m, e), le_max_l(ev(x, c, m), ev(y, c, m))), e => le_trans(m, ev(y, c, m), Nat.max(ev(x, c, m), ev(y, c, m)), lem_ok(y, c, m, e), le_max_r(ev(x, c, m), ev(y, c, m))))
    case B.EAdd{+x, +y}:
      orsplit(B.lem(x), B.lem(y), {Nat.is_le(m, Nat.add(ev(x, c, m), ev(y, c, m))) == True{} : Bool}, h, e => le_trans(m, ev(x, c, m), Nat.add(ev(x, c, m), ev(y, c, m)), lem_ok(x, c, m, e), le_add_l(ev(x, c, m), ev(y, c, m))), e => le_trans(m, ev(y, c, m), Nat.add(ev(x, c, m), ev(y, c, m)), lem_ok(y, c, m, e), le_add_r(ev(x, c, m), ev(y, c, m))))
    case B.EMul{x, y}:
      ft({Nat.is_le(m, Nat.mul(ev(x, c, m), ev(y, c, m))) == True{} : Bool}, h)

law leq_ok:
  for +a: B.E
  for +b: B.E
  for +c: Nat
  for +m: Nat
  for +h: {B.leq(a, b) == True{} : Bool}
  {Nat.is_le(ev(a, c, m), ev(b, c, m)) == True{} : Bool}

def leq_ok(a, b, c, m, h):
  match a:
    case B.EK{+i}:
      lek_ok(i, b, c, m, h)
    case B.EC{}:
      lec_ok(b, c, m, h)
    case B.EM{}:
      lem_ok(b, c, m, h)
    case B.EMax{+x, +y}:
      max_lub(ev(x, c, m), ev(y, c, m), ev(b, c, m), leq_ok(x, b, c, m, and_l(B.leq(x, b), B.leq(y, b), h)), leq_ok(y, b, c, m, and_r(B.leq(x, b), B.leq(y, b), h)))
    case B.EAdd{+x, +y}:
      match b:
        case B.EK{j}:
          ft({Nat.is_le(Nat.add(ev(x, c, m), ev(y, c, m)), j) == True{} : Bool}, h)
        case B.EC{}:
          ft({Nat.is_le(Nat.add(ev(x, c, m), ev(y, c, m)), c) == True{} : Bool}, h)
        case B.EM{}:
          ft({Nat.is_le(Nat.add(ev(x, c, m), ev(y, c, m)), m) == True{} : Bool}, h)
        case B.EMax{+p, +q}:
          orsplit(B.leq(a, p), B.leq(a, q), {Nat.is_le(Nat.add(ev(x, c, m), ev(y, c, m)), Nat.max(ev(p, c, m), ev(q, c, m))) == True{} : Bool}, h, e => le_trans(Nat.add(ev(x, c, m), ev(y, c, m)), ev(p, c, m), Nat.max(ev(p, c, m), ev(q, c, m)), leq_ok(a, p, c, m, e), le_max_l(ev(p, c, m), ev(q, c, m))), e => le_trans(Nat.add(ev(x, c, m), ev(y, c, m)), ev(q, c, m), Nat.max(ev(p, c, m), ev(q, c, m)), leq_ok(a, q, c, m, e), le_max_r(ev(p, c, m), ev(q, c, m))))
        case B.EAdd{+p, +q}:
          le_add(ev(x, c, m), ev(p, c, m), ev(y, c, m), ev(q, c, m), leq_ok(x, p, c, m, and_l(B.leq(x, p), B.leq(y, q), h)), leq_ok(y, q, c, m, and_r(B.leq(x, p), B.leq(y, q), h)))
        case B.EMul{p, q}:
          ft({Nat.is_le(Nat.add(ev(x, c, m), ev(y, c, m)), Nat.mul(ev(p, c, m), ev(q, c, m))) == True{} : Bool}, h)
    case B.EMul{+x, +y}:
      match b:
        case B.EK{j}:
          ft({Nat.is_le(Nat.mul(ev(x, c, m), ev(y, c, m)), j) == True{} : Bool}, h)
        case B.EC{}:
          ft({Nat.is_le(Nat.mul(ev(x, c, m), ev(y, c, m)), c) == True{} : Bool}, h)
        case B.EM{}:
          ft({Nat.is_le(Nat.mul(ev(x, c, m), ev(y, c, m)), m) == True{} : Bool}, h)
        case B.EMax{+p, +q}:
          orsplit(B.leq(a, p), B.leq(a, q), {Nat.is_le(Nat.mul(ev(x, c, m), ev(y, c, m)), Nat.max(ev(p, c, m), ev(q, c, m))) == True{} : Bool}, h, e => le_trans(Nat.mul(ev(x, c, m), ev(y, c, m)), ev(p, c, m), Nat.max(ev(p, c, m), ev(q, c, m)), leq_ok(a, p, c, m, e), le_max_l(ev(p, c, m), ev(q, c, m))), e => le_trans(Nat.mul(ev(x, c, m), ev(y, c, m)), ev(q, c, m), Nat.max(ev(p, c, m), ev(q, c, m)), leq_ok(a, q, c, m, e), le_max_r(ev(p, c, m), ev(q, c, m))))
        case B.EAdd{p, q}:
          ft({Nat.is_le(Nat.mul(ev(x, c, m), ev(y, c, m)), Nat.add(ev(p, c, m), ev(q, c, m))) == True{} : Bool}, h)
        case B.EMul{+p, +q}:
          le_mul(ev(x, c, m), ev(p, c, m), ev(y, c, m), ev(q, c, m), leq_ok(x, p, c, m, and_l(B.leq(x, p), B.leq(y, q), h)), leq_ok(y, q, c, m, and_r(B.leq(x, p), B.leq(y, q), h)))

law bleq_ok:
  for x: B.Bd
  for y: B.Bd
  for +c: Nat
  for +m: Nat
  for v: Nat
  for h: {B.bleq(x, y) == True{} : Bool}
  for hx: Bnd(v, x, c, m)
  Bnd(v, y, c, m)

def bleq_ok(x, y, c, m, v, h, hx):
  match x:
    case B.Top{}:
      match y:
        case B.Top{}:
          Unit{}
        case B.Fin{f}:
          ft({Nat.is_le(v, ev(f, c, m)) == True{} : Bool}, h)
    case B.Fin{+e}:
      match y:
        case B.Top{}:
          Unit{}
        case B.Fin{+f}:
          le_trans(v, ev(e, c, m), ev(f, c, m), hx, leq_ok(e, f, c, m, h))

law zadd_ev:
  for i: Nat
  for -b: B.E
  for -c: Nat
  for -m: Nat
  {ev(B.zadd(i, b), c, m) == Nat.add(i, ev(b, c, m)) : Nat}

def zadd_ev(i, b, c, m):
  match i:
    case 0n:
      {==}
    case 1n+p:
      {==}

law eadd_ev:
  for e: B.E
  for f: B.E
  for -c: Nat
  for -m: Nat
  {ev(B.eadd(e, f), c, m) == Nat.add(ev(e, c, m), ev(f, c, m)) : Nat}

def eadd_ev(e, f, c, m):
  match e:
    case B.EK{i}:
      match f:
        case B.EK{j}:
          {==}
        case B.EC{}:
          zadd_ev(i, B.EC{}, c, m)
        case B.EM{}:
          zadd_ev(i, B.EM{}, c, m)
        case B.EMax{x, y}:
          zadd_ev(i, B.EMax{x, y}, c, m)
        case B.EAdd{x, y}:
          zadd_ev(i, B.EAdd{x, y}, c, m)
        case B.EMul{x, y}:
          zadd_ev(i, B.EMul{x, y}, c, m)
    case B.EC{}:
      {==}
    case B.EM{}:
      {==}
    case B.EMax{x, y}:
      {==}
    case B.EAdd{x, y}:
      {==}
    case B.EMul{x, y}:
      {==}

law badd_ok:
  for x: B.Bd
  for y: B.Bd
  for +c: Nat
  for +m: Nat
  for +vx: Nat
  for +vy: Nat
  for hx: Bnd(vx, x, c, m)
  for hy: Bnd(vy, y, c, m)
  Bnd(Nat.add(vx, vy), B.badd(x, y), c, m)

def badd_ok(x, y, c, m, vx, vy, hx, hy):
  match x:
    case B.Top{}:
      Unit{}
    case B.Fin{+e}:
      match y:
        case B.Top{}:
          Unit{}
        case B.Fin{+f}:
          %Equal.sym(Nat, ev(B.eadd(e, f), c, m), Nat.add(ev(e, c, m), ev(f, c, m)), eadd_ev(e, f, c, m)) : {Nat.is_le(Nat.add(vx, vy), _) == True{} : Bool}
          le_add(vx, ev(e, c, m), vy, ev(f, c, m), hx, hy)

law bmul_ok:
  for x: B.Bd
  for y: B.Bd
  for +c: Nat
  for +m: Nat
  for +vx: Nat
  for +vy: Nat
  for hx: Bnd(vx, x, c, m)
  for hy: Bnd(vy, y, c, m)
  Bnd(Nat.mul(vx, vy), B.bmul(x, y), c, m)

def bmul_ok(x, y, c, m, vx, vy, hx, hy):
  match x:
    case B.Top{}:
      Unit{}
    case B.Fin{e}:
      match y:
        case B.Top{}:
          Unit{}
        case B.Fin{f}:
          le_mul(vx, ev(e, c, m), vy, ev(f, c, m), hx, hy)

law bmax_l:
  for x: B.Bd
  for y: B.Bd
  for +c: Nat
  for +m: Nat
  for v: Nat
  for hx: Bnd(v, x, c, m)
  Bnd(v, B.bmax(x, y), c, m)

def bmax_l(x, y, c, m, v, hx):
  match x:
    case B.Top{}:
      Unit{}
    case B.Fin{+e}:
      match y:
        case B.Top{}:
          Unit{}
        case B.Fin{+f}:
          le_trans(v, ev(e, c, m), Nat.max(ev(e, c, m), ev(f, c, m)), hx, le_max_l(ev(e, c, m), ev(f, c, m)))

law bmax_r:
  for x: B.Bd
  for y: B.Bd
  for +c: Nat
  for +m: Nat
  for v: Nat
  for hy: Bnd(v, y, c, m)
  Bnd(v, B.bmax(x, y), c, m)

def bmax_r(x, y, c, m, v, hy):
  match x:
    case B.Top{}:
      Unit{}
    case B.Fin{+e}:
      match y:
        case B.Top{}:
          Unit{}
        case B.Fin{+f}:
          le_trans(v, ev(f, c, m), Nat.max(ev(e, c, m), ev(f, c, m)), hy, le_max_r(ev(e, c, m), ev(f, c, m)))

# The join of two sizes is no less than either.
law bj2_l:
  for le: Bool
  for x: B.Bd
  for y: B.Bd
  for +c: Nat
  for +m: Nat
  for v: Nat
  for el: {B.bleq(x, y) == le : Bool}
  for hx: Bnd(v, x, c, m)
  Bnd(v, B.bj2(le, x, y), c, m)

def bj2_l(le, x, y, c, m, v, el, hx):
  match le:
    case True{}:
      bleq_ok(x, y, c, m, v, el, hx)
    case False{}:
      bmax_l(x, y, c, m, v, hx)

law bj2_r:
  for le: Bool
  for x: B.Bd
  for y: B.Bd
  for +c: Nat
  for +m: Nat
  for v: Nat
  for hy: Bnd(v, y, c, m)
  Bnd(v, B.bj2(le, x, y), c, m)

def bj2_r(le, x, y, c, m, v, hy):
  match le:
    case True{}:
      hy
    case False{}:
      bmax_r(x, y, c, m, v, hy)

law bj1_l:
  for ge: Bool
  for w: Bool
  for +x: B.Bd
  for +y: B.Bd
  for +c: Nat
  for +m: Nat
  for v: Nat
  for hx: Bnd(v, x, c, m)
  Bnd(v, B.bj1(ge, w, x, y), c, m)

def bj1_l(ge, w, x, y, c, m, v, hx):
  match ge:
    case True{}:
      hx
    case False{}:
      match w:
        case True{}:
          Unit{}
        case False{}:
          bj2_l(B.bleq(x, y), x, y, c, m, v, {==}, hx)

law bj1_r:
  for ge: Bool
  for w: Bool
  for +x: B.Bd
  for +y: B.Bd
  for +c: Nat
  for +m: Nat
  for v: Nat
  for eg: {B.bleq(y, x) == ge : Bool}
  for hy: Bnd(v, y, c, m)
  Bnd(v, B.bj1(ge, w, x, y), c, m)

def bj1_r(ge, w, x, y, c, m, v, eg, hy):
  match ge:
    case True{}:
      bleq_ok(y, x, c, m, v, eg, hy)
    case False{}:
      match w:
        case True{}:
          Unit{}
        case False{}:
          bj2_r(B.bleq(x, y), x, y, c, m, v, hy)

law bj_l:
  for w: Bool
  for +x: B.Bd
  for +y: B.Bd
  for +c: Nat
  for +m: Nat
  for v: Nat
  for hx: Bnd(v, x, c, m)
  Bnd(v, B.bj(w, x, y), c, m)

def bj_l(w, x, y, c, m, v, hx):
  bj1_l(B.bleq(y, x), w, x, y, c, m, v, hx)

law bj_r:
  for w: Bool
  for +x: B.Bd
  for +y: B.Bd
  for +c: Nat
  for +m: Nat
  for v: Nat
  for hy: Bnd(v, y, c, m)
  Bnd(v, B.bj(w, x, y), c, m)

def bj_r(w, x, y, c, m, v, hy):
  bj1_r(B.bleq(y, x), w, x, y, c, m, v, {==}, hy)

# Data: the sizes of the halves
# -----------------------------

law choose_le:
  for f: Bool
  for k: Nat
  {Nat.is_le(S.choose(Nat, f, 1n, 1n+k), 1n+k) == True{} : Bool}

def choose_le(f, k):
  match f:
    case True{}:
      le_zero(k)
    case False{}:
      le_refl(k)

law numeral_cells:
  for v: S.D
  for h: {S.numeral(v) == True{} : Bool}
  {Nat.is_le(S.cells(v), 1n) == True{} : Bool}

def numeral_cells(v, h):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      %Equal.sym(Bool, S.numeral(S.Pair{a, b}), True{}, h) : {Nat.is_le(S.choose(Nat, _, 1n, 1n+Nat.add(S.cells(a), S.cells(b))), 1n) == True{} : Bool}
      {==}

law cells_left:
  for v: S.D
  {Nat.is_le(S.cells(S.left(v)), S.cells(v)) == True{} : Bool}

def cells_left(v):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{a, +b}:
      match a:
        case S.Atom{}:
          le_zero(S.cells(S.Pair{S.Atom{}, b}))
        case S.Pair{+x, +y}:
          le_trans(S.cells(S.Pair{x, y}), Nat.add(S.cells(S.Pair{x, y}), S.cells(b)), 1n+Nat.add(S.cells(S.Pair{x, y}), S.cells(b)), le_add_l(S.cells(S.Pair{x, y}), S.cells(b)), le_succ(Nat.add(S.cells(S.Pair{x, y}), S.cells(b))))

law cells_right_num:
  for f: Bool
  for cb: Nat
  for hf: {f == True{} : Bool} -> {Nat.is_le(cb, 1n) == True{} : Bool}
  {Nat.is_le(cb, S.choose(Nat, f, 1n, 1n+cb)) == True{} : Bool}

def cells_right_num(f, cb, hf):
  match f:
    case True{}:
      hf({==})
    case False{}:
      le_succ(cb)

law cells_right:
  for v: S.D
  {Nat.is_le(S.cells(S.right(v)), S.cells(v)) == True{} : Bool}

def cells_right(v):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{a, +b}:
      match a:
        case S.Atom{}:
          cells_right_num(S.numeral(b), S.cells(b), e => numeral_cells(b, e))
        case S.Pair{+x, +y}:
          le_trans(S.cells(b), Nat.add(S.cells(S.Pair{x, y}), S.cells(b)), 1n+Nat.add(S.cells(S.Pair{x, y}), S.cells(b)), le_add_r(S.cells(S.Pair{x, y}), S.cells(b)), le_succ(Nat.add(S.cells(S.Pair{x, y}), S.cells(b))))

law nodes_left:
  for v: S.D
  {Nat.is_le(S.nodes(S.left(v)), S.nodes(v)) == True{} : Bool}

def nodes_left(v):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      le_trans(S.nodes(a), Nat.add(S.nodes(a), S.nodes(b)), 1n+Nat.add(S.nodes(a), S.nodes(b)), le_add_l(S.nodes(a), S.nodes(b)), le_succ(Nat.add(S.nodes(a), S.nodes(b))))

law nodes_right:
  for v: S.D
  {Nat.is_le(S.nodes(S.right(v)), S.nodes(v)) == True{} : Bool}

def nodes_right(v):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      le_trans(S.nodes(b), Nat.add(S.nodes(a), S.nodes(b)), 1n+Nat.add(S.nodes(a), S.nodes(b)), le_add_r(S.nodes(a), S.nodes(b)), le_succ(Nat.add(S.nodes(a), S.nodes(b))))

law num_nodes:
  for v: S.D
  {Nat.is_le(S.num(v), S.nodes(v)) == True{} : Bool}

def num_nodes(v):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      le_trans(S.num(b), S.nodes(b), Nat.add(S.nodes(a), S.nodes(b)), num_nodes(b), le_add_r(S.nodes(a), S.nodes(b)))

law num_lr:
  for v: S.D
  {Nat.is_le(Nat.add(S.num(S.left(v)), S.num(S.right(v))), S.nodes(v)) == True{} : Bool}

def num_lr(v):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      le_trans(Nat.add(S.num(a), S.num(b)), Nat.add(S.nodes(a), S.nodes(b)), 1n+Nat.add(S.nodes(a), S.nodes(b)), le_add(S.num(a), S.nodes(a), S.num(b), S.nodes(b), num_nodes(a), num_nodes(b)), le_succ(Nat.add(S.nodes(a), S.nodes(b))))

law numr_le:
  for v: S.D
  {Nat.is_le(S.num(S.right(v)), S.num(v)) == True{} : Bool}

def numr_le(v):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      le_succ(S.num(b))

law num_le_right:
  for v: S.D
  {Nat.is_le(S.num(v), 1n+S.num(S.right(v))) == True{} : Bool}

def num_le_right(v):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      le_refl(S.num(b))

law numeral_right:
  for v: S.D
  for h: {S.numeral(v) == True{} : Bool}
  {S.numeral(S.right(v)) == True{} : Bool}

def numeral_right(v, h):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      match a:
        case S.Atom{}:
          h
        case S.Pair{x, y}:
          ft({S.numeral(b) == True{} : Bool}, h)

law numeral_left:
  for v: S.D
  for h: {S.numeral(v) == True{} : Bool}
  {S.left(v) == S.Atom{} : S.D}

def numeral_left(v, h):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      match a:
        case S.Atom{}:
          {==}
        case S.Pair{x, y}:
          ft({S.Pair{x, y} == S.Atom{} : S.D}, h)

law numeral_lr:
  for v: S.D
  for h: {S.numeral(v) == True{} : Bool}
  {Nat.is_le(Nat.add(S.num(S.left(v)), S.num(S.right(v))), S.num(v)) == True{} : Bool}

def numeral_lr(v, h):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      match a:
        case S.Atom{}:
          le_succ(S.num(b))
        case S.Pair{x, y}:
          ft({Nat.is_le(Nat.add(1n+S.num(y), S.num(b)), 1n+S.num(b)) == True{} : Bool}, h)

law numeral_nodes:
  for v: S.D
  for h: {S.numeral(v) == True{} : Bool}
  {S.nodes(v) == S.num(v) : Nat}

def numeral_nodes(v, h):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      match a:
        case S.Atom{}:
          %numeral_nodes(b, h) : {1n+S.nodes(b) == 1n+_ : Nat}
          {==}
        case S.Pair{x, y}:
          ft({1n+Nat.add(S.nodes(S.Pair{x, y}), S.nodes(b)) == 1n+S.num(b) : Nat}, h)

law num0_atom:
  for v: S.D
  for h: {Nat.is_le(S.num(v), 0n) == True{} : Bool}
  {v == S.Atom{} : S.D}

def num0_atom(v, h):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      ft({S.Pair{a, b} == S.Atom{} : S.D}, h)

law cells_pair_le:
  for v: S.D
  {Nat.is_le(S.cells(v), 1n+Nat.add(S.cells(S.left(v)), S.cells(S.right(v)))) == True{} : Bool}

def cells_pair_le(v):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      choose_le(S.numeral(S.Pair{a, b}), Nat.add(S.cells(a), S.cells(b)))

law nodes_pair_le:
  for v: S.D
  {Nat.is_le(S.nodes(v), 1n+Nat.add(S.nodes(S.left(v)), S.nodes(S.right(v)))) == True{} : Bool}

def nodes_pair_le(v):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      le_refl(Nat.add(S.nodes(a), S.nodes(b)))

# The digits of a number are no more than it.
law half_le:
  for q: Nat
  {Nat.is_le(S.half(q), q) == True{} : Bool}

def half_le(q):
  match q:
    case 0n:
      {==}
    case 1n+p:
      match p:
        case 0n:
          {==}
        case 1n++r:
          le_trans(S.half(r), r, 1n+r, half_le(r), le_succ(r))

law half_lt:
  for m: Nat
  {Nat.is_le(S.half(1n+m), m) == True{} : Bool}

def half_lt(m):
  match m:
    case 0n:
      {==}
    case 1n+q:
      half_le(q)

law bitsgo_le:
  for f: Nat
  for n: Nat
  {Nat.is_le(S.bits.go(f, n), n) == True{} : Bool}

def bitsgo_le(f, n):
  match f:
    case 0n:
      le_zero(n)
    case 1n++g:
      match n:
        case 0n:
          {==}
        case 1n++m:
          le_trans(S.bits.go(g, S.half(1n+m)), S.half(1n+m), m, bitsgo_le(g, S.half(1n+m)), half_lt(m))

law bits_le:
  for +n: Nat
  {Nat.is_le(S.bits(n), n) == True{} : Bool}

def bits_le(n):
  bitsgo_le(n, n)

# A quotient and a remainder are no more than what is divided.
law divgo_fst:
  for n: Nat
  for m: Nat
  for +d: Nat
  for +r: Nat
  {Nat.is_le(Pair.fst(Nat, Nat, Nat.divmod.go(n, m, d, r)), Nat.add(d, n)) == True{} : Bool}

def divgo_fst(n, m, d, r):
  match n:
    case 0n:
      le_add_l(d, 0n)
    case 1n++np:
      match m:
        case 0n:
          %Equal.sym(Nat, Nat.add(d, 1n+np), 1n+Nat.add(d, np), add_succ_r(d, np)) : {Nat.is_le(Pair.fst(Nat, Nat, Nat.divmod.go(np, r, 1n+d, 0n)), _) == True{} : Bool}
          divgo_fst(np, r, 1n+d, 0n)
        case 1n++mp:
          %Equal.sym(Nat, Nat.add(d, 1n+np), 1n+Nat.add(d, np), add_succ_r(d, np)) : {Nat.is_le(Pair.fst(Nat, Nat, Nat.divmod.go(np, mp, d, 1n+r)), _) == True{} : Bool}
          le_trans(Pair.fst(Nat, Nat, Nat.divmod.go(np, mp, d, 1n+r)), Nat.add(d, np), 1n+Nat.add(d, np), divgo_fst(np, mp, d, 1n+r), le_succ(Nat.add(d, np)))

law divgo_snd:
  for n: Nat
  for m: Nat
  for +d: Nat
  for +r: Nat
  {Nat.is_le(Pair.snd(Nat, Nat, Nat.divmod.go(n, m, d, r)), Nat.add(r, n)) == True{} : Bool}

def divgo_snd(n, m, d, r):
  match n:
    case 0n:
      le_add_l(r, 0n)
    case 1n++np:
      match m:
        case 0n:
          le_trans(Pair.snd(Nat, Nat, Nat.divmod.go(np, r, 1n+d, 0n)), np, Nat.add(r, 1n+np), divgo_snd(np, r, 1n+d, 0n), le_trans(np, 1n+np, Nat.add(r, 1n+np), le_succ(np), le_add_r(r, 1n+np)))
        case 1n++mp:
          %Equal.sym(Nat, Nat.add(r, 1n+np), 1n+Nat.add(r, np), add_succ_r(r, np)) : {Nat.is_le(Pair.snd(Nat, Nat, Nat.divmod.go(np, mp, d, 1n+r)), _) == True{} : Bool}
          divgo_snd(np, mp, d, 1n+r)

law div_le:
  for +a: Nat
  for b: Nat
  {Nat.is_le(Nat.div(a, b), a) == True{} : Bool}

def div_le(a, b):
  match b:
    case 0n:
      le_zero(a)
    case 1n+bp:
      divgo_fst(a, bp, 0n, 0n)

law mod_le:
  for +a: Nat
  for b: Nat
  {Nat.is_le(Nat.mod(a, b), a) == True{} : Bool}

def mod_le(a, b):
  match b:
    case 0n:
      le_refl(a)
    case 1n+bp:
      divgo_snd(a, bp, 0n, 0n)

# Shapes
# ------

# The datum v is of the shape a, for the C and the M given.
def In(a: B.Sh, +c: Nat, +m: Nat, +v: S.D) -> Data:
  match a:
    case B.Nm{u}:
      And<{S.numeral(v) == True{} : Bool}, Bnd(S.num(v), u, c, m)>
    case B.Sub{cb, mb}:
      And<Bnd(S.cells(v), cb, c, m), Bnd(S.nodes(v), mb, c, m)>
    case B.Pr{x, y}:
      And<In(x, c, m, S.left(v)), In(y, c, m, S.right(v))>

law lft_ok:
  for a: B.Sh
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for h: In(a, c, m, v)
  In(B.lft(a), c, m, S.left(v))

def lft_ok(a, c, m, v, h):
  match a:
    case B.Nm{u}:
      match h:
        case Conj{hn, hb}:
          %Equal.sym(S.D, S.left(v), S.Atom{}, numeral_left(v, hn)) : In(B.Nm{B.zero()}, c, m, _)
          Conj{{==}, {==}}
    case B.Sub{cb, mb}:
      match h:
        case Conj{h1, h2}:
          Conj{bnd_le(S.cells(S.left(v)), S.cells(v), cb, c, m, cells_left(v), h1), bnd_le(S.nodes(S.left(v)), S.nodes(v), mb, c, m, nodes_left(v), h2)}
    case B.Pr{x, y}:
      match h:
        case Conj{hl, hr}:
          hl

law rgt_ok:
  for a: B.Sh
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for h: In(a, c, m, v)
  In(B.rgt(a), c, m, S.right(v))

def rgt_ok(a, c, m, v, h):
  match a:
    case B.Nm{u}:
      match h:
        case Conj{hn, hb}:
          Conj{numeral_right(v, hn), bnd_le(S.num(S.right(v)), S.num(v), u, c, m, numr_le(v), hb)}
    case B.Sub{cb, mb}:
      match h:
        case Conj{h1, h2}:
          Conj{bnd_le(S.cells(S.right(v)), S.cells(v), cb, c, m, cells_right(v), h1), bnd_le(S.nodes(S.right(v)), S.nodes(v), mb, c, m, nodes_right(v), h2)}
    case B.Pr{x, y}:
      match h:
        case Conj{hl, hr}:
          hr

# A size that is 0 holds only the atom.
law zero_atom:
  for u: B.Bd
  for -c: Nat
  for -m: Nat
  for v: S.D
  for e: {B.iszero(u) == True{} : Bool}
  for hb: Bnd(S.num(v), u, c, m)
  {v == S.Atom{} : S.D}

def zero_atom(u, c, m, v, e, hb):
  match u:
    case B.Top{}:
      ft({v == S.Atom{} : S.D}, e)
    case B.Fin{x}:
      match x:
        case B.EK{k}:
          match k:
            case 0n:
              num0_atom(v, hb)
            case 1n+p:
              ft({v == S.Atom{} : S.D}, e)
        case B.EC{}:
          ft({v == S.Atom{} : S.D}, e)
        case B.EM{}:
          ft({v == S.Atom{} : S.D}, e)
        case B.EMax{p, q}:
          ft({v == S.Atom{} : S.D}, e)
        case B.EAdd{p, q}:
          ft({v == S.Atom{} : S.D}, e)
        case B.EMul{p, q}:
          ft({v == S.Atom{} : S.D}, e)

law isatom_ok:
  for a: B.Sh
  for -c: Nat
  for -m: Nat
  for v: S.D
  for e: {B.isatom(a) == True{} : Bool}
  for h: In(a, c, m, v)
  {v == S.Atom{} : S.D}

def isatom_ok(a, c, m, v, e, h):
  match a:
    case B.Nm{u}:
      match h:
        case Conj{hn, hb}:
          zero_atom(u, c, m, v, e, hb)
    case B.Sub{cb, mb}:
      ft({v == S.Atom{} : S.D}, e)
    case B.Pr{x, y}:
      ft({v == S.Atom{} : S.D}, e)

law pairn_ok:
  for z: Bool
  for a: B.Sh
  for b: B.Sh
  for +c: Nat
  for +m: Nat
  for +x: S.D
  for +y: S.D
  for ez: {B.isatom(a) == z : Bool}
  for ha: In(a, c, m, x)
  for hb: In(b, c, m, y)
  In(B.pairn(z, a, b), c, m, S.Pair{x, y})

def pairn_ok(z, a, b, c, m, x, y, ez, ha, hb):
  match z:
    case True{}:
      match b:
        case B.Nm{u}:
          match hb:
            case Conj{hn, hu}:
              %Equal.sym(S.D, x, S.Atom{}, isatom_ok(a, c, m, x, ez, ha)) : In(B.Nm{B.badd(B.one(), u)}, c, m, S.Pair{_, y})
              Conj{hn, badd_ok(B.one(), u, c, m, 1n, S.num(y), {==}, hu)}
        case B.Sub{cb, mb}:
          Conj{ha, hb}
        case B.Pr{p, q}:
          Conj{ha, hb}
    case False{}:
      Conj{ha, hb}

law pair_ok:
  for +a: B.Sh
  for b: B.Sh
  for +c: Nat
  for +m: Nat
  for +x: S.D
  for +y: S.D
  for ha: In(a, c, m, x)
  for hb: In(b, c, m, y)
  In(B.pair(a, b), c, m, S.Pair{x, y})

def pair_ok(a, b, c, m, x, y, ha, hb):
  pairn_ok(B.isatom(a), a, b, c, m, x, y, {==}, ha, hb)

law cellsn_ok:
  for z: Bool
  for u: B.Bd
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for ez: {B.iszero(u) == z : Bool}
  for hn: {S.numeral(v) == True{} : Bool}
  for hb: Bnd(S.num(v), u, c, m)
  Bnd(S.cells(v), B.cellsn(z), c, m)

def cellsn_ok(z, u, c, m, v, ez, hn, hb):
  match z:
    case True{}:
      %Equal.sym(S.D, v, S.Atom{}, zero_atom(u, c, m, v, ez, hb)) : {Nat.is_le(S.cells(_), 0n) == True{} : Bool}
      {==}
    case False{}:
      numeral_cells(v, hn)

law cells_ok:
  for a: B.Sh
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for h: In(a, c, m, v)
  Bnd(S.cells(v), B.cellsb(a), c, m)

def cells_ok(a, c, m, v, h):
  match a:
    case B.Nm{+u}:
      match h:
        case Conj{hn, hb}:
          cellsn_ok(B.iszero(u), u, c, m, v, {==}, hn, hb)
    case B.Sub{cb, mb}:
      match h:
        case Conj{h1, h2}:
          h1
    case B.Pr{+x, +y}:
      match h:
        case Conj{hl, hr}:
          bnd_le(S.cells(v), 1n+Nat.add(S.cells(S.left(v)), S.cells(S.right(v))), B.badd(B.one(), B.badd(B.cellsb(x), B.cellsb(y))), c, m, cells_pair_le(v), badd_ok(B.one(), B.badd(B.cellsb(x), B.cellsb(y)), c, m, 1n, Nat.add(S.cells(S.left(v)), S.cells(S.right(v))), {==}, badd_ok(B.cellsb(x), B.cellsb(y), c, m, S.cells(S.left(v)), S.cells(S.right(v)), cells_ok(x, c, m, S.left(v), hl), cells_ok(y, c, m, S.right(v), hr))))

law nodes_ok:
  for a: B.Sh
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for h: In(a, c, m, v)
  Bnd(S.nodes(v), B.nodesb(a), c, m)

def nodes_ok(a, c, m, v, h):
  match a:
    case B.Nm{u}:
      match h:
        case Conj{hn, hb}:
          %Equal.sym(Nat, S.nodes(v), S.num(v), numeral_nodes(v, hn)) : Bnd(_, u, c, m)
          hb
    case B.Sub{cb, mb}:
      match h:
        case Conj{h1, h2}:
          h2
    case B.Pr{+x, +y}:
      match h:
        case Conj{hl, hr}:
          bnd_le(S.nodes(v), 1n+Nat.add(S.nodes(S.left(v)), S.nodes(S.right(v))), B.badd(B.one(), B.badd(B.nodesb(x), B.nodesb(y))), c, m, nodes_pair_le(v), badd_ok(B.one(), B.badd(B.nodesb(x), B.nodesb(y)), c, m, 1n, Nat.add(S.nodes(S.left(v)), S.nodes(S.right(v))), {==}, badd_ok(B.nodesb(x), B.nodesb(y), c, m, S.nodes(S.left(v)), S.nodes(S.right(v)), nodes_ok(x, c, m, S.left(v), hl), nodes_ok(y, c, m, S.right(v), hr))))

law numb_ok:
  for a: B.Sh
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for h: In(a, c, m, v)
  Bnd(S.num(v), B.numb(a), c, m)

def numb_ok(a, c, m, v, h):
  match a:
    case B.Nm{u}:
      match h:
        case Conj{hn, hb}:
          hb
    case B.Sub{cb, mb}:
      match h:
        case Conj{h1, h2}:
          bnd_le(S.num(v), S.nodes(v), mb, c, m, num_nodes(v), h2)
    case B.Pr{x, +y}:
      match h:
        case Conj{hl, hr}:
          bnd_le(S.num(v), 1n+S.num(S.right(v)), B.badd(B.one(), B.numb(y)), c, m, num_le_right(v), badd_ok(B.one(), B.numb(y), c, m, 1n, S.num(S.right(v)), {==}, numb_ok(y, c, m, S.right(v), hr)))

# A number no more than u is of the shape Nm{u}.
law nm_mk:
  for +n: Nat
  for -u: B.Bd
  for -c: Nat
  for -m: Nat
  for hb: Bnd(n, u, c, m)
  In(B.Nm{u}, c, m, S.nat(n))

def nm_mk(n, u, c, m, hb):
  Conj{numeral_nat(n), (%nat_num(n) : Bnd(_, u, c, m); hb)}

law truth_in:
  for b: Bool
  for -c: Nat
  for -m: Nat
  In(B.Nm{B.one()}, c, m, S.truth(b))

def truth_in(b, c, m):
  match b:
    case True{}:
      Conj{{==}, {==}}
    case False{}:
      Conj{{==}, {==}}

law addsh_ok:
  for a: B.Sh
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for h: In(a, c, m, v)
  In(B.addsh(a), c, m, S.op(S.Add{}, v))

def addsh_ok(a, c, m, v, h):
  match a:
    case B.Nm{u}:
      match h:
        case Conj{hn, hb}:
          nm_mk(Nat.add(S.num(S.left(v)), S.num(S.right(v))), u, c, m, bnd_le(Nat.add(S.num(S.left(v)), S.num(S.right(v))), S.num(v), u, c, m, numeral_lr(v, hn), hb))
    case B.Sub{cb, mb}:
      match h:
        case Conj{h1, h2}:
          nm_mk(Nat.add(S.num(S.left(v)), S.num(S.right(v))), mb, c, m, bnd_le(Nat.add(S.num(S.left(v)), S.num(S.right(v))), S.nodes(v), mb, c, m, num_lr(v), h2))
    case B.Pr{+x, +y}:
      match h:
        case Conj{hl, hr}:
          nm_mk(Nat.add(S.num(S.left(v)), S.num(S.right(v))), B.badd(B.numb(x), B.numb(y)), c, m, badd_ok(B.numb(x), B.numb(y), c, m, S.num(S.left(v)), S.num(S.right(v)), numb_ok(x, c, m, S.left(v), hl), numb_ok(y, c, m, S.right(v), hr)))

law prim_ok:
  for o: S.Op
  for +a: B.Sh
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for +h: In(a, c, m, v)
  In(B.prim(o, a), c, m, S.op(o, v))

def prim_ok(o, a, c, m, v, h):
  match o:
    case S.Add{}:
      addsh_ok(a, c, m, v, h)
    case S.Sub{}:
      nm_mk(Nat.sub(S.num(S.left(v)), S.num(S.right(v))), B.numb(B.lft(a)), c, m, bnd_le(Nat.sub(S.num(S.left(v)), S.num(S.right(v))), S.num(S.left(v)), B.numb(B.lft(a)), c, m, sub_le(S.num(S.left(v)), S.num(S.right(v))), numb_ok(B.lft(a), c, m, S.left(v), lft_ok(a, c, m, v, h))))
    case S.Mul{}:
      nm_mk(Nat.mul(S.num(S.left(v)), S.num(S.right(v))), B.bmul(B.numb(B.lft(a)), B.numb(B.rgt(a))), c, m, bmul_ok(B.numb(B.lft(a)), B.numb(B.rgt(a)), c, m, S.num(S.left(v)), S.num(S.right(v)), numb_ok(B.lft(a), c, m, S.left(v), lft_ok(a, c, m, v, h)), numb_ok(B.rgt(a), c, m, S.right(v), rgt_ok(a, c, m, v, h))))
    case S.Div{}:
      Conj{nm_mk(Nat.div(S.num(S.left(v)), S.num(S.right(v))), B.numb(B.lft(a)), c, m, bnd_le(Nat.div(S.num(S.left(v)), S.num(S.right(v))), S.num(S.left(v)), B.numb(B.lft(a)), c, m, div_le(S.num(S.left(v)), S.num(S.right(v))), numb_ok(B.lft(a), c, m, S.left(v), lft_ok(a, c, m, v, h)))), nm_mk(Nat.mod(S.num(S.left(v)), S.num(S.right(v))), B.numb(B.lft(a)), c, m, bnd_le(Nat.mod(S.num(S.left(v)), S.num(S.right(v))), S.num(S.left(v)), B.numb(B.lft(a)), c, m, mod_le(S.num(S.left(v)), S.num(S.right(v))), numb_ok(B.lft(a), c, m, S.left(v), lft_ok(a, c, m, v, h))))}
    case S.Lt{}:
      truth_in(Nat.is_lt(S.num(S.left(v)), S.num(S.right(v))), c, m)
    case S.Eq{}:
      truth_in(Nat.is_eq(S.num(S.left(v)), S.num(S.right(v))), c, m)
    case S.Bits{}:
      nm_mk(S.bits(S.num(v)), B.numb(a), c, m, bnd_le(S.bits(S.num(v)), S.num(v), B.numb(a), c, m, bits_le(S.num(v)), numb_ok(a, c, m, v, h)))
    case S.Nodes{}:
      nm_mk(S.nodes(v), B.nodesb(a), c, m, nodes_ok(a, c, m, v, h))
    case S.Cells{}:
      nm_mk(S.cells(v), B.cellsb(a), c, m, cells_ok(a, c, m, v, h))

# The join of two shapes holds what either holds.
law joinn_l:
  for b: B.Sh
  for +w: Bool
  for +u: B.Bd
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for +h: In(B.Nm{u}, c, m, v)
  In(B.joinn(b, w, u), c, m, v)

def joinn_l(b, w, u, c, m, v, h):
  match b:
    case B.Nm{u2}:
      match h:
        case Conj{hn, hb}:
          Conj{hn, bj_l(w, u, u2, c, m, S.num(v), hb)}
    case B.Sub{cb, mb}:
      Conj{bj_r(False{}, cb, B.cellsn(B.iszero(u)), c, m, S.cells(v), cells_ok(B.Nm{u}, c, m, v, h)), bj_r(w, mb, u, c, m, S.nodes(v), nodes_ok(B.Nm{u}, c, m, v, h))}
    case B.Pr{x, y}:
      Conj{joinn_l(x, w, B.zero(), c, m, S.left(v), lft_ok(B.Nm{u}, c, m, v, h)), joinn_l(y, w, u, c, m, S.right(v), rgt_ok(B.Nm{u}, c, m, v, h))}

law joinn_r:
  for b: B.Sh
  for +w: Bool
  for +u: B.Bd
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for h: In(b, c, m, v)
  In(B.joinn(b, w, u), c, m, v)

def joinn_r(b, w, u, c, m, v, h):
  match b:
    case B.Nm{u2}:
      match h:
        case Conj{hn, hb}:
          Conj{hn, bj_r(w, u, u2, c, m, S.num(v), hb)}
    case B.Sub{cb, mb}:
      match h:
        case Conj{h1, h2}:
          Conj{bj_l(False{}, cb, B.cellsn(B.iszero(u)), c, m, S.cells(v), h1), bj_l(w, mb, u, c, m, S.nodes(v), h2)}
    case B.Pr{x, y}:
      match h:
        case Conj{hl, hr}:
          Conj{joinn_r(x, w, B.zero(), c, m, S.left(v), hl), joinn_r(y, w, u, c, m, S.right(v), hr)}

law joins_l:
  for +w: Bool
  for +cb: B.Bd
  for +mb: B.Bd
  for b: B.Sh
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for +h: In(B.Sub{cb, mb}, c, m, v)
  In(B.joins(w, cb, mb, b), c, m, v)

def joins_l(w, cb, mb, b, c, m, v, h):
  match b:
    case B.Nm{+u2}:
      match h:
        case Conj{h1, h2}:
          Conj{bj_l(False{}, cb, B.cellsn(B.iszero(u2)), c, m, S.cells(v), h1), bj_l(w, mb, u2, c, m, S.nodes(v), h2)}
    case B.Sub{c2, m2}:
      match h:
        case Conj{h1, h2}:
          Conj{bj_l(False{}, cb, c2, c, m, S.cells(v), h1), bj_l(w, mb, m2, c, m, S.nodes(v), h2)}
    case B.Pr{x, y}:
      Conj{joins_l(w, cb, mb, x, c, m, S.left(v), lft_ok(B.Sub{cb, mb}, c, m, v, h)), joins_l(w, cb, mb, y, c, m, S.right(v), rgt_ok(B.Sub{cb, mb}, c, m, v, h))}

law joins_r:
  for +w: Bool
  for +cb: B.Bd
  for +mb: B.Bd
  for b: B.Sh
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for +h: In(b, c, m, v)
  In(B.joins(w, cb, mb, b), c, m, v)

def joins_r(w, cb, mb, b, c, m, v, h):
  match b:
    case B.Nm{+u2}:
      Conj{bj_r(False{}, cb, B.cellsn(B.iszero(u2)), c, m, S.cells(v), cells_ok(B.Nm{u2}, c, m, v, h)), bj_r(w, mb, u2, c, m, S.nodes(v), nodes_ok(B.Nm{u2}, c, m, v, h))}
    case B.Sub{c2, m2}:
      match h:
        case Conj{h1, h2}:
          Conj{bj_r(False{}, cb, c2, c, m, S.cells(v), h1), bj_r(w, mb, m2, c, m, S.nodes(v), h2)}
    case B.Pr{x, y}:
      match h:
        case Conj{hl, hr}:
          Conj{joins_r(w, cb, mb, x, c, m, S.left(v), hl), joins_r(w, cb, mb, y, c, m, S.right(v), hr)}

law join_l:
  for +w: Bool
  for a: B.Sh
  for b: B.Sh
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for +h: In(a, c, m, v)
  In(B.join(w, a, b), c, m, v)

def join_l(w, a, b, c, m, v, h):
  match a:
    case B.Nm{u}:
      joinn_l(b, w, u, c, m, v, h)
    case B.Sub{cb, mb}:
      joins_l(w, cb, mb, b, c, m, v, h)
    case B.Pr{x, y}:
      match b:
        case B.Nm{u2}:
          match h:
            case Conj{hl, hr}:
              Conj{joinn_r(x, w, B.zero(), c, m, S.left(v), hl), joinn_r(y, w, u2, c, m, S.right(v), hr)}
        case B.Sub{+c2, +m2}:
          match h:
            case Conj{hl, hr}:
              Conj{joins_r(w, c2, m2, x, c, m, S.left(v), hl), joins_r(w, c2, m2, y, c, m, S.right(v), hr)}
        case B.Pr{x2, y2}:
          match h:
            case Conj{hl, hr}:
              Conj{join_l(w, x, x2, c, m, S.left(v), hl), join_l(w, y, y2, c, m, S.right(v), hr)}

law join_r:
  for +w: Bool
  for a: B.Sh
  for b: B.Sh
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for +h: In(b, c, m, v)
  In(B.join(w, a, b), c, m, v)

def join_r(w, a, b, c, m, v, h):
  match a:
    case B.Nm{u}:
      joinn_r(b, w, u, c, m, v, h)
    case B.Sub{cb, mb}:
      joins_r(w, cb, mb, b, c, m, v, h)
    case B.Pr{x, y}:
      match b:
        case B.Nm{+u2}:
          Conj{joinn_l(x, w, B.zero(), c, m, S.left(v), lft_ok(B.Nm{u2}, c, m, v, h)), joinn_l(y, w, u2, c, m, S.right(v), rgt_ok(B.Nm{u2}, c, m, v, h))}
        case B.Sub{+c2, +m2}:
          Conj{joins_l(w, c2, m2, x, c, m, S.left(v), lft_ok(B.Sub{c2, m2}, c, m, v, h)), joins_l(w, c2, m2, y, c, m, S.right(v), rgt_ok(B.Sub{c2, m2}, c, m, v, h))}
        case B.Pr{x2, y2}:
          match h:
            case Conj{hl, hr}:
              Conj{join_r(w, x, x2, c, m, S.left(v), hl), join_r(w, y, y2, c, m, S.right(v), hr)}

# What a shape holds, a shape that is no less holds.
law sleqn_ok:
  for b: B.Sh
  for +u: B.Bd
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for +e: {B.sleqn(b, u) == True{} : Bool}
  for +h: In(B.Nm{u}, c, m, v)
  In(b, c, m, v)

def sleqn_ok(b, u, c, m, v, e, h):
  match b:
    case B.Nm{u2}:
      match h:
        case Conj{hn, hb}:
          Conj{hn, bleq_ok(u, u2, c, m, S.num(v), e, hb)}
    case B.Sub{+cb, +mb}:
      Conj{bleq_ok(B.cellsn(B.iszero(u)), cb, c, m, S.cells(v), and_l(B.bleq(B.cellsn(B.iszero(u)), cb), B.bleq(u, mb), e), cells_ok(B.Nm{u}, c, m, v, h)), bleq_ok(u, mb, c, m, S.nodes(v), and_r(B.bleq(B.cellsn(B.iszero(u)), cb), B.bleq(u, mb), e), nodes_ok(B.Nm{u}, c, m, v, h))}
    case B.Pr{+x, +y}:
      Conj{sleqn_ok(x, B.zero(), c, m, S.left(v), and_l(B.sleqn(x, B.zero()), B.sleqn(y, u), e), lft_ok(B.Nm{u}, c, m, v, h)), sleqn_ok(y, u, c, m, S.right(v), and_r(B.sleqn(x, B.zero()), B.sleqn(y, u), e), rgt_ok(B.Nm{u}, c, m, v, h))}

law sleqs_ok:
  for +cb: B.Bd
  for +mb: B.Bd
  for b: B.Sh
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for +e: {B.sleqs(cb, mb, b) == True{} : Bool}
  for +h: In(B.Sub{cb, mb}, c, m, v)
  In(b, c, m, v)

def sleqs_ok(cb, mb, b, c, m, v, e, h):
  match b:
    case B.Nm{u2}:
      ft(In(B.Nm{u2}, c, m, v), e)
    case B.Sub{+c2, +m2}:
      match h:
        case Conj{h1, h2}:
          Conj{bleq_ok(cb, c2, c, m, S.cells(v), and_l(B.bleq(cb, c2), B.bleq(mb, m2), e), h1), bleq_ok(mb, m2, c, m, S.nodes(v), and_r(B.bleq(cb, c2), B.bleq(mb, m2), e), h2)}
    case B.Pr{+x, +y}:
      Conj{sleqs_ok(cb, mb, x, c, m, S.left(v), and_l(B.sleqs(cb, mb, x), B.sleqs(cb, mb, y), e), lft_ok(B.Sub{cb, mb}, c, m, v, h)), sleqs_ok(cb, mb, y, c, m, S.right(v), and_r(B.sleqs(cb, mb, x), B.sleqs(cb, mb, y), e), rgt_ok(B.Sub{cb, mb}, c, m, v, h))}

law sleq_ok:
  for a: B.Sh
  for b: B.Sh
  for +c: Nat
  for +m: Nat
  for +v: S.D
  for +e: {B.sleq(a, b) == True{} : Bool}
  for +h: In(a, c, m, v)
  In(b, c, m, v)

def sleq_ok(a, b, c, m, v, e, h):
  match a:
    case B.Nm{u}:
      sleqn_ok(b, u, c, m, v, e, h)
    case B.Sub{cb, mb}:
      sleqs_ok(cb, mb, b, c, m, v, e, h)
    case B.Pr{+x, +y}:
      match b:
        case B.Nm{u2}:
          ft(In(B.Nm{u2}, c, m, v), e)
        case B.Sub{+c2, +m2}:
          Conj{bleq_ok(B.cellsb(B.Pr{x, y}), c2, c, m, S.cells(v), and_l(B.bleq(B.cellsb(B.Pr{x, y}), c2), B.bleq(B.nodesb(B.Pr{x, y}), m2), e), cells_ok(B.Pr{x, y}, c, m, v, h)), bleq_ok(B.nodesb(B.Pr{x, y}), m2, c, m, S.nodes(v), and_r(B.bleq(B.cellsb(B.Pr{x, y}), c2), B.bleq(B.nodesb(B.Pr{x, y}), m2), e), nodes_ok(B.Pr{x, y}, c, m, v, h))}
        case B.Pr{+x2, +y2}:
          match h:
            case Conj{hl, hr}:
              Conj{sleq_ok(x, x2, c, m, S.left(v), and_l(B.sleq(x, x2), B.sleq(y, y2), e), hl), sleq_ok(y, y2, c, m, S.right(v), and_r(B.sleq(x, x2), B.sleq(y, y2), e), hr)}

# A shape said again in other sizes.
law keep_ok:
  for u: B.Bd
  for -d: B.Bd
  for -c: Nat
  for -m: Nat
  for -c2: Nat
  for -m2: Nat
  for -x: Nat
  for hu: Bnd(x, u, c, m)
  for hd: Bnd(x, d, c2, m2)
  Bnd(x, B.keep(u, d), c2, m2)

def keep_ok(u, d, c, m, c2, m2, x, hu, hd):
  match u:
    case B.Top{}:
      hd
    case B.Fin{e}:
      match e:
        case B.EK{k}:
          hu
        case B.EC{}:
          hd
        case B.EM{}:
          hd
        case B.EMax{p, q}:
          hd
        case B.EAdd{p, q}:
          hd
        case B.EMul{p, q}:
          hd

law reb_ok:
  for a: B.Sh
  for +cb: B.Bd
  for +mb: B.Bd
  for +c: Nat
  for +m: Nat
  for +c2: Nat
  for +m2: Nat
  for +v: S.D
  for h: In(a, c, m, v)
  for +hc: Bnd(S.cells(v), cb, c2, m2)
  for +hm: Bnd(S.nodes(v), mb, c2, m2)
  In(B.reb(a, cb, mb), c2, m2, v)

def reb_ok(a, cb, mb, c, m, c2, m2, v, h, hc, hm):
  match a:
    case B.Nm{u}:
      match h:
        case Conj{hn, hb}:
          Conj{hn, keep_ok(u, mb, c, m, c2, m2, S.num(v), hb, bnd_le(S.num(v), S.nodes(v), mb, c2, m2, num_nodes(v), hm))}
    case B.Sub{c0, m0}:
      match h:
        case Conj{h1, h2}:
          Conj{keep_ok(c0, cb, c, m, c2, m2, S.cells(v), h1, hc), keep_ok(m0, mb, c, m, c2, m2, S.nodes(v), h2, hm)}
    case B.Pr{x, y}:
      match h:
        case Conj{hl, hr}:
          Conj{reb_ok(x, cb, mb, c, m, c2, m2, S.left(v), hl, bnd_le(S.cells(S.left(v)), S.cells(v), cb, c2, m2, cells_left(v), hc), bnd_le(S.nodes(S.left(v)), S.nodes(v), mb, c2, m2, nodes_left(v), hm)), reb_ok(y, cb, mb, c, m, c2, m2, S.right(v), hr, bnd_le(S.cells(S.right(v)), S.cells(v), cb, c2, m2, cells_right(v), hc), bnd_le(S.nodes(S.right(v)), S.nodes(v), mb, c2, m2, nodes_right(v), hm))}

# Costs, as numbers
# -----------------

# A cost that is known.
def Finq(q: B.Q) -> Data:
  match q:
    case B.Inf{}:
      Empty
    case B.Kc{k}:
      Unit
    case B.Tm{k, e}:
      Unit

# What a cost is on the datum r.
def qv(q: B.Q, +r: S.D) -> Nat:
  match q:
    case B.Inf{}:
      0n
    case B.Kc{k}:
      k
    case B.Tm{k, +e}:
      Nat.add(k, S.num(S.mean(e, r)))

law le_eq_r:
  for -x: Nat
  for -a: Nat
  for -b: Nat
  for e: {a == b : Nat}
  for h: {Nat.is_le(x, b) == True{} : Bool}
  {Nat.is_le(x, a) == True{} : Bool}

def le_eq_r(x, a, b, e, h):
  %Equal.sym(Nat, a, b, e) : {Nat.is_le(x, _) == True{} : Bool}
  h

law le_eq_l:
  for -a: Nat
  for -b: Nat
  for -y: Nat
  for e: {a == b : Nat}
  for h: {Nat.is_le(b, y) == True{} : Bool}
  {Nat.is_le(a, y) == True{} : Bool}

def le_eq_l(a, b, y, e, h):
  %Equal.sym(Nat, a, b, e) : {Nat.is_le(_, y) == True{} : Bool}
  h

law qadd_l:
  for a: B.Q
  for -b: B.Q
  for h: Finq(B.qadd(a, b))
  Finq(a)

def qadd_l(a, b, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{i}:
      Unit{}
    case B.Tm{i, e}:
      Unit{}

law qadd_r:
  for a: B.Q
  for b: B.Q
  for h: Finq(B.qadd(a, b))
  Finq(b)

def qadd_r(a, b, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{i}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          Unit{}
        case B.Tm{j, f}:
          Unit{}
    case B.Tm{i, e}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          Unit{}
        case B.Tm{j, f}:
          Unit{}

law qmax_l:
  for a: B.Q
  for -b: B.Q
  for h: Finq(B.qmax(a, b))
  Finq(a)

def qmax_l(a, b, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{i}:
      Unit{}
    case B.Tm{i, e}:
      Unit{}

law qmax_r:
  for a: B.Q
  for b: B.Q
  for h: Finq(B.qmax(a, b))
  Finq(b)

def qmax_r(a, b, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{i}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          Unit{}
        case B.Tm{j, f}:
          Unit{}
    case B.Tm{i, e}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          Unit{}
        case B.Tm{j, f}:
          Unit{}

law qmul_l:
  for a: B.Q
  for -b: B.Q
  for h: Finq(B.qmul(a, b))
  Finq(a)

def qmul_l(a, b, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{i}:
      Unit{}
    case B.Tm{i, e}:
      Unit{}

law qmul_r:
  for a: B.Q
  for b: B.Q
  for h: Finq(B.qmul(a, b))
  Finq(b)

def qmul_r(a, b, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{i}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          Unit{}
        case B.Tm{j, f}:
          Unit{}
    case B.Tm{i, e}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          Unit{}
        case B.Tm{j, f}:
          Unit{}

law qsub_l:
  for a: B.Q
  for -b: B.Q
  for h: Finq(B.qsub(a, b))
  Finq(a)

def qsub_l(a, b, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{i}:
      Unit{}
    case B.Tm{i, e}:
      Unit{}

law qsub_r:
  for a: B.Q
  for b: B.Q
  for h: Finq(B.qsub(a, b))
  Finq(b)

def qsub_r(a, b, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{i}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          Unit{}
        case B.Tm{j, f}:
          Unit{}
    case B.Tm{i, e}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          Unit{}
        case B.Tm{j, f}:
          Unit{}

law qpick_l:
  for -c: S.T
  for a: B.Q
  for -b: B.Q
  for h: Finq(B.qpick(c, a, b))
  Finq(a)

def qpick_l(c, a, b, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{i}:
      Unit{}
    case B.Tm{i, e}:
      Unit{}

law qpick_r:
  for -c: S.T
  for a: B.Q
  for b: B.Q
  for h: Finq(B.qpick(c, a, b))
  Finq(b)

def qpick_r(c, a, b, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{i}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          Unit{}
        case B.Tm{j, f}:
          Unit{}
    case B.Tm{i, e}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          Unit{}
        case B.Tm{j, f}:
          Unit{}

law qadd_f:
  for a: B.Q
  for b: B.Q
  for fa: Finq(a)
  for fb: Finq(b)
  Finq(B.qadd(a, b))

def qadd_f(a, b, fa, fb):
  match a:
    case B.Inf{}:
      match fa:
    case B.Kc{i}:
      match b:
        case B.Inf{}:
          match fb:
        case B.Kc{j}:
          Unit{}
        case B.Tm{j, f}:
          Unit{}
    case B.Tm{i, e}:
      match b:
        case B.Inf{}:
          match fb:
        case B.Kc{j}:
          Unit{}
        case B.Tm{j, f}:
          Unit{}

law qadd_v:
  for a: B.Q
  for b: B.Q
  for +r: S.D
  for h: Finq(B.qadd(a, b))
  {qv(B.qadd(a, b), r) == Nat.add(qv(a, r), qv(b, r)) : Nat}

def qadd_v(a, b, r, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{+i}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          {==}
        case B.Tm{+j, +f}:
          add_assoc(i, j, S.num(S.mean(f, r)))
    case B.Tm{+i, +e}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{+j}:
          add_swap_r(i, j, S.num(S.mean(e, r)))
        case B.Tm{+j, +f}:
          %Equal.sym(Nat, S.num(S.mean(B.on(S.Add{}, e, f), r)), Nat.add(S.num(S.mean(e, r)), S.num(S.mean(f, r))), on_add_v(e, f, r)) : {Nat.add(Nat.add(i, j), _) == Nat.add(Nat.add(i, S.num(S.mean(e, r))), Nat.add(j, S.num(S.mean(f, r)))) : Nat}
          add_shuffle(i, j, S.num(S.mean(e, r)), S.num(S.mean(f, r)))

law qmaxk_v:
  for le: Bool
  for +i: Nat
  for +j: Nat
  for +f: S.T
  for +r: S.D
  for el: {Nat.is_le(i, j) == le : Bool}
  {qv(B.qmaxk(le, i, j, f), r) == Nat.max(i, Nat.add(j, S.num(S.mean(f, r)))) : Nat}

def qmaxk_v(le, i, j, f, r, el):
  match le:
    case True{}:
      Equal.sym(Nat, Nat.max(i, Nat.add(j, S.num(S.mean(f, r)))), Nat.add(j, S.num(S.mean(f, r))), max_le(i, Nat.add(j, S.num(S.mean(f, r))), le_trans(i, j, Nat.add(j, S.num(S.mean(f, r))), el, le_add_l(j, S.num(S.mean(f, r))))))
    case False{}:
      %addt_v(j, f, r) : {S.num(S.mean(B.maxt(S.Lit{i}, B.addt(j, f)), r)) == Nat.max(i, _) : Nat}
      %num_nat(i) : {S.num(S.mean(B.maxt(S.Lit{i}, B.addt(j, f)), r)) == Nat.max(_, S.num(S.mean(B.addt(j, f), r))) : Nat}
      maxt_v(S.Lit{i}, B.addt(j, f), r)

law qmax_v:
  for a: B.Q
  for b: B.Q
  for +r: S.D
  for h: Finq(B.qmax(a, b))
  {qv(B.qmax(a, b), r) == Nat.max(qv(a, r), qv(b, r)) : Nat}

def qmax_v(a, b, r, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{+i}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          {==}
        case B.Tm{+j, +f}:
          qmaxk_v(Nat.is_le(i, j), i, j, f, r, {==})
    case B.Tm{+i, +e}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{+j}:
          %max_comm(j, Nat.add(i, S.num(S.mean(e, r)))) : {qv(B.qmaxk(Nat.is_le(j, i), j, i, e), r) == _ : Nat}
          qmaxk_v(Nat.is_le(j, i), j, i, e, r, {==})
        case B.Tm{+j, +f}:
          %addt_v(i, e, r) : {S.num(S.mean(B.maxt(B.addt(i, e), B.addt(j, f)), r)) == Nat.max(_, Nat.add(j, S.num(S.mean(f, r)))) : Nat}
          %addt_v(j, f, r) : {S.num(S.mean(B.maxt(B.addt(i, e), B.addt(j, f)), r)) == Nat.max(S.num(S.mean(B.addt(i, e), r)), _) : Nat}
          maxt_v(B.addt(i, e), B.addt(j, f), r)

law qmul_v:
  for a: B.Q
  for b: B.Q
  for +r: S.D
  for h: Finq(B.qmul(a, b))
  {qv(B.qmul(a, b), r) == Nat.mul(qv(a, r), qv(b, r)) : Nat}

def qmul_v(a, b, r, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{+i}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          {==}
        case B.Tm{+j, +f}:
          %addt_v(j, f, r) : {S.num(S.mean(B.on(S.Mul{}, S.Lit{i}, B.addt(j, f)), r)) == Nat.mul(i, _) : Nat}
          %num_nat(i) : {S.num(S.mean(B.on(S.Mul{}, S.Lit{i}, B.addt(j, f)), r)) == Nat.mul(_, S.num(S.mean(B.addt(j, f), r))) : Nat}
          on_mul_v(S.Lit{i}, B.addt(j, f), r)
    case B.Tm{+i, +e}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{+j}:
          %addt_v(i, e, r) : {S.num(S.mean(B.on(S.Mul{}, B.addt(i, e), S.Lit{j}), r)) == Nat.mul(_, j) : Nat}
          %num_nat(j) : {S.num(S.mean(B.on(S.Mul{}, B.addt(i, e), S.Lit{j}), r)) == Nat.mul(S.num(S.mean(B.addt(i, e), r)), _) : Nat}
          on_mul_v(B.addt(i, e), S.Lit{j}, r)
        case B.Tm{+j, +f}:
          %addt_v(i, e, r) : {S.num(S.mean(B.on(S.Mul{}, B.addt(i, e), B.addt(j, f)), r)) == Nat.mul(_, Nat.add(j, S.num(S.mean(f, r)))) : Nat}
          %addt_v(j, f, r) : {S.num(S.mean(B.on(S.Mul{}, B.addt(i, e), B.addt(j, f)), r)) == Nat.mul(S.num(S.mean(B.addt(i, e), r)), _) : Nat}
          on_mul_v(B.addt(i, e), B.addt(j, f), r)

law qsubk_v:
  for le: Bool
  for +i: Nat
  for +j: Nat
  for +f: S.T
  for +r: S.D
  for el: {Nat.is_le(i, j) == le : Bool}
  {qv(B.qsubk(le, i, j, f), r) == Nat.sub(i, Nat.add(j, S.num(S.mean(f, r)))) : Nat}

def qsubk_v(le, i, j, f, r, el):
  match le:
    case True{}:
      Equal.sym(Nat, Nat.sub(i, Nat.add(j, S.num(S.mean(f, r)))), 0n, sub_le0(i, Nat.add(j, S.num(S.mean(f, r))), le_trans(i, j, Nat.add(j, S.num(S.mean(f, r))), el, le_add_l(j, S.num(S.mean(f, r))))))
    case False{}:
      %addt_v(j, f, r) : {S.num(S.mean(B.on(S.Sub{}, S.Lit{i}, B.addt(j, f)), r)) == Nat.sub(i, _) : Nat}
      %num_nat(i) : {S.num(S.mean(B.on(S.Sub{}, S.Lit{i}, B.addt(j, f)), r)) == Nat.sub(_, S.num(S.mean(B.addt(j, f), r))) : Nat}
      on_sub_v(S.Lit{i}, B.addt(j, f), r)

law qsubt_v:
  for le: Bool
  for +i: Nat
  for +e: S.T
  for +j: Nat
  for +r: S.D
  for el: {Nat.is_le(j, i) == le : Bool}
  {qv(B.qsubt(le, i, e, j), r) == Nat.sub(Nat.add(i, S.num(S.mean(e, r))), j) : Nat}

def qsubt_v(le, i, e, j, r, el):
  match le:
    case True{}:
      sub_add_le(i, j, S.num(S.mean(e, r)), el)
    case False{}:
      %addt_v(i, e, r) : {S.num(S.mean(B.on(S.Sub{}, B.addt(i, e), S.Lit{j}), r)) == Nat.sub(_, j) : Nat}
      %num_nat(j) : {S.num(S.mean(B.on(S.Sub{}, B.addt(i, e), S.Lit{j}), r)) == Nat.sub(S.num(S.mean(B.addt(i, e), r)), _) : Nat}
      on_sub_v(B.addt(i, e), S.Lit{j}, r)

law qsub_v:
  for a: B.Q
  for b: B.Q
  for +r: S.D
  for h: Finq(B.qsub(a, b))
  {qv(B.qsub(a, b), r) == Nat.sub(qv(a, r), qv(b, r)) : Nat}

def qsub_v(a, b, r, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{+i}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{j}:
          {==}
        case B.Tm{+j, +f}:
          qsubk_v(Nat.is_le(i, j), i, j, f, r, {==})
    case B.Tm{+i, +e}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{+j}:
          qsubt_v(Nat.is_le(j, i), i, e, j, r, {==})
        case B.Tm{+j, +f}:
          %addt_v(i, e, r) : {S.num(S.mean(B.on(S.Sub{}, B.addt(i, e), B.addt(j, f)), r)) == Nat.sub(_, Nat.add(j, S.num(S.mean(f, r)))) : Nat}
          %addt_v(j, f, r) : {S.num(S.mean(B.on(S.Sub{}, B.addt(i, e), B.addt(j, f)), r)) == Nat.sub(S.num(S.mean(B.addt(i, e), r)), _) : Nat}
          on_sub_v(B.addt(i, e), B.addt(j, f), r)

law qafter_f:
  for -p: S.T
  for q: B.Q
  for h: Finq(B.qafter(p, q))
  Finq(q)

def qafter_f(p, q, h):
  match q:
    case B.Inf{}:
      match h:
    case B.Kc{k}:
      Unit{}
    case B.Tm{k, e}:
      Unit{}

law qafter_v:
  for -p: S.T
  for q: B.Q
  for -r: S.D
  {qv(B.qafter(p, q), r) == qv(q, S.mean(p, r)) : Nat}

def qafter_v(p, q, r):
  match q:
    case B.Inf{}:
      {==}
    case B.Kc{k}:
      {==}
    case B.Tm{k, e}:
      {==}

law qafter_w:
  for -p: S.T
  for q: B.Q
  for -r: S.D
  {qv(q, S.mean(p, r)) == qv(B.qafter(p, q), r) : Nat}

def qafter_w(p, q, r):
  match q:
    case B.Inf{}:
      {==}
    case B.Kc{k}:
      {==}
    case B.Tm{k, e}:
      {==}

law qpickk_v:
  for eq: Bool
  for +c: S.T
  for +i: Nat
  for +j: Nat
  for +r: S.D
  for ee: {Nat.is_eq(i, j) == eq : Bool}
  {qv(B.qpickk(eq, c, i, j), r) == S.pick(Nat, S.mean(c, r), i, j) : Nat}

def qpickk_v(eq, c, i, j, r, ee):
  match eq:
    case True{}:
      %eq_ok(i, j, ee) : {i == S.pick(Nat, S.mean(c, r), i, _) : Nat}
      Equal.sym(Nat, S.pick(Nat, S.mean(c, r), i, i), i, pick_same(S.mean(c, r), i))
    case False{}:
      pick_v(S.mean(c, r), S.nat(i), S.nat(j), i, j, num_nat(i), num_nat(j))

law qpick_v:
  for +c: S.T
  for a: B.Q
  for b: B.Q
  for +r: S.D
  for h: Finq(B.qpick(c, a, b))
  {qv(B.qpick(c, a, b), r) == S.pick(Nat, S.mean(c, r), qv(a, r), qv(b, r)) : Nat}

def qpick_v(c, a, b, r, h):
  match a:
    case B.Inf{}:
      match h:
    case B.Kc{+i}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{+j}:
          qpickk_v(Nat.is_eq(i, j), c, i, j, r, {==})
        case B.Tm{+j, +f}:
          pick_v(S.mean(c, r), S.nat(i), S.mean(B.addt(j, f), r), i, Nat.add(j, S.num(S.mean(f, r))), num_nat(i), addt_v(j, f, r))
    case B.Tm{+i, +e}:
      match b:
        case B.Inf{}:
          match h:
        case B.Kc{+j}:
          pick_v(S.mean(c, r), S.mean(B.addt(i, e), r), S.nat(j), Nat.add(i, S.num(S.mean(e, r))), j, addt_v(i, e, r), num_nat(j))
        case B.Tm{+j, +f}:
          pick_v(S.mean(c, r), S.mean(B.addt(i, e), r), S.mean(B.addt(j, f), r), Nat.add(i, S.num(S.mean(e, r))), Nat.add(j, S.num(S.mean(f, r))), addt_v(i, e, r), addt_v(j, f, r))

# The term of a cost answers the cost.
law tm_qv:
  for q: B.Q
  for +r: S.D
  for h: Finq(q)
  {S.num(S.mean(B.tm(q), r)) == qv(q, r) : Nat}

def tm_qv(q, r, h):
  match q:
    case B.Inf{}:
      match h:
    case B.Kc{+k}:
      num_nat(k)
    case B.Tm{+k, +e}:
      addt_v(k, e, r)

# The term of a size answers the size, for the cells and the nodes of the
# datum.
law te_v:
  for e: B.E
  for +r: S.D
  {S.num(S.mean(B.te(e), r)) == ev(e, S.cells(r), S.nodes(r)) : Nat}

def te_v(e, r):
  match e:
    case B.EK{+k}:
      num_nat(k)
    case B.EC{}:
      num_nat(S.cells(r))
    case B.EM{}:
      num_nat(S.nodes(r))
    case B.EMax{+a, +b}:
      %te_v(a, r) : {S.num(S.mean(B.maxt(B.te(a), B.te(b)), r)) == Nat.max(_, ev(b, S.cells(r), S.nodes(r))) : Nat}
      %te_v(b, r) : {S.num(S.mean(B.maxt(B.te(a), B.te(b)), r)) == Nat.max(S.num(S.mean(B.te(a), r)), _) : Nat}
      maxt_v(B.te(a), B.te(b), r)
    case B.EAdd{+a, +b}:
      %te_v(a, r) : {S.num(S.mean(B.on(S.Add{}, B.te(a), B.te(b)), r)) == Nat.add(_, ev(b, S.cells(r), S.nodes(r))) : Nat}
      %te_v(b, r) : {S.num(S.mean(B.on(S.Add{}, B.te(a), B.te(b)), r)) == Nat.add(S.num(S.mean(B.te(a), r)), _) : Nat}
      on_add_v(B.te(a), B.te(b), r)
    case B.EMul{+a, +b}:
      %te_v(a, r) : {S.num(S.mean(B.on(S.Mul{}, B.te(a), B.te(b)), r)) == Nat.mul(_, ev(b, S.cells(r), S.nodes(r))) : Nat}
      %te_v(b, r) : {S.num(S.mean(B.on(S.Mul{}, B.te(a), B.te(b)), r)) == Nat.mul(S.num(S.mean(B.te(a), r)), _) : Nat}
      on_mul_v(B.te(a), B.te(b), r)

law qe_v:
  for e: B.E
  for +r: S.D
  {qv(B.qe(e), r) == ev(e, S.cells(r), S.nodes(r)) : Nat}

def qe_v(e, r):
  match e:
    case B.EK{k}:
      {==}
    case B.EC{}:
      num_nat(S.cells(r))
    case B.EM{}:
      num_nat(S.nodes(r))
    case B.EMax{+a, +b}:
      te_v(B.EMax{a, b}, r)
    case B.EAdd{+a, +b}:
      te_v(B.EAdd{a, b}, r)
    case B.EMul{+a, +b}:
      te_v(B.EMul{a, b}, r)

# What is no more than a size is no more than its cost.
law qb_le:
  for b: B.Bd
  for -x: Nat
  for +r: S.D
  for h: Bnd(x, b, S.cells(r), S.nodes(r))
  for f: Finq(B.qb(b))
  {Nat.is_le(x, qv(B.qb(b), r)) == True{} : Bool}

def qb_le(b, x, r, h, f):
  match b:
    case B.Top{}:
      match f:
    case B.Fin{+e}:
      le_eq_r(x, qv(B.qe(e), r), ev(e, S.cells(r), S.nodes(r)), qe_v(e, r), h)

law qadd_le:
  for +a: B.Q
  for +b: B.Q
  for x: Nat
  for +y: Nat
  for +r: S.D
  for f: Finq(B.qadd(a, b))
  for ha: {Nat.is_le(x, qv(a, r)) == True{} : Bool}
  for hb: {Nat.is_le(y, qv(b, r)) == True{} : Bool}
  {Nat.is_le(Nat.add(x, y), qv(B.qadd(a, b), r)) == True{} : Bool}

def qadd_le(a, b, x, y, r, f, ha, hb):
  le_eq_r(Nat.add(x, y), qv(B.qadd(a, b), r), Nat.add(qv(a, r), qv(b, r)), qadd_v(a, b, r, f), le_add(x, qv(a, r), y, qv(b, r), ha, hb))

# The run on shapes is sound
# --------------------------

def rt(rr: B.R) -> B.Q:
  match rr:
    case B.R{t, m, g, o}:
      t

def rm(rr: B.R) -> B.Q:
  match rr:
    case B.R{t, m, g, o}:
      m

def rg(rr: B.R) -> B.Q:
  match rr:
    case B.R{t, m, g, o}:
      g

# All three costs are known.
def F3(rr: B.R) -> Data:
  match rr:
    case B.R{t, m, g, o}:
      And<Finq(t), And<Finq(m), Finq(g)>>

# What a state says of the datum d a term runs on, r being the datum the
# costs are asked of.
def Pre(st: B.St, +r: S.D, +d: S.D) -> Data:
  match st:
    case B.Ex{s}:
      And<{r == d : S.D}, In(s, 0n, 0n, d)>
    case B.Ab{a}:
      In(a, S.cells(r), S.nodes(r), d)

# What an answer's shape says of the answer v.
def PostV(o: B.Out, +r: S.D, +d: S.D, +v: S.D) -> Data:
  match o:
    case B.OFlat{s}:
      And<{r == d : S.D}, In(s, 0n, 0n, v)>
    case B.OAbs{a}:
      In(a, S.cells(r), S.nodes(r), v)

# What the run on shapes says holds: the steps x, the made cells y, the
# peak z and the answer v are within it.
def SR(rr: B.R, x: Nat, y: Nat, z: Nat, +r: S.D, +d: S.D, +v: S.D) -> Data:
  match rr:
    case B.R{t, +m, g, o}:
      And<{Nat.is_le(x, qv(t, r)) == True{} : Bool}, And<{Nat.is_le(y, qv(m, r)) == True{} : Bool}, And<{Nat.is_le(z, Nat.add(qv(m, r), qv(g, r))) == True{} : Bool}, PostV(o, r, d, v)>>>

law sr_t:
  for rr: B.R
  for -x: Nat
  for -y: Nat
  for -z: Nat
  for -r: S.D
  for -d: S.D
  for -v: S.D
  for s: SR(rr, x, y, z, r, d, v)
  {Nat.is_le(x, qv(rt(rr), r)) == True{} : Bool}

def sr_t(rr, x, y, z, r, d, v, s):
  match rr:
    case B.R{t, m, g, o}:
      match s:
        case Conj{a, s2}:
          a

law sr_m:
  for rr: B.R
  for -x: Nat
  for -y: Nat
  for -z: Nat
  for -r: S.D
  for -d: S.D
  for -v: S.D
  for s: SR(rr, x, y, z, r, d, v)
  {Nat.is_le(y, qv(rm(rr), r)) == True{} : Bool}

def sr_m(rr, x, y, z, r, d, v, s):
  match rr:
    case B.R{t, m, g, o}:
      match s:
        case Conj{a, s2}:
          match s2:
            case Conj{b, s3}:
              b

law sr_z:
  for rr: B.R
  for -x: Nat
  for -y: Nat
  for -z: Nat
  for -r: S.D
  for -d: S.D
  for -v: S.D
  for s: SR(rr, x, y, z, r, d, v)
  {Nat.is_le(z, Nat.add(qv(rm(rr), r), qv(rg(rr), r))) == True{} : Bool}

def sr_z(rr, x, y, z, r, d, v, s):
  match rr:
    case B.R{t, m, g, o}:
      match s:
        case Conj{a, s2}:
          match s2:
            case Conj{b, s3}:
              match s3:
                case Conj{c, p}:
                  c

law sr_p:
  for rr: B.R
  for -x: Nat
  for -y: Nat
  for -z: Nat
  for -r: S.D
  for -d: S.D
  for -v: S.D
  for s: SR(rr, x, y, z, r, d, v)
  PostV(B.ro(rr), r, d, v)

def sr_p(rr, x, y, z, r, d, v, s):
  match rr:
    case B.R{t, m, g, o}:
      match s:
        case Conj{a, s2}:
          match s2:
            case Conj{b, s3}:
              match s3:
                case Conj{c, p}:
                  p

law sr_tr:
  for -rr: B.R
  for -x: Nat
  for -y: Nat
  for -z: Nat
  for -r: S.D
  for -r2: S.D
  for -d: S.D
  for -v: S.D
  for e: {r == r2 : S.D}
  for s: SR(rr, x, y, z, r, d, v)
  SR(rr, x, y, z, r2, d, v)

def sr_tr(rr, x, y, z, r, r2, d, v, e, s):
  %e : SR(rr, x, y, z, _, d, v)
  s

# The sizes a state's shape is said in.
def ec(st: B.St, +r: S.D) -> Nat:
  match st:
    case B.Ex{s}:
      0n
    case B.Ab{a}:
      S.cells(r)

def em(st: B.St, +r: S.D) -> Nat:
  match st:
    case B.Ex{s}:
      0n
    case B.Ab{a}:
      S.nodes(r)

law pre_in:
  for st: B.St
  for -r: S.D
  for -d: S.D
  for pre: Pre(st, r, d)
  In(B.shof(st), ec(st, r), em(st, r), d)

def pre_in(st, r, d, pre):
  match st:
    case B.Ex{s}:
      match pre:
        case Conj{e, h}:
          h
    case B.Ab{a}:
      pre

law wrap_ok:
  for st: B.St
  for -a: B.Sh
  for -r: S.D
  for -d: S.D
  for -v: S.D
  for pre: Pre(st, r, d)
  for h: In(a, ec(st, r), em(st, r), v)
  PostV(B.wrap(st, a), r, d, v)

def wrap_ok(st, a, r, d, v, pre, h):
  match st:
    case B.Ex{s}:
      match pre:
        case Conj{e, hs}:
          Conj{e, h}
    case B.Ab{b}:
      h

law leaf_s:
  for st: B.St
  for -a: B.Sh
  for +m: Nat
  for -r: S.D
  for -d: S.D
  for -v: S.D
  for pre: Pre(st, r, d)
  for h: In(a, ec(st, r), em(st, r), v)
  SR(B.R{B.Kc{1n}, B.Kc{m}, B.Kc{0n}, B.wrap(st, a)}, 1n, m, m, r, d, v)

def leaf_s(st, a, m, r, d, v, pre, h):
  Conj{{==}, Conj{le_refl(m), Conj{le_add_l(m, 0n), wrap_ok(st, a, r, d, v, pre, h)}}}

law sh_ok:
  for o: B.Out
  for +r: S.D
  for -d: S.D
  for +v: S.D
  for h: PostV(o, r, d, v)
  In(B.sh(o), S.cells(r), S.nodes(r), v)

def sh_ok(o, r, d, v, h):
  match o:
    case B.OFlat{s}:
      match h:
        case Conj{e, hs}:
          reb_ok(s, B.Top{}, B.Top{}, 0n, 0n, S.cells(r), S.nodes(r), v, hs, Unit{}, Unit{})
    case B.OAbs{a}:
      h

law sr_v:
  for +rr: B.R
  for -x: Nat
  for -y: Nat
  for -z: Nat
  for +r: S.D
  for -d: S.D
  for +v: S.D
  for s: SR(rr, x, y, z, r, d, v)
  In(B.sh(B.ro(rr)), S.cells(r), S.nodes(r), v)

def sr_v(rr, x, y, z, r, d, v, s):
  sh_ok(B.ro(rr), r, d, v, sr_p(rr, x, y, z, r, d, v, s))

# Arithmetic for the peaks
law le_r2:
  for -z: Nat
  for -a: Nat
  for -b: Nat
  for -a2: Nat
  for -b2: Nat
  for ea: {a == a2 : Nat}
  for eb: {b == b2 : Nat}
  for h: {Nat.is_le(z, Nat.add(a2, b2)) == True{} : Bool}
  {Nat.is_le(z, Nat.add(a, b)) == True{} : Bool}

def le_r2(z, a, b, a2, b2, ea, eb, h):
  %Equal.sym(Nat, a, a2, ea) : {Nat.is_le(z, Nat.add(_, b)) == True{} : Bool}
  %Equal.sym(Nat, b, b2, eb) : {Nat.is_le(z, Nat.add(a2, _)) == True{} : Bool}
  h

law both_arith:
  for +z1: Nat
  for +z2: Nat
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +e: Nat
  for h1: {Nat.is_le(z1, Nat.add(a, c)) == True{} : Bool}
  for h2: {Nat.is_le(z2, Nat.add(b, e)) == True{} : Bool}
  {Nat.is_le(1n+Nat.add(z1, z2), Nat.add(1n+Nat.add(a, b), Nat.add(c, e))) == True{} : Bool}

def both_arith(z1, z2, a, b, c, e, h1, h2):
  le_eq_r(Nat.add(z1, z2), Nat.add(Nat.add(a, b), Nat.add(c, e)), Nat.add(Nat.add(a, c), Nat.add(b, e)), add_shuffle(a, b, c, e), le_add(z1, Nat.add(a, c), z2, Nat.add(b, e), h1, h2))

law gap_le:
  for +g: Nat
  for +n: Nat
  {Nat.is_le(g, Nat.add(n, Nat.sub(g, n))) == True{} : Bool}

def gap_le(g, n):
  le_eq_r(g, Nat.add(n, Nat.sub(g, n)), Nat.add(Nat.sub(g, n), n), add_comm(n, Nat.sub(g, n)), le_eq_r(g, Nat.add(Nat.sub(g, n), n), Nat.max(g, n), sub_add_max(g, n), le_max_l(g, n)))

law then_arith:
  for +z1: Nat
  for +y1: Nat
  for +z2: Nat
  for +a: Nat
  for +n: Nat
  for +g: Nat
  for +g2: Nat
  for h1: {Nat.is_le(z1, Nat.add(a, g)) == True{} : Bool}
  for h2: {Nat.is_le(y1, a) == True{} : Bool}
  for h3: {Nat.is_le(z2, Nat.add(n, g2)) == True{} : Bool}
  {Nat.is_le(Nat.max(z1, Nat.add(y1, z2)), Nat.add(Nat.add(a, n), Nat.max(Nat.sub(g, n), g2))) == True{} : Bool}

def then_arith(z1, y1, z2, a, n, g, g2, h1, h2, h3):
  max_lub(z1, Nat.add(y1, z2), Nat.add(Nat.add(a, n), Nat.max(Nat.sub(g, n), g2)), le_trans(z1, Nat.add(a, g), Nat.add(Nat.add(a, n), Nat.max(Nat.sub(g, n), g2)), h1, le_trans(Nat.add(a, g), Nat.add(Nat.add(a, n), Nat.sub(g, n)), Nat.add(Nat.add(a, n), Nat.max(Nat.sub(g, n), g2)), le_eq_r(Nat.add(a, g), Nat.add(Nat.add(a, n), Nat.sub(g, n)), Nat.add(a, Nat.add(n, Nat.sub(g, n))), add_assoc(a, n, Nat.sub(g, n)), le_add(a, a, g, Nat.add(n, Nat.sub(g, n)), le_refl(a), gap_le(g, n))), le_add(Nat.add(a, n), Nat.add(a, n), Nat.sub(g, n), Nat.max(Nat.sub(g, n), g2), le_refl(Nat.add(a, n)), le_max_l(Nat.sub(g, n), g2)))), le_trans(Nat.add(y1, z2), Nat.add(Nat.add(a, n), g2), Nat.add(Nat.add(a, n), Nat.max(Nat.sub(g, n), g2)), le_eq_r(Nat.add(y1, z2), Nat.add(Nat.add(a, n), g2), Nat.add(a, Nat.add(n, g2)), add_assoc(a, n, g2), le_add(y1, a, z2, Nat.add(n, g2), h2, h3)), le_add(Nat.add(a, n), Nat.add(a, n), g2, Nat.max(Nat.sub(g, n), g2), le_refl(Nat.add(a, n)), le_max_r(Nat.sub(g, n), g2))))

law if_arith:
  for +zc: Nat
  for +zp: Nat
  for +mg: Nat
  for +mm: Nat
  for +gs: Nat
  for hc: {Nat.is_le(zc, mg) == True{} : Bool}
  for hp: {Nat.is_le(zp, Nat.add(mm, gs)) == True{} : Bool}
  {Nat.is_le(Nat.max(zc, zp), Nat.add(mm, Nat.max(Nat.sub(mg, mm), gs))) == True{} : Bool}

def if_arith(zc, zp, mg, mm, gs, hc, hp):
  max_lub(zc, zp, Nat.add(mm, Nat.max(Nat.sub(mg, mm), gs)), le_trans(zc, mg, Nat.add(mm, Nat.max(Nat.sub(mg, mm), gs)), hc, le_trans(mg, Nat.add(mm, Nat.sub(mg, mm)), Nat.add(mm, Nat.max(Nat.sub(mg, mm), gs)), gap_le(mg, mm), le_add(mm, mm, Nat.sub(mg, mm), Nat.max(Nat.sub(mg, mm), gs), le_refl(mm), le_max_l(Nat.sub(mg, mm), gs)))), le_trans(zp, Nat.add(mm, gs), Nat.add(mm, Nat.max(Nat.sub(mg, mm), gs)), hp, le_add(mm, mm, gs, Nat.max(Nat.sub(mg, mm), gs), le_refl(mm), le_max_r(Nat.sub(mg, mm), gs))))

law pick_mono:
  for mm: S.D
  for -x: Nat
  for -y: Nat
  for -a: Nat
  for -b: Nat
  for ha: {Nat.is_le(x, a) == True{} : Bool}
  for hb: {Nat.is_le(y, b) == True{} : Bool}
  {Nat.is_le(S.pick(Nat, mm, x, y), S.pick(Nat, mm, a, b)) == True{} : Bool}

def pick_mono(mm, x, y, a, b, ha, hb):
  match mm:
    case S.Atom{}:
      hb
    case S.Pair{u, w}:
      ha

law pick_max:
  for mm: S.D
  for +x: Nat
  for +y: Nat
  for +a: Nat
  for +b: Nat
  for ha: {Nat.is_le(x, a) == True{} : Bool}
  for hb: {Nat.is_le(y, b) == True{} : Bool}
  {Nat.is_le(S.pick(Nat, mm, x, y), Nat.max(a, b)) == True{} : Bool}

def pick_max(mm, x, y, a, b, ha, hb):
  match mm:
    case S.Atom{}:
      le_trans(y, b, Nat.max(a, b), hb, le_max_r(a, b))
    case S.Pair{u, w}:
      le_trans(x, a, Nat.max(a, b), ha, le_max_l(a, b))

law pick_add:
  for mm: S.D
  for -z1: Nat
  for -z2: Nat
  for -a1: Nat
  for -a2: Nat
  for -b1: Nat
  for -b2: Nat
  for h1: {Nat.is_le(z1, Nat.add(a1, b1)) == True{} : Bool}
  for h2: {Nat.is_le(z2, Nat.add(a2, b2)) == True{} : Bool}
  {Nat.is_le(S.pick(Nat, mm, z1, z2), Nat.add(S.pick(Nat, mm, a1, a2), S.pick(Nat, mm, b1, b2))) == True{} : Bool}

def pick_add(mm, z1, z2, a1, a2, b1, b2, h1, h2):
  match mm:
    case S.Atom{}:
      h2
    case S.Pair{u, w}:
      h1

law pick_max2:
  for mm: S.D
  for +z1: Nat
  for +z2: Nat
  for +a1: Nat
  for +a2: Nat
  for +b1: Nat
  for +b2: Nat
  for h1: {Nat.is_le(z1, Nat.add(a1, b1)) == True{} : Bool}
  for h2: {Nat.is_le(z2, Nat.add(a2, b2)) == True{} : Bool}
  {Nat.is_le(S.pick(Nat, mm, z1, z2), Nat.add(Nat.max(a1, a2), Nat.max(b1, b2))) == True{} : Bool}

def pick_max2(mm, z1, z2, a1, a2, b1, b2, h1, h2):
  match mm:
    case S.Atom{}:
      le_trans(z2, Nat.add(a2, b2), Nat.add(Nat.max(a1, a2), Nat.max(b1, b2)), h2, le_add(a2, Nat.max(a1, a2), b2, Nat.max(b1, b2), le_max_r(a1, a2), le_max_r(b1, b2)))
    case S.Pair{u, w}:
      le_trans(z1, Nat.add(a1, b1), Nat.add(Nat.max(a1, a2), Nat.max(b1, b2)), h1, le_add(a1, Nat.max(a1, a2), b1, Nat.max(b1, b2), le_max_l(a1, a2), le_max_l(b1, b2)))

law q1_v:
  for +a: B.Q
  for +b: B.Q
  for +r: S.D
  for +f: Finq(B.qadd(B.Kc{1n}, B.qadd(a, b)))
  {qv(B.qadd(B.Kc{1n}, B.qadd(a, b)), r) == 1n+Nat.add(qv(a, r), qv(b, r)) : Nat}

def q1_v(a, b, r, f):
  %qadd_v(a, b, r, qadd_r(B.Kc{1n}, B.qadd(a, b), f)) : {qv(B.qadd(B.Kc{1n}, B.qadd(a, b)), r) == 1n+_ : Nat}
  qadd_v(B.Kc{1n}, B.qadd(a, b), r, f)

# Both
law oboth_ok:
  for o1: B.Out
  for +o2: B.Out
  for +r: S.D
  for -d: S.D
  for +v1: S.D
  for +v2: S.D
  for h1: PostV(o1, r, d, v1)
  for h2: PostV(o2, r, d, v2)
  PostV(B.oboth(o1, o2), r, d, S.Pair{v1, v2})

def oboth_ok(o1, o2, r, d, v1, v2, h1, h2):
  match o1:
    case B.OFlat{+x}:
      match o2:
        case B.OFlat{y}:
          match h1:
            case Conj{e, i1}:
              match h2:
                case Conj{e2, i2}:
                  Conj{e, pair_ok(x, y, 0n, 0n, v1, v2, i1, i2)}
        case B.OAbs{y}:
          match h1:
            case Conj{e, i1}:
              pair_ok(B.reb(x, B.Top{}, B.Top{}), y, S.cells(r), S.nodes(r), v1, v2, reb_ok(x, B.Top{}, B.Top{}, 0n, 0n, S.cells(r), S.nodes(r), v1, i1, Unit{}, Unit{}), h2)
    case B.OAbs{+x}:
      pair_ok(x, B.sh(o2), S.cells(r), S.nodes(r), v1, v2, h1, sh_ok(o2, r, d, v2, h2))

law rboth_f1:
  for rp: B.R
  for rq: B.R
  for f: F3(B.rboth(rp, rq))
  F3(rp)

def rboth_f1(rp, rq, f):
  match rp:
    case B.R{+t, +m, +g, o}:
      match rq:
        case B.R{+t2, +m2, +g2, o2}:
          match f:
            case Conj{ft, f2}:
              match f2:
                case Conj{fm, fg}:
                  Conj{qadd_l(t, t2, qadd_r(B.Kc{1n}, B.qadd(t, t2), ft)), Conj{qadd_l(m, m2, qadd_r(B.Kc{1n}, B.qadd(m, m2), fm)), qadd_l(g, g2, fg)}}

law rboth_f2:
  for rp: B.R
  for rq: B.R
  for f: F3(B.rboth(rp, rq))
  F3(rq)

def rboth_f2(rp, rq, f):
  match rp:
    case B.R{+t, +m, +g, o}:
      match rq:
        case B.R{+t2, +m2, +g2, o2}:
          match f:
            case Conj{ft, f2}:
              match f2:
                case Conj{fm, fg}:
                  Conj{qadd_r(t, t2, qadd_r(B.Kc{1n}, B.qadd(t, t2), ft)), Conj{qadd_r(m, m2, qadd_r(B.Kc{1n}, B.qadd(m, m2), fm)), qadd_r(g, g2, fg)}}

law rboth_s:
  for rp: B.R
  for rq: B.R
  for +x1: Nat
  for +y1: Nat
  for +z1: Nat
  for +x2: Nat
  for +y2: Nat
  for +z2: Nat
  for +r: S.D
  for -d: S.D
  for +v1: S.D
  for +v2: S.D
  for f: F3(B.rboth(rp, rq))
  for +sp: SR(rp, x1, y1, z1, r, d, v1)
  for +sq: SR(rq, x2, y2, z2, r, d, v2)
  SR(B.rboth(rp, rq), 1n+Nat.add(x1, x2), 1n+Nat.add(y1, y2), 1n+Nat.add(z1, z2), r, d, S.Pair{v1, v2})

def rboth_s(rp, rq, x1, y1, z1, x2, y2, z2, r, d, v1, v2, f, sp, sq):
  match rp:
    case B.R{+t, +m, +g, +o}:
      match rq:
        case B.R{+t2, +m2, +g2, +o2}:
          match f:
            case Conj{+ft, f2}:
              match f2:
                case Conj{+fm, +fg}:
                  Conj{qadd_le(B.Kc{1n}, B.qadd(t, t2), 1n, Nat.add(x1, x2), r, ft, {==}, qadd_le(t, t2, x1, x2, r, qadd_r(B.Kc{1n}, B.qadd(t, t2), ft), sr_t(B.R{t, m, g, o}, x1, y1, z1, r, d, v1, sp), sr_t(B.R{t2, m2, g2, o2}, x2, y2, z2, r, d, v2, sq))), Conj{qadd_le(B.Kc{1n}, B.qadd(m, m2), 1n, Nat.add(y1, y2), r, fm, {==}, qadd_le(m, m2, y1, y2, r, qadd_r(B.Kc{1n}, B.qadd(m, m2), fm), sr_m(B.R{t, m, g, o}, x1, y1, z1, r, d, v1, sp), sr_m(B.R{t2, m2, g2, o2}, x2, y2, z2, r, d, v2, sq))), Conj{le_r2(1n+Nat.add(z1, z2), qv(B.qadd(B.Kc{1n}, B.qadd(m, m2)), r), qv(B.qadd(g, g2), r), 1n+Nat.add(qv(m, r), qv(m2, r)), Nat.add(qv(g, r), qv(g2, r)), q1_v(m, m2, r, fm), qadd_v(g, g2, r, fg), both_arith(z1, z2, qv(m, r), qv(m2, r), qv(g, r), qv(g2, r), sr_z(B.R{t, m, g, o}, x1, y1, z1, r, d, v1, sp), sr_z(B.R{t2, m2, g2, o2}, x2, y2, z2, r, d, v2, sq))), oboth_ok(o, o2, r, d, v1, v2, sr_p(B.R{t, m, g, o}, x1, y1, z1, r, d, v1, sp), sr_p(B.R{t2, m2, g2, o2}, x2, y2, z2, r, d, v2, sq))}}}

# Then
def nroot(o: B.Out, +p: S.T, +r: S.D, +d: S.D) -> S.D:
  match o:
    case B.OFlat{s}:
      S.mean(p, d)
    case B.OAbs{a}:
      r

law next_pre:
  for o: B.Out
  for -p: S.T
  for -r: S.D
  for -d: S.D
  for h: PostV(o, r, d, S.mean(p, d))
  Pre(B.next(o), nroot(o, p, r, d), S.mean(p, d))

def next_pre(o, p, r, d, h):
  match o:
    case B.OFlat{s}:
      match h:
        case Conj{e, hs}:
          Conj{{==}, hs}
    case B.OAbs{a}:
      h

law post_eq:
  for -s: B.Sh
  for -r: S.D
  for -d: S.D
  for -v: S.D
  for h: PostV(B.OFlat{s}, r, d, v)
  {r == d : S.D}

def post_eq(s, r, d, v, h):
  match h:
    case Conj{e, hs}:
      e

law othen_ok:
  for o: B.Out
  for +d: S.D
  for +d2: S.D
  for +v: S.D
  for h: PostV(o, d2, d2, v)
  PostV(B.othen(o), d, d, v)

def othen_ok(o, d, d2, v, h):
  match o:
    case B.OFlat{s}:
      match h:
        case Conj{e, hs}:
          Conj{{==}, hs}
    case B.OAbs{a}:
      reb_ok(a, B.Top{}, B.Top{}, S.cells(d2), S.nodes(d2), S.cells(d), S.nodes(d), v, h, Unit{}, Unit{})

law then_peak:
  for +m: B.Q
  for +n2: B.Q
  for +g: B.Q
  for +h2: B.Q
  for +z1: Nat
  for +y1: Nat
  for +z2: Nat
  for +r: S.D
  for fm: Finq(B.qadd(m, n2))
  for +fg: Finq(B.qmax(B.qsub(g, n2), h2))
  for c1: {Nat.is_le(z1, Nat.add(qv(m, r), qv(g, r))) == True{} : Bool}
  for b1: {Nat.is_le(y1, qv(m, r)) == True{} : Bool}
  for c2: {Nat.is_le(z2, Nat.add(qv(n2, r), qv(h2, r))) == True{} : Bool}
  {Nat.is_le(Nat.max(z1, Nat.add(y1, z2)), Nat.add(qv(B.qadd(m, n2), r), qv(B.qmax(B.qsub(g, n2), h2), r))) == True{} : Bool}

def then_peak(m, n2, g, h2, z1, y1, z2, r, fm, fg, c1, b1, c2):
  le_r2(Nat.max(z1, Nat.add(y1, z2)), qv(B.qadd(m, n2), r), qv(B.qmax(B.qsub(g, n2), h2), r), Nat.add(qv(m, r), qv(n2, r)), Nat.max(Nat.sub(qv(g, r), qv(n2, r)), qv(h2, r)), qadd_v(m, n2, r, fm), (%qsub_v(g, n2, r, qmax_l(B.qsub(g, n2), h2, fg)) : {qv(B.qmax(B.qsub(g, n2), h2), r) == Nat.max(_, qv(h2, r)) : Nat}; qmax_v(B.qsub(g, n2), h2, r, fg)), then_arith(z1, y1, z2, qv(m, r), qv(n2, r), qv(g, r), qv(h2, r), c1, b1, c2))

law rthen_f1:
  for +pt: S.T
  for rp: B.R
  for rq: B.R
  for f: F3(B.rthen(pt, rp, rq))
  F3(rp)

def rthen_f1(pt, rp, rq, f):
  match rp:
    case B.R{+t, +m, +g, o}:
      match o:
        case B.OFlat{s}:
          match rq:
            case B.R{+t2, +m2, +g2, o2}:
              match f:
                case Conj{ft, f2}:
                  match f2:
                    case Conj{fm, fg}:
                      Conj{qadd_l(t, B.qafter(pt, t2), qadd_r(B.Kc{1n}, B.qadd(t, B.qafter(pt, t2)), ft)), Conj{qadd_l(m, B.qafter(pt, m2), fm), qsub_l(g, B.qafter(pt, m2), qmax_l(B.qsub(g, B.qafter(pt, m2)), B.qafter(pt, g2), fg))}}
        case B.OAbs{s}:
          match rq:
            case B.R{+t2, +m2, +g2, o2}:
              match f:
                case Conj{ft, f2}:
                  match f2:
                    case Conj{fm, fg}:
                      Conj{qadd_l(t, t2, qadd_r(B.Kc{1n}, B.qadd(t, t2), ft)), Conj{qadd_l(m, m2, fm), qsub_l(g, m2, qmax_l(B.qsub(g, m2), g2, fg))}}

law rthen_f2:
  for +pt: S.T
  for rp: B.R
  for rq: B.R
  for f: F3(B.rthen(pt, rp, rq))
  F3(rq)

def rthen_f2(pt, rp, rq, f):
  match rp:
    case B.R{+t, +m, +g, o}:
      match o:
        case B.OFlat{s}:
          match rq:
            case B.R{+t2, +m2, +g2, o2}:
              match f:
                case Conj{ft, f2}:
                  match f2:
                    case Conj{fm, fg}:
                      Conj{qafter_f(pt, t2, qadd_r(t, B.qafter(pt, t2), qadd_r(B.Kc{1n}, B.qadd(t, B.qafter(pt, t2)), ft))), Conj{qafter_f(pt, m2, qadd_r(m, B.qafter(pt, m2), fm)), qafter_f(pt, g2, qmax_r(B.qsub(g, B.qafter(pt, m2)), B.qafter(pt, g2), fg))}}
        case B.OAbs{s}:
          match rq:
            case B.R{+t2, +m2, +g2, o2}:
              match f:
                case Conj{ft, f2}:
                  match f2:
                    case Conj{fm, fg}:
                      Conj{qadd_r(t, t2, qadd_r(B.Kc{1n}, B.qadd(t, t2), ft)), Conj{qadd_r(m, m2, fm), qmax_r(B.qsub(g, m2), g2, fg)}}

# Then, after a part with no loop: the costs are asked of d itself.
law rthen_fs:
  for +pt: S.T
  for +t: B.Q
  for +m: B.Q
  for +g: B.Q
  for +s: B.Sh
  for rq: B.R
  for +x1: Nat
  for +y1: Nat
  for +z1: Nat
  for +x2: Nat
  for +y2: Nat
  for +z2: Nat
  for +d: S.D
  for +v2: S.D
  for f: F3(B.rthen(pt, B.R{t, m, g, B.OFlat{s}}, rq))
  for +sp: SR(B.R{t, m, g, B.OFlat{s}}, x1, y1, z1, d, d, S.mean(pt, d))
  for +sq: SR(rq, x2, y2, z2, S.mean(pt, d), S.mean(pt, d), v2)
  SR(B.rthen(pt, B.R{t, m, g, B.OFlat{s}}, rq), 1n+Nat.add(x1, x2), Nat.add(y1, y2), Nat.max(z1, Nat.add(y1, z2)), d, d, v2)

def rthen_fs(pt, t, m, g, s, rq, x1, y1, z1, x2, y2, z2, d, v2, f, sp, sq):
  match rq:
    case B.R{+t2, +m2, +g2, +o2}:
      match f:
        case Conj{+ft, f2}:
          match f2:
            case Conj{+fm, +fg}:
              Conj{qadd_le(B.Kc{1n}, B.qadd(t, B.qafter(pt, t2)), 1n, Nat.add(x1, x2), d, ft, {==}, qadd_le(t, B.qafter(pt, t2), x1, x2, d, qadd_r(B.Kc{1n}, B.qadd(t, B.qafter(pt, t2)), ft), sr_t(B.R{t, m, g, B.OFlat{s}}, x1, y1, z1, d, d, S.mean(pt, d), sp), le_eq_r(x2, qv(B.qafter(pt, t2), d), qv(t2, S.mean(pt, d)), qafter_v(pt, t2, d), sr_t(B.R{t2, m2, g2, o2}, x2, y2, z2, S.mean(pt, d), S.mean(pt, d), v2, sq)))), Conj{qadd_le(m, B.qafter(pt, m2), y1, y2, d, fm, sr_m(B.R{t, m, g, B.OFlat{s}}, x1, y1, z1, d, d, S.mean(pt, d), sp), le_eq_r(y2, qv(B.qafter(pt, m2), d), qv(m2, S.mean(pt, d)), qafter_v(pt, m2, d), sr_m(B.R{t2, m2, g2, o2}, x2, y2, z2, S.mean(pt, d), S.mean(pt, d), v2, sq))), Conj{then_peak(m, B.qafter(pt, m2), g, B.qafter(pt, g2), z1, y1, z2, d, fm, fg, sr_z(B.R{t, m, g, B.OFlat{s}}, x1, y1, z1, d, d, S.mean(pt, d), sp), sr_m(B.R{t, m, g, B.OFlat{s}}, x1, y1, z1, d, d, S.mean(pt, d), sp), le_r2(z2, qv(B.qafter(pt, m2), d), qv(B.qafter(pt, g2), d), qv(m2, S.mean(pt, d)), qv(g2, S.mean(pt, d)), qafter_v(pt, m2, d), qafter_v(pt, g2, d), sr_z(B.R{t2, m2, g2, o2}, x2, y2, z2, S.mean(pt, d), S.mean(pt, d), v2, sq))), othen_ok(o2, d, S.mean(pt, d), v2, sr_p(B.R{t2, m2, g2, o2}, x2, y2, z2, S.mean(pt, d), S.mean(pt, d), v2, sq))}}}

law rthen_s:
  for +pt: S.T
  for rp: B.R
  for +rq: B.R
  for +x1: Nat
  for +y1: Nat
  for +z1: Nat
  for +x2: Nat
  for +y2: Nat
  for +z2: Nat
  for +r: S.D
  for +d: S.D
  for +v2: S.D
  for +f: F3(B.rthen(pt, rp, rq))
  for +sp: SR(rp, x1, y1, z1, r, d, S.mean(pt, d))
  for +sq: SR(rq, x2, y2, z2, nroot(B.ro(rp), pt, r, d), S.mean(pt, d), v2)
  SR(B.rthen(pt, rp, rq), 1n+Nat.add(x1, x2), Nat.add(y1, y2), Nat.max(z1, Nat.add(y1, z2)), r, d, v2)

def rthen_s(pt, rp, rq, x1, y1, z1, x2, y2, z2, r, d, v2, f, sp, sq):
  match rp:
    case B.R{+t, +m, +g, o}:
      match o:
        case B.OFlat{+s}:
          %Equal.sym(S.D, r, d, post_eq(s, r, d, S.mean(pt, d), sr_p(B.R{t, m, g, B.OFlat{s}}, x1, y1, z1, r, d, S.mean(pt, d), sp))) : SR(B.rthen(pt, B.R{t, m, g, B.OFlat{s}}, rq), 1n+Nat.add(x1, x2), Nat.add(y1, y2), Nat.max(z1, Nat.add(y1, z2)), _, d, v2)
          rthen_fs(pt, t, m, g, s, rq, x1, y1, z1, x2, y2, z2, d, v2, f, sr_tr(B.R{t, m, g, B.OFlat{s}}, x1, y1, z1, r, d, d, S.mean(pt, d), post_eq(s, r, d, S.mean(pt, d), sr_p(B.R{t, m, g, B.OFlat{s}}, x1, y1, z1, r, d, S.mean(pt, d), sp)), sp), sq)
        case B.OAbs{+s}:
          match rq:
            case B.R{+t2, +m2, +g2, +o2}:
              match f:
                case Conj{+ft, f2}:
                  match f2:
                    case Conj{+fm, +fg}:
                      Conj{qadd_le(B.Kc{1n}, B.qadd(t, t2), 1n, Nat.add(x1, x2), r, ft, {==}, qadd_le(t, t2, x1, x2, r, qadd_r(B.Kc{1n}, B.qadd(t, t2), ft), sr_t(B.R{t, m, g, B.OAbs{s}}, x1, y1, z1, r, d, S.mean(pt, d), sp), sr_t(B.R{t2, m2, g2, o2}, x2, y2, z2, r, S.mean(pt, d), v2, sq))), Conj{qadd_le(m, m2, y1, y2, r, fm, sr_m(B.R{t, m, g, B.OAbs{s}}, x1, y1, z1, r, d, S.mean(pt, d), sp), sr_m(B.R{t2, m2, g2, o2}, x2, y2, z2, r, S.mean(pt, d), v2, sq)), Conj{then_peak(m, m2, g, g2, z1, y1, z2, r, fm, fg, sr_z(B.R{t, m, g, B.OAbs{s}}, x1, y1, z1, r, d, S.mean(pt, d), sp), sr_m(B.R{t, m, g, B.OAbs{s}}, x1, y1, z1, r, d, S.mean(pt, d), sp), sr_z(B.R{t2, m2, g2, o2}, x2, y2, z2, r, S.mean(pt, d), v2, sq)), sh_ok(o2, r, S.mean(pt, d), v2, sr_p(B.R{t2, m2, g2, o2}, x2, y2, z2, r, S.mean(pt, d), v2, sq))}}}

# If
law qsel_l:
  for o: B.Out
  for -c: S.T
  for a: B.Q
  for -b: B.Q
  for h: Finq(B.qsel(o, c, a, b))
  Finq(a)

def qsel_l(o, c, a, b, h):
  match o:
    case B.OFlat{s}:
      qpick_l(c, a, b, h)
    case B.OAbs{s}:
      qmax_l(a, b, h)

law qsel_r:
  for o: B.Out
  for -c: S.T
  for a: B.Q
  for b: B.Q
  for h: Finq(B.qsel(o, c, a, b))
  Finq(b)

def qsel_r(o, c, a, b, h):
  match o:
    case B.OFlat{s}:
      qpick_r(c, a, b, h)
    case B.OAbs{s}:
      qmax_r(a, b, h)

law qsel_le:
  for o: B.Out
  for +c: S.T
  for +a: B.Q
  for +b: B.Q
  for +x: Nat
  for +y: Nat
  for +r: S.D
  for +d: S.D
  for -vc: S.D
  for po: PostV(o, r, d, vc)
  for f: Finq(B.qsel(o, c, a, b))
  for ha: {Nat.is_le(x, qv(a, r)) == True{} : Bool}
  for hb: {Nat.is_le(y, qv(b, r)) == True{} : Bool}
  {Nat.is_le(S.pick(Nat, S.mean(c, d), x, y), qv(B.qsel(o, c, a, b), r)) == True{} : Bool}

def qsel_le(o, c, a, b, x, y, r, d, vc, po, f, ha, hb):
  match o:
    case B.OFlat{s}:
      match po:
        case Conj{e, hs}:
          %e : {Nat.is_le(S.pick(Nat, S.mean(c, _), x, y), qv(B.qpick(c, a, b), r)) == True{} : Bool}
          le_eq_r(S.pick(Nat, S.mean(c, r), x, y), qv(B.qpick(c, a, b), r), S.pick(Nat, S.mean(c, r), qv(a, r), qv(b, r)), qpick_v(c, a, b, r, f), pick_mono(S.mean(c, r), x, y, qv(a, r), qv(b, r), ha, hb))
    case B.OAbs{s}:
      le_eq_r(S.pick(Nat, S.mean(c, d), x, y), qv(B.qmax(a, b), r), Nat.max(qv(a, r), qv(b, r)), qmax_v(a, b, r, f), pick_max(S.mean(c, d), x, y, qv(a, r), qv(b, r), ha, hb))

law qsel_le2:
  for o: B.Out
  for +c: S.T
  for +m1: B.Q
  for +m2: B.Q
  for +g1: B.Q
  for +g2: B.Q
  for +z1: Nat
  for +z2: Nat
  for +r: S.D
  for +d: S.D
  for -vc: S.D
  for po: PostV(o, r, d, vc)
  for fm: Finq(B.qsel(o, c, m1, m2))
  for fg: Finq(B.qsel(o, c, g1, g2))
  for h1: {Nat.is_le(z1, Nat.add(qv(m1, r), qv(g1, r))) == True{} : Bool}
  for h2: {Nat.is_le(z2, Nat.add(qv(m2, r), qv(g2, r))) == True{} : Bool}
  {Nat.is_le(S.pick(Nat, S.mean(c, d), z1, z2), Nat.add(qv(B.qsel(o, c, m1, m2), r), qv(B.qsel(o, c, g1, g2), r))) == True{} : Bool}

def qsel_le2(o, c, m1, m2, g1, g2, z1, z2, r, d, vc, po, fm, fg, h1, h2):
  match o:
    case B.OFlat{s}:
      match po:
        case Conj{e, hs}:
          %e : {Nat.is_le(S.pick(Nat, S.mean(c, _), z1, z2), Nat.add(qv(B.qpick(c, m1, m2), r), qv(B.qpick(c, g1, g2), r))) == True{} : Bool}
          le_r2(S.pick(Nat, S.mean(c, r), z1, z2), qv(B.qpick(c, m1, m2), r), qv(B.qpick(c, g1, g2), r), S.pick(Nat, S.mean(c, r), qv(m1, r), qv(m2, r)), S.pick(Nat, S.mean(c, r), qv(g1, r), qv(g2, r)), qpick_v(c, m1, m2, r, fm), qpick_v(c, g1, g2, r, fg), pick_add(S.mean(c, r), z1, z2, qv(m1, r), qv(m2, r), qv(g1, r), qv(g2, r), h1, h2))
    case B.OAbs{s}:
      le_r2(S.pick(Nat, S.mean(c, d), z1, z2), qv(B.qmax(m1, m2), r), qv(B.qmax(g1, g2), r), Nat.max(qv(m1, r), qv(m2, r)), Nat.max(qv(g1, r), qv(g2, r)), qmax_v(m1, m2, r, fm), qmax_v(g1, g2, r, fg), pick_max2(S.mean(c, d), z1, z2, qv(m1, r), qv(m2, r), qv(g1, r), qv(g2, r), h1, h2))

law join_pick:
  for a: B.Sh
  for b: B.Sh
  for +c: Nat
  for +m: Nat
  for mm: S.D
  for +v1: S.D
  for +v2: S.D
  for +h1: In(a, c, m, v1)
  for +h2: In(b, c, m, v2)
  In(B.join(False{}, a, b), c, m, S.pick(S.D, mm, v1, v2))

def join_pick(a, b, c, m, mm, v1, v2, h1, h2):
  match mm:
    case S.Atom{}:
      join_r(False{}, a, b, c, m, v2, h2)
    case S.Pair{u, w}:
      join_l(False{}, a, b, c, m, v1, h1)

law oif_ok:
  for oc: B.Out
  for +o1: B.Out
  for +o2: B.Out
  for +r: S.D
  for -d: S.D
  for mm: S.D
  for +v1: S.D
  for +v2: S.D
  for +h1: PostV(o1, r, d, v1)
  for +h2: PostV(o2, r, d, v2)
  PostV(B.oif(oc, o1, o2), r, d, S.pick(S.D, mm, v1, v2))

def oif_ok(oc, o1, o2, r, d, mm, v1, v2, h1, h2):
  match oc:
    case B.OFlat{s}:
      match o1:
        case B.OFlat{+x}:
          match o2:
            case B.OFlat{+y}:
              match h1:
                case Conj{e, +i1}:
                  match h2:
                    case Conj{e2, +i2}:
                      Conj{e, join_pick(x, y, 0n, 0n, mm, v1, v2, i1, i2)}
            case B.OAbs{+y}:
              match h1:
                case Conj{e, +i1}:
                  join_pick(B.reb(x, B.Top{}, B.Top{}), y, S.cells(r), S.nodes(r), mm, v1, v2, reb_ok(x, B.Top{}, B.Top{}, 0n, 0n, S.cells(r), S.nodes(r), v1, i1, Unit{}, Unit{}), h2)
        case B.OAbs{+x}:
          join_pick(x, B.sh(o2), S.cells(r), S.nodes(r), mm, v1, v2, h1, sh_ok(o2, r, d, v2, h2))
    case B.OAbs{s}:
      join_pick(B.sh(o1), B.sh(o2), S.cells(r), S.nodes(r), mm, v1, v2, sh_ok(o1, r, d, v1, h1), sh_ok(o2, r, d, v2, h2))

law rif_f1:
  for +ct: S.T
  for rc: B.R
  for rp: B.R
  for rq: B.R
  for f: F3(B.rif(ct, rc, rp, rq))
  F3(rc)

def rif_f1(ct, rc, rp, rq, f):
  match rc:
    case B.R{+t, +m, +g, +o}:
      match rp:
        case B.R{+t1, +m1, +g1, o1}:
          match rq:
            case B.R{+t2, +m2, +g2, o2}:
              match f:
                case Conj{ft, f2}:
                  match f2:
                    case Conj{fm, +fg}:
                      Conj{qadd_l(t, B.qsel(o, ct, t1, t2), qadd_r(B.Kc{1n}, B.qadd(t, B.qsel(o, ct, t1, t2)), ft)), Conj{qadd_l(m, g, qsub_l(B.qadd(m, g), B.qsel(o, ct, m1, m2), qmax_l(B.qsub(B.qadd(m, g), B.qsel(o, ct, m1, m2)), B.qsel(o, ct, g1, g2), fg))), qadd_r(m, g, qsub_l(B.qadd(m, g), B.qsel(o, ct, m1, m2), qmax_l(B.qsub(B.qadd(m, g), B.qsel(o, ct, m1, m2)), B.qsel(o, ct, g1, g2), fg)))}}

law rif_f2:
  for +ct: S.T
  for rc: B.R
  for rp: B.R
  for rq: B.R
  for f: F3(B.rif(ct, rc, rp, rq))
  F3(rp)

def rif_f2(ct, rc, rp, rq, f):
  match rc:
    case B.R{+t, +m, +g, +o}:
      match rp:
        case B.R{+t1, +m1, +g1, o1}:
          match rq:
            case B.R{+t2, +m2, +g2, o2}:
              match f:
                case Conj{ft, f2}:
                  match f2:
                    case Conj{fm, fg}:
                      Conj{qsel_l(o, ct, t1, t2, qadd_r(t, B.qsel(o, ct, t1, t2), qadd_r(B.Kc{1n}, B.qadd(t, B.qsel(o, ct, t1, t2)), ft))), Conj{qsel_l(o, ct, m1, m2, fm), qsel_l(o, ct, g1, g2, qmax_r(B.qsub(B.qadd(m, g), B.qsel(o, ct, m1, m2)), B.qsel(o, ct, g1, g2), fg))}}

law rif_f3:
  for +ct: S.T
  for rc: B.R
  for rp: B.R
  for rq: B.R
  for f: F3(B.rif(ct, rc, rp, rq))
  F3(rq)

def rif_f3(ct, rc, rp, rq, f):
  match rc:
    case B.R{+t, +m, +g, +o}:
      match rp:
        case B.R{+t1, +m1, +g1, o1}:
          match rq:
            case B.R{+t2, +m2, +g2, o2}:
              match f:
                case Conj{ft, f2}:
                  match f2:
                    case Conj{fm, fg}:
                      Conj{qsel_r(o, ct, t1, t2, qadd_r(t, B.qsel(o, ct, t1, t2), qadd_r(B.Kc{1n}, B.qadd(t, B.qsel(o, ct, t1, t2)), ft))), Conj{qsel_r(o, ct, m1, m2, fm), qsel_r(o, ct, g1, g2, qmax_r(B.qsub(B.qadd(m, g), B.qsel(o, ct, m1, m2)), B.qsel(o, ct, g1, g2), fg))}}

law if_peak:
  for +o: B.Out
  for +ct: S.T
  for +m: B.Q
  for +g: B.Q
  for +m1: B.Q
  for +m2: B.Q
  for +g1: B.Q
  for +g2: B.Q
  for +zc: Nat
  for +z1: Nat
  for +z2: Nat
  for +r: S.D
  for +d: S.D
  for -vc: S.D
  for po: PostV(o, r, d, vc)
  for fm: Finq(B.qsel(o, ct, m1, m2))
  for +fg: Finq(B.qmax(B.qsub(B.qadd(m, g), B.qsel(o, ct, m1, m2)), B.qsel(o, ct, g1, g2)))
  for hc: {Nat.is_le(zc, Nat.add(qv(m, r), qv(g, r))) == True{} : Bool}
  for h1: {Nat.is_le(z1, Nat.add(qv(m1, r), qv(g1, r))) == True{} : Bool}
  for h2: {Nat.is_le(z2, Nat.add(qv(m2, r), qv(g2, r))) == True{} : Bool}
  {Nat.is_le(Nat.max(zc, S.pick(Nat, S.mean(ct, d), z1, z2)), Nat.add(qv(B.qsel(o, ct, m1, m2), r), qv(B.qmax(B.qsub(B.qadd(m, g), B.qsel(o, ct, m1, m2)), B.qsel(o, ct, g1, g2)), r))) == True{} : Bool}

def if_peak(o, ct, m, g, m1, m2, g1, g2, zc, z1, z2, r, d, vc, po, fm, fg, hc, h1, h2):
  le_r2(Nat.max(zc, S.pick(Nat, S.mean(ct, d), z1, z2)), qv(B.qsel(o, ct, m1, m2), r), qv(B.qmax(B.qsub(B.qadd(m, g), B.qsel(o, ct, m1, m2)), B.qsel(o, ct, g1, g2)), r), qv(B.qsel(o, ct, m1, m2), r), Nat.max(Nat.sub(Nat.add(qv(m, r), qv(g, r)), qv(B.qsel(o, ct, m1, m2), r)), qv(B.qsel(o, ct, g1, g2), r)), {==}, (%qadd_v(m, g, r, qsub_l(B.qadd(m, g), B.qsel(o, ct, m1, m2), qmax_l(B.qsub(B.qadd(m, g), B.qsel(o, ct, m1, m2)), B.qsel(o, ct, g1, g2), fg))) : {qv(B.qmax(B.qsub(B.qadd(m, g), B.qsel(o, ct, m1, m2)), B.qsel(o, ct, g1, g2)), r) == Nat.max(Nat.sub(_, qv(B.qsel(o, ct, m1, m2), r)), qv(B.qsel(o, ct, g1, g2), r)) : Nat}; %qsub_v(B.qadd(m, g), B.qsel(o, ct, m1, m2), r, qmax_l(B.qsub(B.qadd(m, g), B.qsel(o, ct, m1, m2)), B.qsel(o, ct, g1, g2), fg)) : {qv(B.qmax(B.qsub(B.qadd(m, g), B.qsel(o, ct, m1, m2)), B.qsel(o, ct, g1, g2)), r) == Nat.max(_, qv(B.qsel(o, ct, g1, g2), r)) : Nat}; qmax_v(B.qsub(B.qadd(m, g), B.qsel(o, ct, m1, m2)), B.qsel(o, ct, g1, g2), r, fg)), if_arith(zc, S.pick(Nat, S.mean(ct, d), z1, z2), Nat.add(qv(m, r), qv(g, r)), qv(B.qsel(o, ct, m1, m2), r), qv(B.qsel(o, ct, g1, g2), r), hc, qsel_le2(o, ct, m1, m2, g1, g2, z1, z2, r, d, vc, po, fm, qmax_r(B.qsub(B.qadd(m, g), B.qsel(o, ct, m1, m2)), B.qsel(o, ct, g1, g2), fg), h1, h2)))

law rif_s:
  for +ct: S.T
  for rc: B.R
  for rp: B.R
  for rq: B.R
  for +xc: Nat
  for +yc: Nat
  for +zc: Nat
  for +x1: Nat
  for +y1: Nat
  for +z1: Nat
  for +x2: Nat
  for +y2: Nat
  for +z2: Nat
  for +r: S.D
  for +d: S.D
  for +v1: S.D
  for +v2: S.D
  for f: F3(B.rif(ct, rc, rp, rq))
  for +sc: SR(rc, xc, yc, zc, r, d, S.mean(ct, d))
  for +sp: SR(rp, x1, y1, z1, r, d, v1)
  for +sq: SR(rq, x2, y2, z2, r, d, v2)
  SR(B.rif(ct, rc, rp, rq), 1n+Nat.add(xc, S.pick(Nat, S.mean(ct, d), x1, x2)), S.pick(Nat, S.mean(ct, d), y1, y2), Nat.max(zc, S.pick(Nat, S.mean(ct, d), z1, z2)), r, d, S.pick(S.D, S.mean(ct, d), v1, v2))

def rif_s(ct, rc, rp, rq, xc, yc, zc, x1, y1, z1, x2, y2, z2, r, d, v1, v2, f, sc, sp, sq):
  match rc:
    case B.R{+t, +m, +g, +o}:
      match rp:
        case B.R{+t1, +m1, +g1, +o1}:
          match rq:
            case B.R{+t2, +m2, +g2, +o2}:
              match f:
                case Conj{+ft, f2}:
                  match f2:
                    case Conj{+fm, +fg}:
                      Conj{qadd_le(B.Kc{1n}, B.qadd(t, B.qsel(o, ct, t1, t2)), 1n, Nat.add(xc, S.pick(Nat, S.mean(ct, d), x1, x2)), r, ft, {==}, qadd_le(t, B.qsel(o, ct, t1, t2), xc, S.pick(Nat, S.mean(ct, d), x1, x2), r, qadd_r(B.Kc{1n}, B.qadd(t, B.qsel(o, ct, t1, t2)), ft), sr_t(B.R{t, m, g, o}, xc, yc, zc, r, d, S.mean(ct, d), sc), qsel_le(o, ct, t1, t2, x1, x2, r, d, S.mean(ct, d), sr_p(B.R{t, m, g, o}, xc, yc, zc, r, d, S.mean(ct, d), sc), qadd_r(t, B.qsel(o, ct, t1, t2), qadd_r(B.Kc{1n}, B.qadd(t, B.qsel(o, ct, t1, t2)), ft)), sr_t(B.R{t1, m1, g1, o1}, x1, y1, z1, r, d, v1, sp), sr_t(B.R{t2, m2, g2, o2}, x2, y2, z2, r, d, v2, sq)))), Conj{qsel_le(o, ct, m1, m2, y1, y2, r, d, S.mean(ct, d), sr_p(B.R{t, m, g, o}, xc, yc, zc, r, d, S.mean(ct, d), sc), fm, sr_m(B.R{t1, m1, g1, o1}, x1, y1, z1, r, d, v1, sp), sr_m(B.R{t2, m2, g2, o2}, x2, y2, z2, r, d, v2, sq)), Conj{if_peak(o, ct, m, g, m1, m2, g1, g2, zc, z1, z2, r, d, S.mean(ct, d), sr_p(B.R{t, m, g, o}, xc, yc, zc, r, d, S.mean(ct, d), sc), fm, fg, sr_z(B.R{t, m, g, o}, xc, yc, zc, r, d, S.mean(ct, d), sc), sr_z(B.R{t1, m1, g1, o1}, x1, y1, z1, r, d, v1, sp), sr_z(B.R{t2, m2, g2, o2}, x2, y2, z2, r, d, v2, sq)), oif_ok(o, o1, o2, r, d, S.mean(ct, d), v1, v2, sr_p(B.R{t1, m1, g1, o1}, x1, y1, z1, r, d, v1, sp), sr_p(B.R{t2, m2, g2, o2}, x2, y2, z2, r, d, v2, sq))}}}

# A shape said in larger sizes still holds.
law ev_mono:
  for e: B.E
  for +c: Nat
  for +m: Nat
  for +c2: Nat
  for +m2: Nat
  for +hc: {Nat.is_le(c, c2) == True{} : Bool}
  for +hm: {Nat.is_le(m, m2) == True{} : Bool}
  {Nat.is_le(ev(e, c, m), ev(e, c2, m2)) == True{} : Bool}

def ev_mono(e, c, m, c2, m2, hc, hm):
  match e:
    case B.EK{k}:
      le_refl(k)
    case B.EC{}:
      hc
    case B.EM{}:
      hm
    case B.EMax{+a, +b}:
      le_max(ev(a, c, m), ev(a, c2, m2), ev(b, c, m), ev(b, c2, m2), ev_mono(a, c, m, c2, m2, hc, hm), ev_mono(b, c, m, c2, m2, hc, hm))
    case B.EAdd{+a, +b}:
      le_add(ev(a, c, m), ev(a, c2, m2), ev(b, c, m), ev(b, c2, m2), ev_mono(a, c, m, c2, m2, hc, hm), ev_mono(b, c, m, c2, m2, hc, hm))
    case B.EMul{+a, +b}:
      le_mul(ev(a, c, m), ev(a, c2, m2), ev(b, c, m), ev(b, c2, m2), ev_mono(a, c, m, c2, m2, hc, hm), ev_mono(b, c, m, c2, m2, hc, hm))

law bnd_mono:
  for +x: Nat
  for b: B.Bd
  for +c: Nat
  for +m: Nat
  for +c2: Nat
  for +m2: Nat
  for +hc: {Nat.is_le(c, c2) == True{} : Bool}
  for +hm: {Nat.is_le(m, m2) == True{} : Bool}
  for h: Bnd(x, b, c, m)
  Bnd(x, b, c2, m2)

def bnd_mono(x, b, c, m, c2, m2, hc, hm, h):
  match b:
    case B.Top{}:
      Unit{}
    case B.Fin{+e}:
      le_trans(x, ev(e, c, m), ev(e, c2, m2), h, ev_mono(e, c, m, c2, m2, hc, hm))

law in_mono:
  for a: B.Sh
  for +c: Nat
  for +m: Nat
  for +c2: Nat
  for +m2: Nat
  for +v: S.D
  for +hc: {Nat.is_le(c, c2) == True{} : Bool}
  for +hm: {Nat.is_le(m, m2) == True{} : Bool}
  for h: In(a, c, m, v)
  In(a, c2, m2, v)

def in_mono(a, c, m, c2, m2, v, hc, hm, h):
  match a:
    case B.Nm{u}:
      match h:
        case Conj{hn, hb}:
          Conj{hn, bnd_mono(S.num(v), u, c, m, c2, m2, hc, hm, hb)}
    case B.Sub{cb, mb}:
      match h:
        case Conj{h1, h2}:
          Conj{bnd_mono(S.cells(v), cb, c, m, c2, m2, hc, hm, h1), bnd_mono(S.nodes(v), mb, c, m, c2, m2, hc, hm, h2)}
    case B.Pr{x, y}:
      match h:
        case Conj{hl, hr}:
          Conj{in_mono(x, c, m, c2, m2, S.left(v), hc, hm, hl), in_mono(y, c, m, c2, m2, S.right(v), hc, hm, hr)}

# Loops
# A loop that runs on from a state of the shape j, which a turn keeps:
# with n turns left at most, t2 the steps and p2 the peak of a turn, cj
# the cells of a state.
def LoopC(+h: S.T, +n: S.D, j: B.Sh, +c: Nat, +m: Nat, +d: S.D, t2: Nat, +cj: Nat, p2: Nat) -> Data:
  And<{Nat.is_le(S.time.go(S.Iter{h}, n, d), 1n+Nat.mul(S.num(n), 1n+t2)) == True{} : Bool}, And<{Nat.is_le(S.peak.go(S.Iter{h}, n, d), Nat.add(cj, p2)) == True{} : Bool}, And<{Nat.is_le(S.cells(S.mean.go(S.Iter{h}, n, d)), cj) == True{} : Bool}, In(j, c, m, S.mean.go(S.Iter{h}, n, d))>>>

law loop_stop:
  for -h: S.T
  for -j: B.Sh
  for -c: Nat
  for -m: Nat
  for +d: S.D
  for -t2: Nat
  for +cj: Nat
  for +p2: Nat
  for hin: In(j, c, m, S.right(d))
  for +hc: {Nat.is_le(S.cells(S.right(d)), cj) == True{} : Bool}
  LoopC(h, S.Atom{}, j, c, m, d, t2, cj, p2)

def loop_stop(h, j, c, m, d, t2, cj, p2, hin, hc):
  Conj{{==}, Conj{le_trans(S.cells(S.right(d)), cj, Nat.add(cj, p2), hc, le_add_l(cj, p2)), Conj{hc, hin}}}

law le_eq_r2:
  for -x: Nat
  for -a: Nat
  for -b: Nat
  for e: {b == a : Nat}
  for h: {Nat.is_le(x, b) == True{} : Bool}
  {Nat.is_le(x, a) == True{} : Bool}

def le_eq_r2(x, a, b, e, h):
  %e : {Nat.is_le(x, _) == True{} : Bool}
  h

law loop_skip:
  for +x: Nat
  for +q: Nat
  for +k: Nat
  for h: {Nat.is_le(x, 1n+q) == True{} : Bool}
  {Nat.is_le(x, 1n+Nat.add(k, q)) == True{} : Bool}

def loop_skip(x, q, k, h):
  le_trans(x, 1n+q, 1n+Nat.add(k, q), h, le_add_r(k, q))

law loop_time:
  for +a: Nat
  for +x: Nat
  for +t2: Nat
  for +q: Nat
  for h1: {Nat.is_le(a, t2) == True{} : Bool}
  for h2: {Nat.is_le(x, 1n+q) == True{} : Bool}
  {Nat.is_le(Nat.add(a, x), 1n+Nat.add(t2, q)) == True{} : Bool}

def loop_time(a, x, t2, q, h1, h2):
  le_eq_r2(Nat.add(a, x), 1n+Nat.add(t2, q), Nat.add(t2, 1n+q), add_succ_r(t2, q), le_add(a, t2, x, 1n+q, h1, h2))

law loop_go:
  for +h: S.T
  for -j: B.Sh
  for -c: Nat
  for -m: Nat
  for -a: S.D
  for +b: S.D
  for d: S.D
  for +t2: Nat
  for +cj: Nat
  for +p2: Nat
  for hc: {Nat.is_le(S.cells(S.right(d)), cj) == True{} : Bool}
  for ht: {Nat.is_le(S.time(h, S.right(d)), t2) == True{} : Bool}
  for hp: {Nat.is_le(S.peak(h, S.right(d)), p2) == True{} : Bool}
  for rest: LoopC(h, b, j, c, m, S.turn(h, d), t2, cj, p2)
  LoopC(h, S.Pair{a, b}, j, c, m, d, t2, cj, p2)

def loop_go(h, j, c, m, a, b, d, t2, cj, p2, hc, ht, hp, rest):
  match d:
    case S.Atom{}:
      match rest:
        case Conj{r1, rest2}:
          match rest2:
            case Conj{r2, rest3}:
              Conj{loop_skip(S.time.go(S.Iter{h}, b, S.Atom{}), Nat.mul(S.num(b), 1n+t2), 1n+t2, r1), Conj{r2, rest3}}
    case S.Pair{x, +s}:
      match x:
        case S.Atom{}:
          match rest:
            case Conj{r1, rest2}:
              match rest2:
                case Conj{r2, rest3}:
                  Conj{loop_skip(S.time.go(S.Iter{h}, b, S.Pair{S.Atom{}, s}), Nat.mul(S.num(b), 1n+t2), 1n+t2, r1), Conj{r2, rest3}}
        case S.Pair{+u, +w}:
          match rest:
            case Conj{r1, rest2}:
              match rest2:
                case Conj{r2, rest3}:
                  Conj{loop_time(S.time(h, s), S.time.go(S.Iter{h}, b, S.turn(h, S.Pair{S.Pair{u, w}, s})), t2, Nat.mul(S.num(b), 1n+t2), ht, r1), Conj{max_lub(Nat.add(S.cells(s), S.peak(h, s)), S.peak.go(S.Iter{h}, b, S.turn(h, S.Pair{S.Pair{u, w}, s})), Nat.add(cj, p2), le_add(S.cells(s), cj, S.peak(h, s), p2, hc, hp), r2), rest3}}

law turn_in:
  for -h: S.T
  for -j: B.Sh
  for -c: Nat
  for -m: Nat
  for d: S.D
  for hin: In(j, c, m, S.right(d))
  for hnext: In(j, c, m, S.right(S.mean(h, S.right(d))))
  In(j, c, m, S.right(S.turn(h, d)))

def turn_in(h, j, c, m, d, hin, hnext):
  match d:
    case S.Atom{}:
      hin
    case S.Pair{x, s}:
      match x:
        case S.Atom{}:
          hin
        case S.Pair{u, w}:
          hnext

law atom_pair:
  for -A: Type
  for -a: S.D
  for -b: S.D
  for e: {S.Atom{} == S.Pair{a, b} : S.D}
  A

def atom_pair(A, a, b, e):
  sz(A, S.num(b), Equal.sym(Nat, 0n, 1n+S.num(b), (%e : {0n == S.num(_) : Nat}; {==})))

law turn_pair:
  for -h: S.T
  for -j: B.Sh
  for -c: Nat
  for -m: Nat
  for -a: S.D
  for -b: S.D
  for d: S.D
  for e: {S.left(d) == S.Pair{a, b} : S.D}
  for hj: In(j, c, m, S.right(S.mean(h, S.right(d))))
  In(j, c, m, S.right(S.turn(h, d)))

def turn_pair(h, j, c, m, a, b, d, e, hj):
  match d:
    case S.Atom{}:
      atom_pair(In(j, c, m, S.right(S.turn(h, S.Atom{}))), a, b, e)
    case S.Pair{x, s}:
      match x:
        case S.Atom{}:
          atom_pair(In(j, c, m, S.right(S.turn(h, S.Pair{S.Atom{}, s}))), a, b, e)
        case S.Pair{u, w}:
          hj

# A loop from where it starts: t0 and p0 are the steps and the peak of
# its first turn.
def IterC(+h: S.T, +n: S.D, j: B.Sh, +c: Nat, +m: Nat, +d: S.D, t0: Nat, t2: Nat, +cj: Nat, p0: Nat, p2: Nat) -> Data:
  And<{Nat.is_le(S.time.go(S.Iter{h}, n, d), 1n+Nat.mul(S.num(n), 1n+Nat.max(t0, t2))) == True{} : Bool}, And<{Nat.is_le(S.cells(S.mean.go(S.Iter{h}, n, d)), Nat.max(S.cells(S.right(d)), cj)) == True{} : Bool}, And<{Nat.is_le(S.peak.go(S.Iter{h}, n, d), Nat.add(Nat.max(S.cells(S.right(d)), cj), Nat.max(p0, p2))) == True{} : Bool}, In(j, c, m, S.mean.go(S.Iter{h}, n, d))>>>

law iter_stop:
  for -h: S.T
  for i0: B.Sh
  for j: B.Sh
  for +c: Nat
  for +m: Nat
  for +d: S.D
  for -t0: Nat
  for -t2: Nat
  for +cj: Nat
  for +p0: Nat
  for +p2: Nat
  for +hi0: In(i0, c, m, S.right(d))
  IterC(h, S.Atom{}, B.join(False{}, i0, j), c, m, d, t0, t2, cj, p0, p2)

def iter_stop(h, i0, j, c, m, d, t0, t2, cj, p0, p2, hi0):
  Conj{{==}, Conj{le_max_l(S.cells(S.right(d)), cj), Conj{le_trans(S.cells(S.right(d)), Nat.max(S.cells(S.right(d)), cj), Nat.add(Nat.max(S.cells(S.right(d)), cj), Nat.max(p0, p2)), le_max_l(S.cells(S.right(d)), cj), le_add_l(Nat.max(S.cells(S.right(d)), cj), Nat.max(p0, p2))), join_l(False{}, i0, j, c, m, S.right(d), hi0)}}}

law iter_go:
  for +h: S.T
  for i0: B.Sh
  for j: B.Sh
  for +c: Nat
  for +m: Nat
  for -a: S.D
  for +b: S.D
  for d: S.D
  for +t0: Nat
  for +t2: Nat
  for +cj: Nat
  for +p0: Nat
  for +p2: Nat
  for e: {S.left(d) == S.Pair{a, b} : S.D}
  for ht0: {Nat.is_le(S.time(h, S.right(d)), t0) == True{} : Bool}
  for hp0: {Nat.is_le(S.peak(h, S.right(d)), p0) == True{} : Bool}
  for rest: LoopC(h, b, j, c, m, S.turn(h, d), t2, cj, p2)
  IterC(h, S.Pair{a, b}, B.join(False{}, i0, j), c, m, d, t0, t2, cj, p0, p2)

def iter_go(h, i0, j, c, m, a, b, d, t0, t2, cj, p0, p2, e, ht0, hp0, rest):
  match d:
    case S.Atom{}:
      atom_pair(IterC(h, S.Pair{a, b}, B.join(False{}, i0, j), c, m, S.Atom{}, t0, t2, cj, p0, p2), a, b, e)
    case S.Pair{x, +s}:
      match x:
        case S.Atom{}:
          atom_pair(IterC(h, S.Pair{a, b}, B.join(False{}, i0, j), c, m, S.Pair{S.Atom{}, s}, t0, t2, cj, p0, p2), a, b, e)
        case S.Pair{+u, +w}:
          match rest:
            case Conj{r1, rest2}:
              match rest2:
                case Conj{r2, rest3}:
                  match rest3:
                    case Conj{r3, +r4}:
                      Conj{loop_time(S.time(h, s), S.time.go(S.Iter{h}, b, S.turn(h, S.Pair{S.Pair{u, w}, s})), Nat.max(t0, t2), Nat.mul(S.num(b), 1n+Nat.max(t0, t2)), le_trans(S.time(h, s), t0, Nat.max(t0, t2), ht0, le_max_l(t0, t2)), le_trans(S.time.go(S.Iter{h}, b, S.turn(h, S.Pair{S.Pair{u, w}, s})), 1n+Nat.mul(S.num(b), 1n+t2), 1n+Nat.mul(S.num(b), 1n+Nat.max(t0, t2)), r1, le_mul(S.num(b), S.num(b), 1n+t2, 1n+Nat.max(t0, t2), le_refl(S.num(b)), le_max_r(t0, t2)))), Conj{le_trans(S.cells(S.mean.go(S.Iter{h}, b, S.turn(h, S.Pair{S.Pair{u, w}, s}))), cj, Nat.max(S.cells(s), cj), r3, le_max_r(S.cells(s), cj)), Conj{max_lub(Nat.add(S.cells(s), S.peak(h, s)), S.peak.go(S.Iter{h}, b, S.turn(h, S.Pair{S.Pair{u, w}, s})), Nat.add(Nat.max(S.cells(s), cj), Nat.max(p0, p2)), le_add(S.cells(s), Nat.max(S.cells(s), cj), S.peak(h, s), Nat.max(p0, p2), le_max_l(S.cells(s), cj), le_trans(S.peak(h, s), p0, Nat.max(p0, p2), hp0, le_max_l(p0, p2))), le_trans(S.peak.go(S.Iter{h}, b, S.turn(h, S.Pair{S.Pair{u, w}, s})), Nat.add(cj, p2), Nat.add(Nat.max(S.cells(s), cj), Nat.max(p0, p2)), r2, le_add(cj, Nat.max(S.cells(s), cj), p2, Nat.max(p0, p2), le_max_r(S.cells(s), cj), le_max_r(p0, p2)))), join_r(False{}, i0, j, c, m, S.mean.go(S.Iter{h}, b, S.turn(h, S.Pair{S.Pair{u, w}, s})), r4)}}}

law lf_n:
  for +nq: B.Q
  for +c0: B.Q
  for +cj: B.Q
  for +t0: B.Q
  for +p0: B.Q
  for +t2: B.Q
  for +p2: B.Q
  for -out: B.Sh
  for f: F3(B.loopr(nq, c0, cj, t0, p0, t2, p2, out))
  Finq(nq)

def lf_n(nq, c0, cj, t0, p0, t2, p2, out, f):
  match f:
    case Conj{ft, f2}:
      match f2:
        case Conj{fm, fg}:
          qmul_l(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2)), qadd_r(B.Kc{1n}, B.qmul(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2))), ft))

law lf_t0:
  for +nq: B.Q
  for +c0: B.Q
  for +cj: B.Q
  for +t0: B.Q
  for +p0: B.Q
  for +t2: B.Q
  for +p2: B.Q
  for -out: B.Sh
  for f: F3(B.loopr(nq, c0, cj, t0, p0, t2, p2, out))
  Finq(t0)

def lf_t0(nq, c0, cj, t0, p0, t2, p2, out, f):
  match f:
    case Conj{ft, f2}:
      match f2:
        case Conj{fm, fg}:
          qmax_l(t0, t2, qadd_r(B.Kc{1n}, B.qmax(t0, t2), qmul_r(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2)), qadd_r(B.Kc{1n}, B.qmul(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2))), ft))))

law lf_t2:
  for +nq: B.Q
  for +c0: B.Q
  for +cj: B.Q
  for +t0: B.Q
  for +p0: B.Q
  for +t2: B.Q
  for +p2: B.Q
  for -out: B.Sh
  for f: F3(B.loopr(nq, c0, cj, t0, p0, t2, p2, out))
  Finq(t2)

def lf_t2(nq, c0, cj, t0, p0, t2, p2, out, f):
  match f:
    case Conj{ft, f2}:
      match f2:
        case Conj{fm, fg}:
          qmax_r(t0, t2, qadd_r(B.Kc{1n}, B.qmax(t0, t2), qmul_r(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2)), qadd_r(B.Kc{1n}, B.qmul(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2))), ft))))

law lf_c0:
  for +nq: B.Q
  for +c0: B.Q
  for +cj: B.Q
  for +t0: B.Q
  for +p0: B.Q
  for +t2: B.Q
  for +p2: B.Q
  for -out: B.Sh
  for f: F3(B.loopr(nq, c0, cj, t0, p0, t2, p2, out))
  Finq(c0)

def lf_c0(nq, c0, cj, t0, p0, t2, p2, out, f):
  match f:
    case Conj{ft, f2}:
      match f2:
        case Conj{fm, fg}:
          qmax_l(c0, cj, fm)

law lf_cj:
  for +nq: B.Q
  for +c0: B.Q
  for +cj: B.Q
  for +t0: B.Q
  for +p0: B.Q
  for +t2: B.Q
  for +p2: B.Q
  for -out: B.Sh
  for f: F3(B.loopr(nq, c0, cj, t0, p0, t2, p2, out))
  Finq(cj)

def lf_cj(nq, c0, cj, t0, p0, t2, p2, out, f):
  match f:
    case Conj{ft, f2}:
      match f2:
        case Conj{fm, fg}:
          qmax_r(c0, cj, fm)

law lf_p0:
  for +nq: B.Q
  for +c0: B.Q
  for +cj: B.Q
  for +t0: B.Q
  for +p0: B.Q
  for +t2: B.Q
  for +p2: B.Q
  for -out: B.Sh
  for f: F3(B.loopr(nq, c0, cj, t0, p0, t2, p2, out))
  Finq(p0)

def lf_p0(nq, c0, cj, t0, p0, t2, p2, out, f):
  match f:
    case Conj{ft, f2}:
      match f2:
        case Conj{fm, fg}:
          qmax_l(p0, p2, fg)

law lf_p2:
  for +nq: B.Q
  for +c0: B.Q
  for +cj: B.Q
  for +t0: B.Q
  for +p0: B.Q
  for +t2: B.Q
  for +p2: B.Q
  for -out: B.Sh
  for f: F3(B.loopr(nq, c0, cj, t0, p0, t2, p2, out))
  Finq(p2)

def lf_p2(nq, c0, cj, t0, p0, t2, p2, out, f):
  match f:
    case Conj{ft, f2}:
      match f2:
        case Conj{fm, fg}:
          qmax_r(p0, p2, fg)

law loopt_v:
  for +nq: B.Q
  for +t0: B.Q
  for +t2: B.Q
  for +r: S.D
  for +ft: Finq(B.qadd(B.Kc{1n}, B.qmul(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2)))))
  {qv(B.qadd(B.Kc{1n}, B.qmul(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2)))), r) == 1n+Nat.mul(qv(nq, r), 1n+Nat.max(qv(t0, r), qv(t2, r))) : Nat}

def loopt_v(nq, t0, t2, r, ft):
  %qmax_v(t0, t2, r, qadd_r(B.Kc{1n}, B.qmax(t0, t2), qmul_r(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2)), qadd_r(B.Kc{1n}, B.qmul(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2))), ft)))) : {qv(B.qadd(B.Kc{1n}, B.qmul(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2)))), r) == 1n+Nat.mul(qv(nq, r), 1n+_) : Nat}
  %qadd_v(B.Kc{1n}, B.qmax(t0, t2), r, qmul_r(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2)), qadd_r(B.Kc{1n}, B.qmul(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2))), ft))) : {qv(B.qadd(B.Kc{1n}, B.qmul(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2)))), r) == 1n+Nat.mul(qv(nq, r), _) : Nat}
  %qmul_v(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2)), r, qadd_r(B.Kc{1n}, B.qmul(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2))), ft)) : {qv(B.qadd(B.Kc{1n}, B.qmul(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2)))), r) == 1n+_ : Nat}
  qadd_v(B.Kc{1n}, B.qmul(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2))), r, ft)

law loopr_s:
  for +nq: B.Q
  for +c0: B.Q
  for +cj: B.Q
  for +t0: B.Q
  for +p0: B.Q
  for +t2: B.Q
  for +p2: B.Q
  for -out: B.Sh
  for +r: S.D
  for -d: S.D
  for -v: S.D
  for +x: Nat
  for +y: Nat
  for +z: Nat
  for +vn: Nat
  for +vc0: Nat
  for +vcj: Nat
  for +vt0: Nat
  for +vp0: Nat
  for +vt2: Nat
  for +vp2: Nat
  for f: F3(B.loopr(nq, c0, cj, t0, p0, t2, p2, out))
  for hx: {Nat.is_le(x, 1n+Nat.mul(vn, 1n+Nat.max(vt0, vt2))) == True{} : Bool}
  for hy: {Nat.is_le(y, Nat.max(vc0, vcj)) == True{} : Bool}
  for hz: {Nat.is_le(z, Nat.add(Nat.max(vc0, vcj), Nat.max(vp0, vp2))) == True{} : Bool}
  for hv: In(out, S.cells(r), S.nodes(r), v)
  for en: {Nat.is_le(vn, qv(nq, r)) == True{} : Bool}
  for +e0: {Nat.is_le(vc0, qv(c0, r)) == True{} : Bool}
  for +ej: {Nat.is_le(vcj, qv(cj, r)) == True{} : Bool}
  for et0: {Nat.is_le(vt0, qv(t0, r)) == True{} : Bool}
  for ep0: {Nat.is_le(vp0, qv(p0, r)) == True{} : Bool}
  for et2: {Nat.is_le(vt2, qv(t2, r)) == True{} : Bool}
  for ep2: {Nat.is_le(vp2, qv(p2, r)) == True{} : Bool}
  SR(B.loopr(nq, c0, cj, t0, p0, t2, p2, out), x, y, z, r, d, v)

def loopr_s(nq, c0, cj, t0, p0, t2, p2, out, r, d, v, x, y, z, vn, vc0, vcj, vt0, vp0, vt2, vp2, f, hx, hy, hz, hv, en, e0, ej, et0, ep0, et2, ep2):
  match f:
    case Conj{+ft, f2}:
      match f2:
        case Conj{+fm, +fg}:
          Conj{le_eq_r(x, qv(B.qadd(B.Kc{1n}, B.qmul(nq, B.qadd(B.Kc{1n}, B.qmax(t0, t2)))), r), 1n+Nat.mul(qv(nq, r), 1n+Nat.max(qv(t0, r), qv(t2, r))), loopt_v(nq, t0, t2, r, ft), le_trans(x, 1n+Nat.mul(vn, 1n+Nat.max(vt0, vt2)), 1n+Nat.mul(qv(nq, r), 1n+Nat.max(qv(t0, r), qv(t2, r))), hx, le_mul(vn, qv(nq, r), 1n+Nat.max(vt0, vt2), 1n+Nat.max(qv(t0, r), qv(t2, r)), en, le_max(vt0, qv(t0, r), vt2, qv(t2, r), et0, et2)))), Conj{le_eq_r(y, qv(B.qmax(c0, cj), r), Nat.max(qv(c0, r), qv(cj, r)), qmax_v(c0, cj, r, fm), le_trans(y, Nat.max(vc0, vcj), Nat.max(qv(c0, r), qv(cj, r)), hy, le_max(vc0, qv(c0, r), vcj, qv(cj, r), e0, ej))), Conj{le_r2(z, qv(B.qmax(c0, cj), r), qv(B.qmax(p0, p2), r), Nat.max(qv(c0, r), qv(cj, r)), Nat.max(qv(p0, r), qv(p2, r)), qmax_v(c0, cj, r, fm), qmax_v(p0, p2, r, fg), le_trans(z, Nat.add(Nat.max(vc0, vcj), Nat.max(vp0, vp2)), Nat.add(Nat.max(qv(c0, r), qv(cj, r)), Nat.max(qv(p0, r), qv(p2, r))), hz, le_add(Nat.max(vc0, vcj), Nat.max(qv(c0, r), qv(cj, r)), Nat.max(vp0, vp2), Nat.max(qv(p0, r), qv(p2, r)), le_max(vc0, qv(c0, r), vcj, qv(cj, r), e0, ej), le_max(vp0, qv(p0, r), vp2, qv(p2, r), ep0, ep2)))), hv}}}

law fst:
  for -A: Data
  for -B: Data
  for p: And<A, B>
  A

def fst(A, B, p):
  match p:
    case Conj{a, b}:
      a

law snd:
  for -A: Data
  for -B: Data
  for p: And<A, B>
  B

def snd(A, B, p):
  match p:
    case Conj{a, b}:
      b

# The datum a loop's costs are asked of: the state it starts from, where
# the loop's own datum is the one the costs are asked of.
def broot(st: B.St, +r: S.D, +d: S.D) -> S.D:
  match st:
    case B.Ex{s}:
      S.right(d)
    case B.Ab{a}:
      r

law entry_ok:
  for st: B.St
  for +r: S.D
  for +d: S.D
  for pre: Pre(st, r, d)
  In(B.entry(st), S.cells(broot(st, r, d)), S.nodes(broot(st, r, d)), S.right(d))

def entry_ok(st, r, d, pre):
  match st:
    case B.Ex{+s}:
      match pre:
        case Conj{e, hs}:
          reb_ok(B.rgt(s), B.Fin{B.EC{}}, B.Fin{B.EM{}}, 0n, 0n, S.cells(S.right(d)), S.nodes(S.right(d)), S.right(d), rgt_ok(s, 0n, 0n, d, hs), le_refl(S.cells(S.right(d))), le_refl(S.nodes(S.right(d))))
    case B.Ab{a}:
      rgt_ok(a, S.cells(r), S.nodes(r), d, pre)

law riter_inv:
  for ok: Bool
  for st: B.St
  for +i0: B.Sh
  for r0: B.R
  for +j: B.Sh
  for r2: B.R
  for +f: F3(B.riter(ok, st, i0, r0, j, r2))
  And<{ok == True{} : Bool}, And<F3(r0), And<F3(r2), Finq(B.qb(B.cellsb(j)))>>>

def riter_inv(ok, st, i0, r0, j, r2, f):
  match ok:
    case False{}:
      match f:
        case Conj{x, y}:
          match x:
    case True{}:
      match st:
        case B.Ex{s}:
          match r0:
            case B.R{+t0, +m0, +g0, o0}:
              match r2:
                case B.R{+t2, +m2, +g2, o2}:
                  Conj{{==}, Conj{Conj{qafter_f(S.Right{}, t0, lf_t0(B.Tm{0n, B.fuel()}, B.Tm{0n, S.Then{S.Right{}, S.Prim{S.Cells{}}}}, B.qafter(S.Right{}, B.qb(B.cellsb(j))), B.qafter(S.Right{}, t0), B.qafter(S.Right{}, B.qadd(m0, g0)), B.qafter(S.Right{}, t2), B.qafter(S.Right{}, B.qadd(m2, g2)), B.join(False{}, i0, j), f)), Conj{qadd_l(m0, g0, qafter_f(S.Right{}, B.qadd(m0, g0), lf_p0(B.Tm{0n, B.fuel()}, B.Tm{0n, S.Then{S.Right{}, S.Prim{S.Cells{}}}}, B.qafter(S.Right{}, B.qb(B.cellsb(j))), B.qafter(S.Right{}, t0), B.qafter(S.Right{}, B.qadd(m0, g0)), B.qafter(S.Right{}, t2), B.qafter(S.Right{}, B.qadd(m2, g2)), B.join(False{}, i0, j), f))), qadd_r(m0, g0, qafter_f(S.Right{}, B.qadd(m0, g0), lf_p0(B.Tm{0n, B.fuel()}, B.Tm{0n, S.Then{S.Right{}, S.Prim{S.Cells{}}}}, B.qafter(S.Right{}, B.qb(B.cellsb(j))), B.qafter(S.Right{}, t0), B.qafter(S.Right{}, B.qadd(m0, g0)), B.qafter(S.Right{}, t2), B.qafter(S.Right{}, B.qadd(m2, g2)), B.join(False{}, i0, j), f)))}}, Conj{Conj{qafter_f(S.Right{}, t2, lf_t2(B.Tm{0n, B.fuel()}, B.Tm{0n, S.Then{S.Right{}, S.Prim{S.Cells{}}}}, B.qafter(S.Right{}, B.qb(B.cellsb(j))), B.qafter(S.Right{}, t0), B.qafter(S.Right{}, B.qadd(m0, g0)), B.qafter(S.Right{}, t2), B.qafter(S.Right{}, B.qadd(m2, g2)), B.join(False{}, i0, j), f)), Conj{qadd_l(m2, g2, qafter_f(S.Right{}, B.qadd(m2, g2), lf_p2(B.Tm{0n, B.fuel()}, B.Tm{0n, S.Then{S.Right{}, S.Prim{S.Cells{}}}}, B.qafter(S.Right{}, B.qb(B.cellsb(j))), B.qafter(S.Right{}, t0), B.qafter(S.Right{}, B.qadd(m0, g0)), B.qafter(S.Right{}, t2), B.qafter(S.Right{}, B.qadd(m2, g2)), B.join(False{}, i0, j), f))), qadd_r(m2, g2, qafter_f(S.Right{}, B.qadd(m2, g2), lf_p2(B.Tm{0n, B.fuel()}, B.Tm{0n, S.Then{S.Right{}, S.Prim{S.Cells{}}}}, B.qafter(S.Right{}, B.qb(B.cellsb(j))), B.qafter(S.Right{}, t0), B.qafter(S.Right{}, B.qadd(m0, g0)), B.qafter(S.Right{}, t2), B.qafter(S.Right{}, B.qadd(m2, g2)), B.join(False{}, i0, j), f)))}}, qafter_f(S.Right{}, B.qb(B.cellsb(j)), lf_cj(B.Tm{0n, B.fuel()}, B.Tm{0n, S.Then{S.Right{}, S.Prim{S.Cells{}}}}, B.qafter(S.Right{}, B.qb(B.cellsb(j))), B.qafter(S.Right{}, t0), B.qafter(S.Right{}, B.qadd(m0, g0)), B.qafter(S.Right{}, t2), B.qafter(S.Right{}, B.qadd(m2, g2)), B.join(False{}, i0, j), f))}}}
        case B.Ab{+a}:
          match r0:
            case B.R{+t0, +m0, +g0, o0}:
              match r2:
                case B.R{+t2, +m2, +g2, o2}:
                  Conj{{==}, Conj{Conj{lf_t0(B.qb(B.numb(B.lft(a))), B.qb(B.cellsb(i0)), B.qb(B.cellsb(j)), t0, B.qadd(m0, g0), t2, B.qadd(m2, g2), B.join(False{}, i0, j), f), Conj{qadd_l(m0, g0, lf_p0(B.qb(B.numb(B.lft(a))), B.qb(B.cellsb(i0)), B.qb(B.cellsb(j)), t0, B.qadd(m0, g0), t2, B.qadd(m2, g2), B.join(False{}, i0, j), f)), qadd_r(m0, g0, lf_p0(B.qb(B.numb(B.lft(a))), B.qb(B.cellsb(i0)), B.qb(B.cellsb(j)), t0, B.qadd(m0, g0), t2, B.qadd(m2, g2), B.join(False{}, i0, j), f))}}, Conj{Conj{lf_t2(B.qb(B.numb(B.lft(a))), B.qb(B.cellsb(i0)), B.qb(B.cellsb(j)), t0, B.qadd(m0, g0), t2, B.qadd(m2, g2), B.join(False{}, i0, j), f), Conj{qadd_l(m2, g2, lf_p2(B.qb(B.numb(B.lft(a))), B.qb(B.cellsb(i0)), B.qb(B.cellsb(j)), t0, B.qadd(m0, g0), t2, B.qadd(m2, g2), B.join(False{}, i0, j), f)), qadd_r(m2, g2, lf_p2(B.qb(B.numb(B.lft(a))), B.qb(B.cellsb(i0)), B.qb(B.cellsb(j)), t0, B.qadd(m0, g0), t2, B.qadd(m2, g2), B.join(False{}, i0, j), f))}}, lf_cj(B.qb(B.numb(B.lft(a))), B.qb(B.cellsb(i0)), B.qb(B.cellsb(j)), t0, B.qadd(m0, g0), t2, B.qadd(m2, g2), B.join(False{}, i0, j), f)}}}

law qa_le:
  for -p: S.T
  for q: B.Q
  for -x: Nat
  for -d: S.D
  for h: {Nat.is_le(x, qv(q, S.mean(p, d))) == True{} : Bool}
  {Nat.is_le(x, qv(B.qafter(p, q), d)) == True{} : Bool}

def qa_le(p, q, x, d, h):
  le_eq_r(x, qv(B.qafter(p, q), d), qv(q, S.mean(p, d)), qafter_v(p, q, d), h)

law qadd_ge:
  for +a: B.Q
  for +b: B.Q
  for +r: S.D
  for f: Finq(B.qadd(a, b))
  {Nat.is_le(Nat.add(qv(a, r), qv(b, r)), qv(B.qadd(a, b), r)) == True{} : Bool}

def qadd_ge(a, b, r, f):
  le_eq_r(Nat.add(qv(a, r), qv(b, r)), qv(B.qadd(a, b), r), Nat.add(qv(a, r), qv(b, r)), qadd_v(a, b, r, f), le_refl(Nat.add(qv(a, r), qv(b, r))))

law fuel_le:
  for +d: S.D
  for -n: S.D
  for e: {S.left(d) == n : S.D}
  {Nat.is_le(S.num(n), qv(B.Tm{0n, B.fuel()}, d)) == True{} : Bool}

def fuel_le(d, n, e):
  le_eq_r(S.num(n), qv(B.Tm{0n, B.fuel()}, d), Nat.add(S.num(S.left(d)), 0n), on_add_v(S.Left{}, S.Drop{}, d), le_eq_r(S.num(n), Nat.add(S.num(S.left(d)), 0n), S.num(S.left(d)), add_zero_r(S.num(S.left(d))), (%e : {Nat.is_le(S.num(_), S.num(S.left(d))) == True{} : Bool}; le_refl(S.num(S.left(d))))))

law c0_le:
  for +d: S.D
  {Nat.is_le(S.cells(S.right(d)), qv(B.Tm{0n, S.Then{S.Right{}, S.Prim{S.Cells{}}}}, d)) == True{} : Bool}

def c0_le(d):
  le_eq_r(S.cells(S.right(d)), qv(B.Tm{0n, S.Then{S.Right{}, S.Prim{S.Cells{}}}}, d), S.cells(S.right(d)), num_nat(S.cells(S.right(d))), le_refl(S.cells(S.right(d))))

# What the run on shapes says of a loop holds, given what holds of its
# turns.
law iter_fin:
  for ok: Bool
  for st: B.St
  for +i0: B.Sh
  for r0: B.R
  for +j: B.Sh
  for r2: B.R
  for +h: S.T
  for +n: S.D
  for +r: S.D
  for +d: S.D
  for +f: F3(B.riter(ok, st, i0, r0, j, r2))
  for pre: Pre(st, r, d)
  for e: {S.left(d) == n : S.D}
  for hi0: In(i0, S.cells(broot(st, r, d)), S.nodes(broot(st, r, d)), S.right(d))
  for ic: IterC(h, n, B.join(False{}, i0, j), S.cells(broot(st, r, d)), S.nodes(broot(st, r, d)), d, qv(rt(r0), broot(st, r, d)), qv(rt(r2), broot(st, r, d)), qv(B.qb(B.cellsb(j)), broot(st, r, d)), Nat.add(qv(rm(r0), broot(st, r, d)), qv(rg(r0), broot(st, r, d))), Nat.add(qv(rm(r2), broot(st, r, d)), qv(rg(r2), broot(st, r, d))))
  SR(B.riter(ok, st, i0, r0, j, r2), S.time.go(S.Iter{h}, n, d), S.cells(S.mean.go(S.Iter{h}, n, d)), S.peak.go(S.Iter{h}, n, d), r, d, S.mean.go(S.Iter{h}, n, d))

def iter_fin(ok, st, i0, r0, j, r2, h, n, r, d, f, pre, e, hi0, ic):
  match ok:
    case False{}:
      match f:
        case Conj{x, y}:
          match x:
    case True{}:
      match st:
        case B.Ex{s}:
          match r0:
            case B.R{+t0, +m0, +g0, o0}:
              match r2:
                case B.R{+t2, +m2, +g2, o2}:
                  match pre:
                    case Conj{e0, hs}:
                      match ic:
                        case Conj{i1, ic2}:
                          match ic2:
                            case Conj{i2, ic3}:
                              match ic3:
                                case Conj{i3, i4}:
                                  %Equal.sym(S.D, r, d, e0) : SR(B.riter(True{}, B.Ex{s}, i0, B.R{t0, m0, g0, o0}, j, B.R{t2, m2, g2, o2}), S.time.go(S.Iter{h}, n, d), S.cells(S.mean.go(S.Iter{h}, n, d)), S.peak.go(S.Iter{h}, n, d), _, d, S.mean.go(S.Iter{h}, n, d))
                                  loopr_s(B.Tm{0n, B.fuel()}, B.Tm{0n, S.Then{S.Right{}, S.Prim{S.Cells{}}}}, B.qafter(S.Right{}, B.qb(B.cellsb(j))), B.qafter(S.Right{}, t0), B.qafter(S.Right{}, B.qadd(m0, g0)), B.qafter(S.Right{}, t2), B.qafter(S.Right{}, B.qadd(m2, g2)), B.join(False{}, i0, j), d, d, S.mean.go(S.Iter{h}, n, d), S.time.go(S.Iter{h}, n, d), S.cells(S.mean.go(S.Iter{h}, n, d)), S.peak.go(S.Iter{h}, n, d), S.num(n), S.cells(S.right(d)), qv(B.qb(B.cellsb(j)), S.right(d)), qv(t0, S.right(d)), Nat.add(qv(m0, S.right(d)), qv(g0, S.right(d))), qv(t2, S.right(d)), Nat.add(qv(m2, S.right(d)), qv(g2, S.right(d))), f, i1, i2, i3, in_mono(B.join(False{}, i0, j), S.cells(S.right(d)), S.nodes(S.right(d)), S.cells(d), S.nodes(d), S.mean.go(S.Iter{h}, n, d), cells_right(d), nodes_right(d), i4), fuel_le(d, n, e), c0_le(d), qa_le(S.Right{}, B.qb(B.cellsb(j)), qv(B.qb(B.cellsb(j)), S.right(d)), d, le_refl(qv(B.qb(B.cellsb(j)), S.right(d)))), qa_le(S.Right{}, t0, qv(t0, S.right(d)), d, le_refl(qv(t0, S.right(d)))), qa_le(S.Right{}, B.qadd(m0, g0), Nat.add(qv(m0, S.right(d)), qv(g0, S.right(d))), d, qadd_ge(m0, g0, S.right(d), qafter_f(S.Right{}, B.qadd(m0, g0), lf_p0(B.Tm{0n, B.fuel()}, B.Tm{0n, S.Then{S.Right{}, S.Prim{S.Cells{}}}}, B.qafter(S.Right{}, B.qb(B.cellsb(j))), B.qafter(S.Right{}, t0), B.qafter(S.Right{}, B.qadd(m0, g0)), B.qafter(S.Right{}, t2), B.qafter(S.Right{}, B.qadd(m2, g2)), B.join(False{}, i0, j), f)))), qa_le(S.Right{}, t2, qv(t2, S.right(d)), d, le_refl(qv(t2, S.right(d)))), qa_le(S.Right{}, B.qadd(m2, g2), Nat.add(qv(m2, S.right(d)), qv(g2, S.right(d))), d, qadd_ge(m2, g2, S.right(d), qafter_f(S.Right{}, B.qadd(m2, g2), lf_p2(B.Tm{0n, B.fuel()}, B.Tm{0n, S.Then{S.Right{}, S.Prim{S.Cells{}}}}, B.qafter(S.Right{}, B.qb(B.cellsb(j))), B.qafter(S.Right{}, t0), B.qafter(S.Right{}, B.qadd(m0, g0)), B.qafter(S.Right{}, t2), B.qafter(S.Right{}, B.qadd(m2, g2)), B.join(False{}, i0, j), f)))))
        case B.Ab{+a}:
          match r0:
            case B.R{+t0, +m0, +g0, o0}:
              match r2:
                case B.R{+t2, +m2, +g2, o2}:
                  match ic:
                    case Conj{i1, ic2}:
                      match ic2:
                        case Conj{i2, ic3}:
                          match ic3:
                            case Conj{i3, i4}:
                              loopr_s(B.qb(B.numb(B.lft(a))), B.qb(B.cellsb(i0)), B.qb(B.cellsb(j)), t0, B.qadd(m0, g0), t2, B.qadd(m2, g2), B.join(False{}, i0, j), r, d, S.mean.go(S.Iter{h}, n, d), S.time.go(S.Iter{h}, n, d), S.cells(S.mean.go(S.Iter{h}, n, d)), S.peak.go(S.Iter{h}, n, d), S.num(n), S.cells(S.right(d)), qv(B.qb(B.cellsb(j)), r), qv(t0, r), Nat.add(qv(m0, r), qv(g0, r)), qv(t2, r), Nat.add(qv(m2, r), qv(g2, r)), f, i1, i2, i3, i4, (%e : {Nat.is_le(S.num(_), qv(B.qb(B.numb(B.lft(a))), r)) == True{} : Bool}; qb_le(B.numb(B.lft(a)), S.num(S.left(d)), r, numb_ok(B.lft(a), S.cells(r), S.nodes(r), S.left(d), lft_ok(a, S.cells(r), S.nodes(r), d, pre)), lf_n(B.qb(B.numb(B.lft(a))), B.qb(B.cellsb(i0)), B.qb(B.cellsb(j)), t0, B.qadd(m0, g0), t2, B.qadd(m2, g2), B.join(False{}, i0, j), f))), qb_le(B.cellsb(i0), S.cells(S.right(d)), r, cells_ok(i0, S.cells(r), S.nodes(r), S.right(d), hi0), lf_c0(B.qb(B.numb(B.lft(a))), B.qb(B.cellsb(i0)), B.qb(B.cellsb(j)), t0, B.qadd(m0, g0), t2, B.qadd(m2, g2), B.join(False{}, i0, j), f)), le_refl(qv(B.qb(B.cellsb(j)), r)), le_refl(qv(t0, r)), qadd_ge(m0, g0, r, lf_p0(B.qb(B.numb(B.lft(a))), B.qb(B.cellsb(i0)), B.qb(B.cellsb(j)), t0, B.qadd(m0, g0), t2, B.qadd(m2, g2), B.join(False{}, i0, j), f)), le_refl(qv(t2, r)), qadd_ge(m2, g2, r, lf_p2(B.qb(B.numb(B.lft(a))), B.qb(B.cellsb(i0)), B.qb(B.cellsb(j)), t0, B.qadd(m0, g0), t2, B.qadd(m2, g2), B.join(False{}, i0, j), f)))

law ri_ok:
  for ok: Bool
  for st: B.St
  for +i0: B.Sh
  for r0: B.R
  for +j: B.Sh
  for r2: B.R
  for +f: F3(B.riter(ok, st, i0, r0, j, r2))
  {ok == True{} : Bool}

def ri_ok(ok, st, i0, r0, j, r2, f):
  fst({ok == True{} : Bool}, And<F3(r0), And<F3(r2), Finq(B.qb(B.cellsb(j)))>>, riter_inv(ok, st, i0, r0, j, r2, f))

law ri_f0:
  for ok: Bool
  for st: B.St
  for +i0: B.Sh
  for r0: B.R
  for +j: B.Sh
  for r2: B.R
  for +f: F3(B.riter(ok, st, i0, r0, j, r2))
  F3(r0)

def ri_f0(ok, st, i0, r0, j, r2, f):
  fst(F3(r0), And<F3(r2), Finq(B.qb(B.cellsb(j)))>, snd({ok == True{} : Bool}, And<F3(r0), And<F3(r2), Finq(B.qb(B.cellsb(j)))>>, riter_inv(ok, st, i0, r0, j, r2, f)))

law ri_f2:
  for ok: Bool
  for st: B.St
  for +i0: B.Sh
  for r0: B.R
  for +j: B.Sh
  for r2: B.R
  for +f: F3(B.riter(ok, st, i0, r0, j, r2))
  F3(r2)

def ri_f2(ok, st, i0, r0, j, r2, f):
  fst(F3(r2), Finq(B.qb(B.cellsb(j))), snd(F3(r0), And<F3(r2), Finq(B.qb(B.cellsb(j)))>, snd({ok == True{} : Bool}, And<F3(r0), And<F3(r2), Finq(B.qb(B.cellsb(j)))>>, riter_inv(ok, st, i0, r0, j, r2, f))))

law ri_fj:
  for ok: Bool
  for st: B.St
  for +i0: B.Sh
  for r0: B.R
  for +j: B.Sh
  for r2: B.R
  for +f: F3(B.riter(ok, st, i0, r0, j, r2))
  Finq(B.qb(B.cellsb(j)))

def ri_fj(ok, st, i0, r0, j, r2, f):
  snd(F3(r2), Finq(B.qb(B.cellsb(j))), snd(F3(r0), And<F3(r2), Finq(B.qb(B.cellsb(j)))>, snd({ok == True{} : Bool}, And<F3(r0), And<F3(r2), Finq(B.qb(B.cellsb(j)))>>, riter_inv(ok, st, i0, r0, j, r2, f))))

# What B.an works out for a loop, by name.
def i1f(+h: S.T, +st: B.St) -> B.Sh:
  B.rgt(B.sh(B.ro(B.an(h, B.Ab{B.entry(st)}))))

def jf(+h: S.T, +st: B.St) -> B.Sh:
  B.join(True{}, i1f(h, st), B.rgt(B.sh(B.ro(B.an(h, B.Ab{i1f(h, st)})))))

def okf(+h: S.T, +st: B.St) -> Bool:
  B.sleq(B.rgt(B.sh(B.ro(B.an(h, B.Ab{jf(h, st)})))), jf(h, st))

# What is given of a loop that runs on: its turn's costs are known, a
# turn keeps the shape j, and its state has that shape.
def LoopH(+h: S.T, +j: B.Sh, +r: S.D, +d: S.D) -> Data:
  And<F3(B.an(h, B.Ab{j})), And<{B.sleq(B.rgt(B.sh(B.ro(B.an(h, B.Ab{j})))), j) == True{} : Bool}, And<Finq(B.qb(B.cellsb(j))), In(j, S.cells(r), S.nodes(r), S.right(d))>>>

def LoopS(+h: S.T, +n: S.D, +j: B.Sh, +r: S.D, +d: S.D) -> Data:
  LoopC(h, n, j, S.cells(r), S.nodes(r), d, qv(rt(B.an(h, B.Ab{j})), r), qv(B.qb(B.cellsb(j)), r), Nat.add(qv(rm(B.an(h, B.Ab{j})), r), qv(rg(B.an(h, B.Ab{j})), r)))

# What is given of a term: its costs are known, its datum is as its
# state says, and n is the left of its datum.
def GenH(+t: S.T, +n: S.D, +st: B.St, +r: S.D, +d: S.D) -> Data:
  And<F3(B.an(t, st)), And<Pre(st, r, d), {S.left(d) == n : S.D}>>

def GenS(+t: S.T, +n: S.D, +st: B.St, +r: S.D, +d: S.D) -> Data:
  SR(B.an(t, st), S.time.go(t, n, d), S.made.go(t, n, d), S.peak.go(t, n, d), r, d, S.mean.go(t, n, d))

def Hyp(mode: Bool, +t: S.T, +n: S.D, +st: B.St, +j: B.Sh, +r: S.D, +d: S.D) -> Data:
  match mode:
    case True{}:
      match t:
        case S.Iter{+h}:
          LoopH(h, j, r, d)
        case _:
          Unit
    case False{}:
      GenH(t, n, st, r, d)

def Concl(mode: Bool, +t: S.T, +n: S.D, +st: B.St, +j: B.Sh, +r: S.D, +d: S.D) -> Data:
  match mode:
    case True{}:
      match t:
        case S.Iter{+h}:
          LoopS(h, n, j, r, d)
        case _:
          Unit
    case False{}:
      GenS(t, n, st, r, d)

law gh_f:
  for -t: S.T
  for -n: S.D
  for -st: B.St
  for -r: S.D
  for -d: S.D
  for h: GenH(t, n, st, r, d)
  F3(B.an(t, st))

def gh_f(t, n, st, r, d, h):
  match h:
    case Conj{f, h2}:
      f

law gh_p:
  for -t: S.T
  for -n: S.D
  for -st: B.St
  for -r: S.D
  for -d: S.D
  for h: GenH(t, n, st, r, d)
  Pre(st, r, d)

def gh_p(t, n, st, r, d, h):
  match h:
    case Conj{f, h2}:
      match h2:
        case Conj{p, e}:
          p

law gh_e:
  for -t: S.T
  for -n: S.D
  for -st: B.St
  for -r: S.D
  for -d: S.D
  for h: GenH(t, n, st, r, d)
  {S.left(d) == n : S.D}

def gh_e(t, n, st, r, d, h):
  match h:
    case Conj{f, h2}:
      match h2:
        case Conj{p, e}:
          e

law gh_mk:
  for -t: S.T
  for -n: S.D
  for -st: B.St
  for -r: S.D
  for -d: S.D
  for f: F3(B.an(t, st))
  for p: Pre(st, r, d)
  for e: {S.left(d) == n : S.D}
  GenH(t, n, st, r, d)

def gh_mk(t, n, st, r, d, f, p, e):
  Conj{f, Conj{p, e}}

law loop_stop_m:
  for +h: S.T
  for +j: B.Sh
  for +r: S.D
  for +d: S.D
  for hyp: LoopH(h, j, r, d)
  LoopS(h, S.Atom{}, j, r, d)

def loop_stop_m(h, j, r, d, hyp):
  match hyp:
    case Conj{f2, Conj{e, Conj{fj, +hin}}}:
      loop_stop(h, j, S.cells(r), S.nodes(r), d, qv(rt(B.an(h, B.Ab{j})), r), qv(B.qb(B.cellsb(j)), r), Nat.add(qv(rm(B.an(h, B.Ab{j})), r), qv(rg(B.an(h, B.Ab{j})), r)), hin, qb_le(B.cellsb(j), S.cells(S.right(d)), r, cells_ok(j, S.cells(r), S.nodes(r), S.right(d), hin), fj))

law loop_hb:
  for -h: S.T
  for -j: B.Sh
  for -r: S.D
  for -d: S.D
  for hyp: LoopH(h, j, r, d)
  GenH(h, S.left(S.right(d)), B.Ab{j}, r, S.right(d))

def loop_hb(h, j, r, d, hyp):
  match hyp:
    case Conj{f2, Conj{e, Conj{fj, hin}}}:
      Conj{f2, Conj{hin, {==}}}

law loop_hr:
  for +h: S.T
  for +j: B.Sh
  for +r: S.D
  for +d: S.D
  for hyp: LoopH(h, j, r, d)
  for sb: GenS(h, S.left(S.right(d)), B.Ab{j}, r, S.right(d))
  LoopH(h, j, r, S.turn(h, d))

def loop_hr(h, j, r, d, hyp, sb):
  match hyp:
    case Conj{f2, Conj{+e, Conj{fj, hin}}}:
      Conj{f2, Conj{e, Conj{fj, turn_in(h, j, S.cells(r), S.nodes(r), d, hin, sleq_ok(B.rgt(B.sh(B.ro(B.an(h, B.Ab{j})))), j, S.cells(r), S.nodes(r), S.right(S.mean(h, S.right(d))), e, rgt_ok(B.sh(B.ro(B.an(h, B.Ab{j}))), S.cells(r), S.nodes(r), S.mean(h, S.right(d)), sr_v(B.an(h, B.Ab{j}), S.time(h, S.right(d)), S.made(h, S.right(d)), S.peak(h, S.right(d)), r, S.right(d), S.mean(h, S.right(d)), sb))))}}}

law loop_go_m:
  for +h: S.T
  for +j: B.Sh
  for -a: S.D
  for +b: S.D
  for +r: S.D
  for +d: S.D
  for hyp: LoopH(h, j, r, d)
  for +sb: GenS(h, S.left(S.right(d)), B.Ab{j}, r, S.right(d))
  for rest: LoopS(h, b, j, r, S.turn(h, d))
  LoopS(h, S.Pair{a, b}, j, r, d)

def loop_go_m(h, j, a, b, r, d, hyp, sb, rest):
  match hyp:
    case Conj{f2, Conj{e, Conj{fj, hin}}}:
      loop_go(h, j, S.cells(r), S.nodes(r), a, b, d, qv(rt(B.an(h, B.Ab{j})), r), qv(B.qb(B.cellsb(j)), r), Nat.add(qv(rm(B.an(h, B.Ab{j})), r), qv(rg(B.an(h, B.Ab{j})), r)), qb_le(B.cellsb(j), S.cells(S.right(d)), r, cells_ok(j, S.cells(r), S.nodes(r), S.right(d), hin), fj), sr_t(B.an(h, B.Ab{j}), S.time(h, S.right(d)), S.made(h, S.right(d)), S.peak(h, S.right(d)), r, S.right(d), S.mean(h, S.right(d)), sb), sr_z(B.an(h, B.Ab{j}), S.time(h, S.right(d)), S.made(h, S.right(d)), S.peak(h, S.right(d)), r, S.right(d), S.mean(h, S.right(d)), sb), rest)

law gen_stop:
  for +h: S.T
  for +st: B.St
  for +r: S.D
  for +d: S.D
  for +hyp: GenH(S.Iter{h}, S.Atom{}, st, r, d)
  GenS(S.Iter{h}, S.Atom{}, st, r, d)

def gen_stop(h, st, r, d, hyp):
  iter_fin(okf(h, st), st, B.entry(st), B.an(h, B.Ab{B.entry(st)}), jf(h, st), B.an(h, B.Ab{jf(h, st)}), h, S.Atom{}, r, d, gh_f(S.Iter{h}, S.Atom{}, st, r, d, hyp), gh_p(S.Iter{h}, S.Atom{}, st, r, d, hyp), gh_e(S.Iter{h}, S.Atom{}, st, r, d, hyp), entry_ok(st, r, d, gh_p(S.Iter{h}, S.Atom{}, st, r, d, hyp)), iter_stop(h, B.entry(st), jf(h, st), S.cells(broot(st, r, d)), S.nodes(broot(st, r, d)), d, qv(rt(B.an(h, B.Ab{B.entry(st)})), broot(st, r, d)), qv(rt(B.an(h, B.Ab{jf(h, st)})), broot(st, r, d)), qv(B.qb(B.cellsb(jf(h, st))), broot(st, r, d)), Nat.add(qv(rm(B.an(h, B.Ab{B.entry(st)})), broot(st, r, d)), qv(rg(B.an(h, B.Ab{B.entry(st)})), broot(st, r, d))), Nat.add(qv(rm(B.an(h, B.Ab{jf(h, st)})), broot(st, r, d)), qv(rg(B.an(h, B.Ab{jf(h, st)})), broot(st, r, d))), entry_ok(st, r, d, gh_p(S.Iter{h}, S.Atom{}, st, r, d, hyp))))

law gen_h0:
  for +h: S.T
  for -n: S.D
  for +st: B.St
  for +r: S.D
  for +d: S.D
  for +hyp: GenH(S.Iter{h}, n, st, r, d)
  GenH(h, S.left(S.right(d)), B.Ab{B.entry(st)}, broot(st, r, d), S.right(d))

def gen_h0(h, n, st, r, d, hyp):
  Conj{ri_f0(okf(h, st), st, B.entry(st), B.an(h, B.Ab{B.entry(st)}), jf(h, st), B.an(h, B.Ab{jf(h, st)}), gh_f(S.Iter{h}, n, st, r, d, hyp)), Conj{entry_ok(st, r, d, gh_p(S.Iter{h}, n, st, r, d, hyp)), {==}}}

law gen_hr:
  for +h: S.T
  for +st: B.St
  for -a: S.D
  for -b: S.D
  for +r: S.D
  for +d: S.D
  for +hyp: GenH(S.Iter{h}, S.Pair{a, b}, st, r, d)
  for sb0: GenS(h, S.left(S.right(d)), B.Ab{B.entry(st)}, broot(st, r, d), S.right(d))
  LoopH(h, jf(h, st), broot(st, r, d), S.turn(h, d))

def gen_hr(h, st, a, b, r, d, hyp, sb0):
  Conj{ri_f2(okf(h, st), st, B.entry(st), B.an(h, B.Ab{B.entry(st)}), jf(h, st), B.an(h, B.Ab{jf(h, st)}), gh_f(S.Iter{h}, S.Pair{a, b}, st, r, d, hyp)), Conj{ri_ok(okf(h, st), st, B.entry(st), B.an(h, B.Ab{B.entry(st)}), jf(h, st), B.an(h, B.Ab{jf(h, st)}), gh_f(S.Iter{h}, S.Pair{a, b}, st, r, d, hyp)), Conj{ri_fj(okf(h, st), st, B.entry(st), B.an(h, B.Ab{B.entry(st)}), jf(h, st), B.an(h, B.Ab{jf(h, st)}), gh_f(S.Iter{h}, S.Pair{a, b}, st, r, d, hyp)), turn_pair(h, jf(h, st), S.cells(broot(st, r, d)), S.nodes(broot(st, r, d)), a, b, d, gh_e(S.Iter{h}, S.Pair{a, b}, st, r, d, hyp), join_l(True{}, i1f(h, st), B.rgt(B.sh(B.ro(B.an(h, B.Ab{i1f(h, st)})))), S.cells(broot(st, r, d)), S.nodes(broot(st, r, d)), S.right(S.mean(h, S.right(d))), rgt_ok(B.sh(B.ro(B.an(h, B.Ab{B.entry(st)}))), S.cells(broot(st, r, d)), S.nodes(broot(st, r, d)), S.mean(h, S.right(d)), sr_v(B.an(h, B.Ab{B.entry(st)}), S.time(h, S.right(d)), S.made(h, S.right(d)), S.peak(h, S.right(d)), broot(st, r, d), S.right(d), S.mean(h, S.right(d)), sb0))))}}}

law gen_go:
  for +h: S.T
  for +st: B.St
  for +a: S.D
  for +b: S.D
  for +r: S.D
  for +d: S.D
  for +hyp: GenH(S.Iter{h}, S.Pair{a, b}, st, r, d)
  for +sb0: GenS(h, S.left(S.right(d)), B.Ab{B.entry(st)}, broot(st, r, d), S.right(d))
  for rest: LoopS(h, b, jf(h, st), broot(st, r, d), S.turn(h, d))
  GenS(S.Iter{h}, S.Pair{a, b}, st, r, d)

def gen_go(h, st, a, b, r, d, hyp, sb0, rest):
  iter_fin(okf(h, st), st, B.entry(st), B.an(h, B.Ab{B.entry(st)}), jf(h, st), B.an(h, B.Ab{jf(h, st)}), h, S.Pair{a, b}, r, d, gh_f(S.Iter{h}, S.Pair{a, b}, st, r, d, hyp), gh_p(S.Iter{h}, S.Pair{a, b}, st, r, d, hyp), gh_e(S.Iter{h}, S.Pair{a, b}, st, r, d, hyp), entry_ok(st, r, d, gh_p(S.Iter{h}, S.Pair{a, b}, st, r, d, hyp)), iter_go(h, B.entry(st), jf(h, st), S.cells(broot(st, r, d)), S.nodes(broot(st, r, d)), a, b, d, qv(rt(B.an(h, B.Ab{B.entry(st)})), broot(st, r, d)), qv(rt(B.an(h, B.Ab{jf(h, st)})), broot(st, r, d)), qv(B.qb(B.cellsb(jf(h, st))), broot(st, r, d)), Nat.add(qv(rm(B.an(h, B.Ab{B.entry(st)})), broot(st, r, d)), qv(rg(B.an(h, B.Ab{B.entry(st)})), broot(st, r, d))), Nat.add(qv(rm(B.an(h, B.Ab{jf(h, st)})), broot(st, r, d)), qv(rg(B.an(h, B.Ab{jf(h, st)})), broot(st, r, d))), gh_e(S.Iter{h}, S.Pair{a, b}, st, r, d, hyp), sr_t(B.an(h, B.Ab{B.entry(st)}), S.time(h, S.right(d)), S.made(h, S.right(d)), S.peak(h, S.right(d)), broot(st, r, d), S.right(d), S.mean(h, S.right(d)), sb0), sr_z(B.an(h, B.Ab{B.entry(st)}), S.time(h, S.right(d)), S.made(h, S.right(d)), S.peak(h, S.right(d)), broot(st, r, d), S.right(d), S.mean(h, S.right(d)), sb0), rest))


# Sharing, sound
# --------------

def PreM(m: Maybe<&2, B.St>, +r: S.D, +d: S.D) -> Data:
  match m:
    case None{}:
      Unit
    case Some{s}:
      Pre(s, r, d)

# A joined state holds what either of the two held.
law jn_pl:
  for a: B.St
  for b: B.St
  for -j: B.St
  for +r: S.D
  for +d: S.D
  for e: {B.jn(a, b) == Some{j} : Maybe<&2, B.St>}
  for h: Pre(a, r, d)
  Pre(j, r, d)

def jn_pl(a, b, j, r, d, e, h):
  match a:
    case B.Ex{+x}:
      match b:
        case B.Ex{+y}:
          match h:
            case Conj{e0, i0}:
              (%e : PreM(_, r, d); Conj{e0, join_l(False{}, x, y, 0n, 0n, d, i0)})
        case B.Ab{y}:
          nos(Pre(j, r, d), j, e)
    case B.Ab{x}:
      nos(Pre(j, r, d), j, e)

law jn_pr:
  for a: B.St
  for b: B.St
  for -j: B.St
  for +r: S.D
  for +d: S.D
  for e: {B.jn(a, b) == Some{j} : Maybe<&2, B.St>}
  for h: Pre(b, r, d)
  Pre(j, r, d)

def jn_pr(a, b, j, r, d, e, h):
  match a:
    case B.Ex{+x}:
      match b:
        case B.Ex{+y}:
          match h:
            case Conj{e0, i0}:
              (%e : PreM(_, r, d); Conj{e0, join_r(False{}, x, y, 0n, 0n, d, i0)})
        case B.Ab{y}:
          nos(Pre(j, r, d), j, e)
    case B.Ab{x}:
      nos(Pre(j, r, d), j, e)

law path_sr:
  for +x: S.T
  for +st: B.St
  for +r: S.D
  for +d: S.D
  for +pre: Pre(st, r, d)
  for e: {B.ispath(x) == True{} : Bool}
  SR(B.apath(x, st), S.time(x, d), S.made(x, d), S.peak(x, d), r, d, S.mean(x, d))

def path_sr(x, st, r, d, pre, e):
  match x:
    case S.Same{}:
      leaf_s(st, B.shof(st), 0n, r, d, d, pre, pre_in(st, r, d, pre))
    case S.Drop{}:
      ft(SR(B.apath(S.Drop{}, st), S.time(S.Drop{}, d), S.made(S.Drop{}, d), S.peak(S.Drop{}, d), r, d, S.mean(S.Drop{}, d)), e)
    case S.Left{}:
      leaf_s(st, B.lft(B.shof(st)), 0n, r, d, S.left(d), pre, lft_ok(B.shof(st), ec(st, r), em(st, r), d, pre_in(st, r, d, pre)))
    case S.Right{}:
      leaf_s(st, B.rgt(B.shof(st)), 1n, r, d, S.right(d), pre, rgt_ok(B.shof(st), ec(st, r), em(st, r), d, pre_in(st, r, d, pre)))
    case S.Both{+p1, +q1}:
      ft(SR(B.apath(S.Both{p1, q1}, st), S.time(S.Both{p1, q1}, d), S.made(S.Both{p1, q1}, d), S.peak(S.Both{p1, q1}, d), r, d, S.mean(S.Both{p1, q1}, d)), e)
    case S.Then{+p1, +q1}:
      ft(SR(B.apath(S.Then{p1, q1}, st), S.time(S.Then{p1, q1}, d), S.made(S.Then{p1, q1}, d), S.peak(S.Then{p1, q1}, d), r, d, S.mean(S.Then{p1, q1}, d)), e)
    case S.If{+c1, +p1, +q1}:
      ft(SR(B.apath(S.If{c1, p1, q1}, st), S.time(S.If{c1, p1, q1}, d), S.made(S.If{c1, p1, q1}, d), S.peak(S.If{c1, p1, q1}, d), r, d, S.mean(S.If{c1, p1, q1}, d)), e)
    case S.Iter{+h1}:
      ft(SR(B.apath(S.Iter{h1}, st), S.time(S.Iter{h1}, d), S.made(S.Iter{h1}, d), S.peak(S.Iter{h1}, d), r, d, S.mean(S.Iter{h1}, d)), e)
    case S.Lit{+k1}:
      ft(SR(B.apath(S.Lit{k1}, st), S.time(S.Lit{k1}, d), S.made(S.Lit{k1}, d), S.peak(S.Lit{k1}, d), r, d, S.mean(S.Lit{k1}, d)), e)
    case S.Prim{+o1}:
      ft(SR(B.apath(S.Prim{o1}, st), S.time(S.Prim{o1}, d), S.made(S.Prim{o1}, d), S.peak(S.Prim{o1}, d), r, d, S.mean(S.Prim{o1}, d)), e)

# What sound says of a term, as a function.
def IH(+t: S.T) -> Type:
  @+st: B.St -> @+r: S.D -> @+d: S.D -> @h: GenH(t, S.left(d), st, r, d) -> GenS(t, S.left(d), st, r, d)

# A Then{y, b} whose second part ran on a state j that holds what y
# answers.
law then_gen:
  for +y: S.T
  for +b: S.T
  for +j: B.St
  for +r: S.D
  for +d: S.D
  for +rp: B.R
  for +f: F3(B.rthen(y, rp, B.an(b, j)))
  for +sp: SR(rp, S.time(y, d), S.made(y, d), S.peak(y, d), r, d, S.mean(y, d))
  for ihb: IH(b)
  for jl: Pre(B.next(B.ro(rp)), nroot(B.ro(rp), y, r, d), S.mean(y, d)) -> Pre(j, nroot(B.ro(rp), y, r, d), S.mean(y, d))
  SR(B.rthen(y, rp, B.an(b, j)), 1n+Nat.add(S.time(y, d), S.time(b, S.mean(y, d))), Nat.add(S.made(y, d), S.made(b, S.mean(y, d))), Nat.max(S.peak(y, d), Nat.add(S.made(y, d), S.peak(b, S.mean(y, d)))), r, d, S.mean(b, S.mean(y, d)))

def then_gen(y, b, j, r, d, rp, f, sp, ihb, jl):
  rthen_s(y, rp, B.an(b, j), S.time(y, d), S.made(y, d), S.peak(y, d), S.time(b, S.mean(y, d)), S.made(b, S.mean(y, d)), S.peak(b, S.mean(y, d)), r, d, S.mean(b, S.mean(y, d)), f, sp, ihb(j, nroot(B.ro(rp), y, r, d), S.mean(y, d), gh_mk(b, S.left(S.mean(y, d)), j, nroot(B.ro(rp), y, r, d), S.mean(y, d), rthen_f2(y, rp, B.an(b, j), f), jl(next_pre(B.ro(rp), y, r, d, sr_p(rp, S.time(y, d), S.made(y, d), S.peak(y, d), r, d, S.mean(y, d), sp))), {==})))

law old_sound:
  for +p: S.T
  for +q: S.T
  for +st: B.St
  for +r: S.D
  for +d: S.D
  for +f: F3(B.rboth(B.an(p, st), B.an(q, st)))
  for +pre: Pre(st, r, d)
  for ihp: IH(p)
  for ihq: IH(q)
  SR(B.rboth(B.an(p, st), B.an(q, st)), 1n+Nat.add(S.time(p, d), S.time(q, d)), 1n+Nat.add(S.made(p, d), S.made(q, d)), 1n+Nat.add(S.peak(p, d), S.peak(q, d)), r, d, S.Pair{S.mean(p, d), S.mean(q, d)})

def old_sound(p, q, st, r, d, f, pre, ihp, ihq):
  rboth_s(B.an(p, st), B.an(q, st), S.time(p, d), S.made(p, d), S.peak(p, d), S.time(q, d), S.made(q, d), S.peak(q, d), r, d, S.mean(p, d), S.mean(q, d), f, ihp(st, r, d, gh_mk(p, S.left(d), st, r, d, rboth_f1(B.an(p, st), B.an(q, st), f), pre, {==})), ihq(st, r, d, gh_mk(q, S.left(d), st, r, d, rboth_f2(B.an(p, st), B.an(q, st), f), pre, {==})))

law no_sound:
  for +p: S.T
  for +y: S.T
  for +b: S.T
  for +st: B.St
  for +r: S.D
  for +d: S.D
  for +f: F3(B.rboth(B.an(p, st), B.rthen(y, B.an(y, st), B.an(b, B.next(B.ro(B.an(y, st)))))))
  for +pre: Pre(st, r, d)
  for ihp: IH(p)
  for ihy: IH(y)
  for ihb: IH(b)
  SR(B.rboth(B.an(p, st), B.rthen(y, B.an(y, st), B.an(b, B.next(B.ro(B.an(y, st)))))), 1n+Nat.add(S.time(p, d), S.time(S.Then{y, b}, d)), 1n+Nat.add(S.made(p, d), S.made(S.Then{y, b}, d)), 1n+Nat.add(S.peak(p, d), S.peak(S.Then{y, b}, d)), r, d, S.Pair{S.mean(p, d), S.mean(S.Then{y, b}, d)})

def no_sound(p, y, b, st, r, d, f, pre, ihp, ihy, ihb):
  +fq = rboth_f2(B.an(p, st), B.rthen(y, B.an(y, st), B.an(b, B.next(B.ro(B.an(y, st))))), f)
  +sy = ihy(st, r, d, gh_mk(y, S.left(d), st, r, d, rthen_f1(y, B.an(y, st), B.an(b, B.next(B.ro(B.an(y, st)))), fq), pre, {==}))
  rboth_s(B.an(p, st), B.rthen(y, B.an(y, st), B.an(b, B.next(B.ro(B.an(y, st))))), S.time(p, d), S.made(p, d), S.peak(p, d), S.time(S.Then{y, b}, d), S.made(S.Then{y, b}, d), S.peak(S.Then{y, b}, d), r, d, S.mean(p, d), S.mean(S.Then{y, b}, d), f, ihp(st, r, d, gh_mk(p, S.left(d), st, r, d, rboth_f1(B.an(p, st), B.rthen(y, B.an(y, st), B.an(b, B.next(B.ro(B.an(y, st))))), f), pre, {==})), then_gen(y, b, B.next(B.ro(B.an(y, st))), r, d, B.an(y, st), fq, sy, ihb, h => h))

law whole_sound:
  for +p: S.T
  for +y: S.T
  for +b: S.T
  for +st: B.St
  for +j: B.St
  for +r: S.D
  for +d: S.D
  for +eqpb: {p == b : S.T}
  for +em: {B.jn(st, B.next(B.ro(B.an(y, st)))) == Some{j} : Maybe<&2, B.St>}
  for +f: F3(B.rboth(B.an(p, j), B.rthen(y, B.an(y, st), B.an(p, j))))
  for +pre: Pre(st, r, d)
  for ihp: IH(p)
  for ihy: IH(y)
  for ihb: IH(b)
  SR(B.rboth(B.an(p, j), B.rthen(y, B.an(y, st), B.an(p, j))), 1n+Nat.add(S.time(p, d), S.time(S.Then{y, b}, d)), 1n+Nat.add(S.made(p, d), S.made(S.Then{y, b}, d)), 1n+Nat.add(S.peak(p, d), S.peak(S.Then{y, b}, d)), r, d, S.Pair{S.mean(p, d), S.mean(S.Then{y, b}, d)})

def whole_sound(p, y, b, st, j, r, d, eqpb, em, f, pre, ihp, ihy, ihb):
  +fq = rboth_f2(B.an(p, j), B.rthen(y, B.an(y, st), B.an(p, j)), f)
  +sy = ihy(st, r, d, gh_mk(y, S.left(d), st, r, d, rthen_f1(y, B.an(y, st), B.an(p, j), fq), pre, {==}))
  rboth_s(B.an(p, j), B.rthen(y, B.an(y, st), B.an(p, j)), S.time(p, d), S.made(p, d), S.peak(p, d), S.time(S.Then{y, b}, d), S.made(S.Then{y, b}, d), S.peak(S.Then{y, b}, d), r, d, S.mean(p, d), S.mean(S.Then{y, b}, d), f, ihp(j, r, d, gh_mk(p, S.left(d), j, r, d, rboth_f1(B.an(p, j), B.rthen(y, B.an(y, st), B.an(p, j)), f), jn_pl(st, B.next(B.ro(B.an(y, st))), j, r, d, em, pre), {==})), (%Equal.sym(S.T, p, b, eqpb) : SR(B.rthen(y, B.an(y, st), B.an(_, j)), 1n+Nat.add(S.time(y, d), S.time(b, S.mean(y, d))), Nat.add(S.made(y, d), S.made(b, S.mean(y, d))), Nat.max(S.peak(y, d), Nat.add(S.made(y, d), S.peak(b, S.mean(y, d)))), r, d, S.mean(b, S.mean(y, d))); then_gen(y, b, j, r, d, B.an(y, st), (%eqpb : F3(B.rthen(y, B.an(y, st), B.an(_, j))); fq), sy, ihb, h => jn_pr(st, B.next(B.ro(B.an(y, st))), j, nroot(B.ro(B.an(y, st)), y, r, d), S.mean(y, d), em, h))))

law tails_sound:
  for +x: S.T
  for +a: S.T
  for +y: S.T
  for +b: S.T
  for +st: B.St
  for +j: B.St
  for +r: S.D
  for +d: S.D
  for +e1: {Bool.and(B.ispath(x), B.eqT(a, b)) == True{} : Bool}
  for +em: {B.jn(B.next(B.ro(B.apath(x, st))), B.next(B.ro(B.an(y, st)))) == Some{j} : Maybe<&2, B.St>}
  for +f: F3(B.rboth(B.rthen(x, B.apath(x, st), B.an(b, j)), B.rthen(y, B.an(y, st), B.an(b, j))))
  for +pre: Pre(st, r, d)
  for ihy: IH(y)
  for ihb1: IH(b)
  for ihb2: IH(b)
  SR(B.rboth(B.rthen(x, B.apath(x, st), B.an(b, j)), B.rthen(y, B.an(y, st), B.an(b, j))), 1n+Nat.add(S.time(S.Then{x, a}, d), S.time(S.Then{y, b}, d)), 1n+Nat.add(S.made(S.Then{x, a}, d), S.made(S.Then{y, b}, d)), 1n+Nat.add(S.peak(S.Then{x, a}, d), S.peak(S.Then{y, b}, d)), r, d, S.Pair{S.mean(S.Then{x, a}, d), S.mean(S.Then{y, b}, d)})

def tails_sound(x, a, y, b, st, j, r, d, e1, em, f, pre, ihy, ihb1, ihb2):
  +fp = rboth_f1(B.rthen(x, B.apath(x, st), B.an(b, j)), B.rthen(y, B.an(y, st), B.an(b, j)), f)
  +fq = rboth_f2(B.rthen(x, B.apath(x, st), B.an(b, j)), B.rthen(y, B.an(y, st), B.an(b, j)), f)
  +sy = ihy(st, r, d, gh_mk(y, S.left(d), st, r, d, rthen_f1(y, B.an(y, st), B.an(b, j), fq), pre, {==}))
  rboth_s(B.rthen(x, B.apath(x, st), B.an(b, j)), B.rthen(y, B.an(y, st), B.an(b, j)), S.time(S.Then{x, a}, d), S.made(S.Then{x, a}, d), S.peak(S.Then{x, a}, d), S.time(S.Then{y, b}, d), S.made(S.Then{y, b}, d), S.peak(S.Then{y, b}, d), r, d, S.mean(S.Then{x, a}, d), S.mean(S.Then{y, b}, d), f, (%Equal.sym(S.T, a, b, eqT_ok(a, b, and_r(B.ispath(x), B.eqT(a, b), e1))) : SR(B.rthen(x, B.apath(x, st), B.an(b, j)), 1n+Nat.add(S.time(x, d), S.time(_, S.mean(x, d))), Nat.add(S.made(x, d), S.made(_, S.mean(x, d))), Nat.max(S.peak(x, d), Nat.add(S.made(x, d), S.peak(_, S.mean(x, d)))), r, d, S.mean(_, S.mean(x, d))); then_gen(x, b, j, r, d, B.apath(x, st), fp, path_sr(x, st, r, d, pre, and_l(B.ispath(x), B.eqT(a, b), e1)), ihb2, h => jn_pl(B.next(B.ro(B.apath(x, st))), B.next(B.ro(B.an(y, st))), j, nroot(B.ro(B.apath(x, st)), x, r, d), S.mean(x, d), em, h))), then_gen(y, b, j, r, d, B.an(y, st), fq, sy, ihb1, h => jn_pr(B.next(B.ro(B.apath(x, st))), B.next(B.ro(B.an(y, st))), j, nroot(B.ro(B.an(y, st)), y, r, d), S.mean(y, d), em, h)))

law wk_sound:
  for +p: S.T
  for +y: S.T
  for +b: S.T
  for +st: B.St
  for +r: S.D
  for +d: S.D
  for c2: Bool
  for m2: Maybe<&2, B.St>
  for +e2: {B.eqT(p, b) == c2 : Bool}
  for +em2: {B.jn(st, B.next(B.ro(B.an(y, st)))) == m2 : Maybe<&2, B.St>}
  for +f: F3(B.bq(B.pwk(c2, m2), y, B.an(y, st), st, s => B.an(p, s), s => B.an(b, s)))
  for +pre: Pre(st, r, d)
  for ihp: IH(p)
  for ihy: IH(y)
  for ihb: IH(b)
  SR(B.bq(B.pwk(c2, m2), y, B.an(y, st), st, s => B.an(p, s), s => B.an(b, s)), 1n+Nat.add(S.time(p, d), S.time(S.Then{y, b}, d)), 1n+Nat.add(S.made(p, d), S.made(S.Then{y, b}, d)), 1n+Nat.add(S.peak(p, d), S.peak(S.Then{y, b}, d)), r, d, S.Pair{S.mean(p, d), S.mean(S.Then{y, b}, d)})

def wk_sound(p, y, b, st, r, d, c2, m2, e2, em2, f, pre, ihp, ihy, ihb):
  match c2:
    case True{}:
      match m2:
        case Some{+j}:
          whole_sound(p, y, b, st, j, r, d, eqT_ok(p, b, e2), em2, f, pre, ihp, ihy, ihb)
        case None{}:
          no_sound(p, y, b, st, r, d, f, pre, ihp, ihy, ihb)
    case False{}:
      no_sound(p, y, b, st, r, d, f, pre, ihp, ihy, ihb)

law tt_sound:
  for +x: S.T
  for +a: S.T
  for +y: S.T
  for +b: S.T
  for +st: B.St
  for +r: S.D
  for +d: S.D
  for c1: Bool
  for m1: Maybe<&2, B.St>
  for c2: Bool
  for m2: Maybe<&2, B.St>
  for +e1: {Bool.and(B.ispath(x), B.eqT(a, b)) == c1 : Bool}
  for +em1: {B.jn(B.next(B.ro(B.apath(x, st))), B.next(B.ro(B.an(y, st)))) == m1 : Maybe<&2, B.St>}
  for +e2: {B.eqT(S.Then{x, a}, b) == c2 : Bool}
  for +em2: {B.jn(st, B.next(B.ro(B.an(y, st)))) == m2 : Maybe<&2, B.St>}
  for +f: F3(B.bq(B.por(B.ptk(c1, x, m1), B.pwk(c2, m2)), y, B.an(y, st), st, s => B.an(S.Then{x, a}, s), s => B.an(b, s)))
  for +pre: Pre(st, r, d)
  for ihp: IH(S.Then{x, a})
  for ihy: IH(y)
  for ihb1: IH(b)
  for ihb2: IH(b)
  SR(B.bq(B.por(B.ptk(c1, x, m1), B.pwk(c2, m2)), y, B.an(y, st), st, s => B.an(S.Then{x, a}, s), s => B.an(b, s)), 1n+Nat.add(S.time(S.Then{x, a}, d), S.time(S.Then{y, b}, d)), 1n+Nat.add(S.made(S.Then{x, a}, d), S.made(S.Then{y, b}, d)), 1n+Nat.add(S.peak(S.Then{x, a}, d), S.peak(S.Then{y, b}, d)), r, d, S.Pair{S.mean(S.Then{x, a}, d), S.mean(S.Then{y, b}, d)})

def tt_sound(x, a, y, b, st, r, d, c1, m1, c2, m2, e1, em1, e2, em2, f, pre, ihp, ihy, ihb1, ihb2):
  match c1:
    case True{}:
      match m1:
        case Some{+j}:
          tails_sound(x, a, y, b, st, j, r, d, e1, em1, f, pre, ihy, ihb1, ihb2)
        case None{}:
          wk_sound(S.Then{x, a}, y, b, st, r, d, c2, m2, e2, em2, f, pre, ihp, ihy, ihb1)
    case False{}:
      wk_sound(S.Then{x, a}, y, b, st, r, d, c2, m2, e2, em2, f, pre, ihp, ihy, ihb1)

law both_q:
  for +p: S.T
  for +y: S.T
  for +b: S.T
  for +n: S.D
  for +st: B.St
  for +r: S.D
  for +d: S.D
  for +hyp: GenH(S.Both{p, S.Then{y, b}}, n, st, r, d)
  for ihp: IH(p)
  for ihy: IH(y)
  for ihb1: IH(b)
  for ihb2: IH(b)
  GenS(S.Both{p, S.Then{y, b}}, n, st, r, d)

def both_q(p, y, b, n, st, r, d, hyp, ihp, ihy, ihb1, ihb2):
  match p:
    case S.Same{}:
      wk_sound(p, y, b, st, r, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, gh_f(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), gh_p(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), ihp, ihy, ihb1)
    case S.Drop{}:
      wk_sound(p, y, b, st, r, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, gh_f(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), gh_p(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), ihp, ihy, ihb1)
    case S.Left{}:
      wk_sound(p, y, b, st, r, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, gh_f(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), gh_p(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), ihp, ihy, ihb1)
    case S.Right{}:
      wk_sound(p, y, b, st, r, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, gh_f(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), gh_p(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), ihp, ihy, ihb1)
    case S.Both{+p1, +q1}:
      wk_sound(p, y, b, st, r, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, gh_f(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), gh_p(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), ihp, ihy, ihb1)
    case S.Then{+p1, +q1}:
      tt_sound(p1, q1, y, b, st, r, d, Bool.and(B.ispath(p1), B.eqT(q1, b)), B.jn(B.next(B.ro(B.apath(p1, st))), B.next(B.ro(B.an(y, st)))), B.eqT(S.Then{p1, q1}, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, {==}, {==}, gh_f(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), gh_p(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), ihp, ihy, ihb1, ihb2)
    case S.If{+c1, +p1, +q1}:
      wk_sound(p, y, b, st, r, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, gh_f(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), gh_p(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), ihp, ihy, ihb1)
    case S.Iter{+h1}:
      wk_sound(p, y, b, st, r, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, gh_f(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), gh_p(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), ihp, ihy, ihb1)
    case S.Lit{+k1}:
      wk_sound(p, y, b, st, r, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, gh_f(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), gh_p(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), ihp, ihy, ihb1)
    case S.Prim{+o1}:
      wk_sound(p, y, b, st, r, d, B.eqT(p, b), B.jn(st, B.next(B.ro(B.an(y, st)))), {==}, {==}, gh_f(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), gh_p(S.Both{p, S.Then{y, b}}, n, st, r, d, hyp), ihp, ihy, ihb1)

# The run on shapes is sound: for a term, what it says of the steps, the
# cells and the answer holds; and for a loop that runs on from a state a
# turn keeps the shape of, what a turn says holds of all its turns.
law sound:
  for +t: S.T
  for +n: S.D
  for mode: Bool
  for +st: B.St
  for +j: B.Sh
  for +r: S.D
  for +d: S.D
  for +hyp: Hyp(mode, t, n, st, j, r, d)
  Concl(mode, t, n, st, j, r, d)

def sound(t, n, mode, st, j, r, d, hyp):
  match t:
    case S.Same{}:
      match mode:
        case True{}:
          Unit{}
        case False{}:
          leaf_s(st, B.shof(st), 0n, r, d, d, gh_p(S.Same{}, n, st, r, d, hyp), pre_in(st, r, d, gh_p(S.Same{}, n, st, r, d, hyp)))
    case S.Drop{}:
      match mode:
        case True{}:
          Unit{}
        case False{}:
          leaf_s(st, B.Nm{B.zero()}, 0n, r, d, S.Atom{}, gh_p(S.Drop{}, n, st, r, d, hyp), Conj{{==}, {==}})
    case S.Left{}:
      match mode:
        case True{}:
          Unit{}
        case False{}:
          leaf_s(st, B.lft(B.shof(st)), 0n, r, d, S.left(d), gh_p(S.Left{}, n, st, r, d, hyp), lft_ok(B.shof(st), ec(st, r), em(st, r), d, pre_in(st, r, d, gh_p(S.Left{}, n, st, r, d, hyp))))
    case S.Right{}:
      match mode:
        case True{}:
          Unit{}
        case False{}:
          leaf_s(st, B.rgt(B.shof(st)), 1n, r, d, S.right(d), gh_p(S.Right{}, n, st, r, d, hyp), rgt_ok(B.shof(st), ec(st, r), em(st, r), d, pre_in(st, r, d, gh_p(S.Right{}, n, st, r, d, hyp))))
    case S.Both{+p, +q}:
      match q:
        case S.Same{}:
          match mode:
            case True{}:
              Unit{}
            case False{}:
              old_sound(p, q, st, r, d, gh_f(S.Both{p, q}, n, st, r, d, hyp), gh_p(S.Both{p, q}, n, st, r, d, hyp), (+s2 => +r2 => +d2 => h2 => sound(p, S.left(d2), False{}, s2, j, r2, d2, h2)), (+s2 => +r2 => +d2 => h2 => sound(q, S.left(d2), False{}, s2, j, r2, d2, h2)))
        case S.Drop{}:
          match mode:
            case True{}:
              Unit{}
            case False{}:
              old_sound(p, q, st, r, d, gh_f(S.Both{p, q}, n, st, r, d, hyp), gh_p(S.Both{p, q}, n, st, r, d, hyp), (+s2 => +r2 => +d2 => h2 => sound(p, S.left(d2), False{}, s2, j, r2, d2, h2)), (+s2 => +r2 => +d2 => h2 => sound(q, S.left(d2), False{}, s2, j, r2, d2, h2)))
        case S.Left{}:
          match mode:
            case True{}:
              Unit{}
            case False{}:
              old_sound(p, q, st, r, d, gh_f(S.Both{p, q}, n, st, r, d, hyp), gh_p(S.Both{p, q}, n, st, r, d, hyp), (+s2 => +r2 => +d2 => h2 => sound(p, S.left(d2), False{}, s2, j, r2, d2, h2)), (+s2 => +r2 => +d2 => h2 => sound(q, S.left(d2), False{}, s2, j, r2, d2, h2)))
        case S.Right{}:
          match mode:
            case True{}:
              Unit{}
            case False{}:
              old_sound(p, q, st, r, d, gh_f(S.Both{p, q}, n, st, r, d, hyp), gh_p(S.Both{p, q}, n, st, r, d, hyp), (+s2 => +r2 => +d2 => h2 => sound(p, S.left(d2), False{}, s2, j, r2, d2, h2)), (+s2 => +r2 => +d2 => h2 => sound(q, S.left(d2), False{}, s2, j, r2, d2, h2)))
        case S.Both{+p2, +q2}:
          match mode:
            case True{}:
              Unit{}
            case False{}:
              old_sound(p, q, st, r, d, gh_f(S.Both{p, q}, n, st, r, d, hyp), gh_p(S.Both{p, q}, n, st, r, d, hyp), (+s2 => +r2 => +d2 => h2 => sound(p, S.left(d2), False{}, s2, j, r2, d2, h2)), (+s2 => +r2 => +d2 => h2 => sound(q, S.left(d2), False{}, s2, j, r2, d2, h2)))
        case S.Then{+p2, +q2}:
          match mode:
            case True{}:
              Unit{}
            case False{}:
              both_q(p, p2, q2, n, st, r, d, hyp, (+s2 => +r2 => +d2 => h2 => sound(p, S.left(d2), False{}, s2, j, r2, d2, h2)), (+s2 => +r2 => +d2 => h2 => sound(p2, S.left(d2), False{}, s2, j, r2, d2, h2)), (+s2 => +r2 => +d2 => h2 => sound(q2, S.left(d2), False{}, s2, j, r2, d2, h2)), (+s2 => +r2 => +d2 => h2 => sound(q2, S.left(d2), False{}, s2, j, r2, d2, h2)))
        case S.If{+c2, +p2, +q2}:
          match mode:
            case True{}:
              Unit{}
            case False{}:
              old_sound(p, q, st, r, d, gh_f(S.Both{p, q}, n, st, r, d, hyp), gh_p(S.Both{p, q}, n, st, r, d, hyp), (+s2 => +r2 => +d2 => h2 => sound(p, S.left(d2), False{}, s2, j, r2, d2, h2)), (+s2 => +r2 => +d2 => h2 => sound(q, S.left(d2), False{}, s2, j, r2, d2, h2)))
        case S.Iter{+h2}:
          match mode:
            case True{}:
              Unit{}
            case False{}:
              old_sound(p, q, st, r, d, gh_f(S.Both{p, q}, n, st, r, d, hyp), gh_p(S.Both{p, q}, n, st, r, d, hyp), (+s2 => +r2 => +d2 => h2 => sound(p, S.left(d2), False{}, s2, j, r2, d2, h2)), (+s2 => +r2 => +d2 => h2 => sound(q, S.left(d2), False{}, s2, j, r2, d2, h2)))
        case S.Lit{+k2}:
          match mode:
            case True{}:
              Unit{}
            case False{}:
              old_sound(p, q, st, r, d, gh_f(S.Both{p, q}, n, st, r, d, hyp), gh_p(S.Both{p, q}, n, st, r, d, hyp), (+s2 => +r2 => +d2 => h2 => sound(p, S.left(d2), False{}, s2, j, r2, d2, h2)), (+s2 => +r2 => +d2 => h2 => sound(q, S.left(d2), False{}, s2, j, r2, d2, h2)))
        case S.Prim{+o2}:
          match mode:
            case True{}:
              Unit{}
            case False{}:
              old_sound(p, q, st, r, d, gh_f(S.Both{p, q}, n, st, r, d, hyp), gh_p(S.Both{p, q}, n, st, r, d, hyp), (+s2 => +r2 => +d2 => h2 => sound(p, S.left(d2), False{}, s2, j, r2, d2, h2)), (+s2 => +r2 => +d2 => h2 => sound(q, S.left(d2), False{}, s2, j, r2, d2, h2)))
    case S.Then{+p, +q}:
      match mode:
        case True{}:
          Unit{}
        case False{}:
          +sp = sound(p, S.left(d), False{}, st, j, r, d, gh_mk(p, S.left(d), st, r, d, rthen_f1(p, B.an(p, st), B.an(q, B.next(B.ro(B.an(p, st)))), gh_f(S.Then{p, q}, n, st, r, d, hyp)), gh_p(S.Then{p, q}, n, st, r, d, hyp), {==}))
          rthen_s(p, B.an(p, st), B.an(q, B.next(B.ro(B.an(p, st)))), S.time(p, d), S.made(p, d), S.peak(p, d), S.time(q, S.mean(p, d)), S.made(q, S.mean(p, d)), S.peak(q, S.mean(p, d)), r, d, S.mean(q, S.mean(p, d)), gh_f(S.Then{p, q}, n, st, r, d, hyp), sp, sound(q, S.left(S.mean(p, d)), False{}, B.next(B.ro(B.an(p, st))), j, nroot(B.ro(B.an(p, st)), p, r, d), S.mean(p, d), gh_mk(q, S.left(S.mean(p, d)), B.next(B.ro(B.an(p, st))), nroot(B.ro(B.an(p, st)), p, r, d), S.mean(p, d), rthen_f2(p, B.an(p, st), B.an(q, B.next(B.ro(B.an(p, st)))), gh_f(S.Then{p, q}, n, st, r, d, hyp)), next_pre(B.ro(B.an(p, st)), p, r, d, sr_p(B.an(p, st), S.time(p, d), S.made(p, d), S.peak(p, d), r, d, S.mean(p, d), sp)), {==})))
    case S.If{+c, +p, +q}:
      match mode:
        case True{}:
          Unit{}
        case False{}:
          rif_s(c, B.an(c, st), B.an(p, st), B.an(q, st), S.time(c, d), S.made(c, d), S.peak(c, d), S.time(p, d), S.made(p, d), S.peak(p, d), S.time(q, d), S.made(q, d), S.peak(q, d), r, d, S.mean(p, d), S.mean(q, d), gh_f(S.If{c, p, q}, n, st, r, d, hyp), sound(c, S.left(d), False{}, st, j, r, d, gh_mk(c, S.left(d), st, r, d, rif_f1(c, B.an(c, st), B.an(p, st), B.an(q, st), gh_f(S.If{c, p, q}, n, st, r, d, hyp)), gh_p(S.If{c, p, q}, n, st, r, d, hyp), {==})), sound(p, S.left(d), False{}, st, j, r, d, gh_mk(p, S.left(d), st, r, d, rif_f2(c, B.an(c, st), B.an(p, st), B.an(q, st), gh_f(S.If{c, p, q}, n, st, r, d, hyp)), gh_p(S.If{c, p, q}, n, st, r, d, hyp), {==})), sound(q, S.left(d), False{}, st, j, r, d, gh_mk(q, S.left(d), st, r, d, rif_f3(c, B.an(c, st), B.an(p, st), B.an(q, st), gh_f(S.If{c, p, q}, n, st, r, d, hyp)), gh_p(S.If{c, p, q}, n, st, r, d, hyp), {==})))
    case S.Iter{+h}:
      match n:
        case S.Atom{}:
          match mode:
            case True{}:
              loop_stop_m(h, j, r, d, hyp)
            case False{}:
              gen_stop(h, st, r, d, hyp)
        case S.Pair{+a, +b}:
          match mode:
            case True{}:
              +sb = sound(h, S.left(S.right(d)), False{}, B.Ab{j}, j, r, S.right(d), loop_hb(h, j, r, d, hyp))
              loop_go_m(h, j, a, b, r, d, hyp, sb, sound(t, b, True{}, st, j, r, S.turn(h, d), loop_hr(h, j, r, d, hyp, sb)))
            case False{}:
              +sb0 = sound(h, S.left(S.right(d)), False{}, B.Ab{B.entry(st)}, j, broot(st, r, d), S.right(d), gen_h0(h, S.Pair{a, b}, st, r, d, hyp))
              gen_go(h, st, a, b, r, d, hyp, sb0, sound(t, b, True{}, st, jf(h, st), broot(st, r, d), S.turn(h, d), gen_hr(h, st, a, b, r, d, hyp, sb0)))
    case S.Lit{+k}:
      match mode:
        case True{}:
          Unit{}
        case False{}:
          leaf_s(st, B.Nm{B.Fin{B.EK{k}}}, 1n, r, d, S.nat(k), gh_p(S.Lit{k}, n, st, r, d, hyp), nm_mk(k, B.Fin{B.EK{k}}, ec(st, r), em(st, r), le_refl(k)))
    case S.Prim{+o}:
      match mode:
        case True{}:
          Unit{}
        case False{}:
          leaf_s(st, B.prim(o, B.shof(st)), S.gives(o), r, d, S.op(o, d), gh_p(S.Prim{o}, n, st, r, d, hyp), prim_ok(o, B.shof(st), ec(st, r), em(st, r), d, pre_in(st, r, d, gh_p(S.Prim{o}, n, st, r, d, hyp))))

# The laws of the bound
# ---------------------

law flag_some:
  for -b0: S.T
  for f: Bool
  for -b: S.T
  for e: {B.closed(f, b0) == Some{b} : Maybe<&2, S.T>}
  {Some{b0} == Some{b} : Maybe<&2, S.T>}

def flag_some(b0, f, b, e):
  match f:
    case True{}:
      e
    case False{}:
      none_some({Some{b0} == Some{b} : Maybe<&2, S.T>}, b, e)

law fin_some:
  for t: B.Q
  for p: B.Q
  for -b: S.T
  for e: {B.fin(t, p) == Some{b} : Maybe<&2, S.T>}
  {Some{B.term(t, p)} == Some{b} : Maybe<&2, S.T>}

def fin_some(t, p, b, e):
  match t:
    case B.Inf{}:
      none_some({Some{B.term(B.Inf{}, p)} == Some{b} : Maybe<&2, S.T>}, b, e)
    case B.Kc{+k}:
      match p:
        case B.Inf{}:
          none_some({Some{B.term(B.Kc{k}, B.Inf{})} == Some{b} : Maybe<&2, S.T>}, b, e)
        case B.Kc{+j}:
          flag_some(B.term(B.Kc{k}, B.Kc{j}), B.isz(S.loops(B.term(B.Kc{k}, B.Kc{j}))), b, e)
        case B.Tm{+j, +f}:
          flag_some(B.term(B.Kc{k}, B.Tm{j, f}), B.isz(S.loops(B.term(B.Kc{k}, B.Tm{j, f}))), b, e)
    case B.Tm{+k, +x}:
      match p:
        case B.Inf{}:
          none_some({Some{B.term(B.Tm{k, x}, B.Inf{})} == Some{b} : Maybe<&2, S.T>}, b, e)
        case B.Kc{+j}:
          flag_some(B.term(B.Tm{k, x}, B.Kc{j}), B.isz(S.loops(B.term(B.Tm{k, x}, B.Kc{j}))), b, e)
        case B.Tm{+j, +f}:
          flag_some(B.term(B.Tm{k, x}, B.Tm{j, f}), B.isz(S.loops(B.term(B.Tm{k, x}, B.Tm{j, f}))), b, e)

law fin_f:
  for t: B.Q
  for p: B.Q
  for -b: S.T
  for e: {B.fin(t, p) == Some{b} : Maybe<&2, S.T>}
  And<Finq(t), Finq(p)>

def fin_f(t, p, b, e):
  match t:
    case B.Inf{}:
      none_some(And<Finq(B.Inf{}), Finq(p)>, b, e)
    case B.Kc{k}:
      match p:
        case B.Inf{}:
          none_some(And<Finq(B.Kc{k}), Finq(B.Inf{})>, b, e)
        case B.Kc{j}:
          Conj{Unit{}, Unit{}}
        case B.Tm{j, f}:
          Conj{Unit{}, Unit{}}
    case B.Tm{k, x}:
      match p:
        case B.Inf{}:
          none_some(And<Finq(B.Tm{k, x}), Finq(B.Inf{})>, b, e)
        case B.Kc{j}:
          Conj{Unit{}, Unit{}}
        case B.Tm{j, f}:
          Conj{Unit{}, Unit{}}

law res_some:
  for rr: B.R
  for -b: S.T
  for e: {B.result(rr) == Some{b} : Maybe<&2, S.T>}
  {Some{bterm(rr)} == Some{b} : Maybe<&2, S.T>}

def res_some(rr, b, e):
  match rr:
    case B.R{t, m, g, o}:
      fin_some(t, B.qadd(m, g), b, e)

law res_f3:
  for rr: B.R
  for -b: S.T
  for +e: {B.result(rr) == Some{b} : Maybe<&2, S.T>}
  F3(rr)

def res_f3(rr, b, e):
  match rr:
    case B.R{+t, +m, +g, o}:
      Conj{fst(Finq(t), Finq(B.qadd(m, g)), fin_f(t, B.qadd(m, g), b, e)), Conj{qadd_l(m, g, snd(Finq(t), Finq(B.qadd(m, g)), fin_f(t, B.qadd(m, g), b, e))), qadd_r(m, g, snd(Finq(t), Finq(B.qadd(m, g)), fin_f(t, B.qadd(m, g), b, e)))}}

law time_fin:
  for rr: B.R
  for -x: Nat
  for -y: Nat
  for -z: Nat
  for +d: S.D
  for -v: S.D
  for f: F3(rr)
  for s: SR(rr, x, y, z, d, d, v)
  {Nat.is_le(x, S.said_time(bterm(rr), d)) == True{} : Bool}

def time_fin(rr, x, y, z, d, v, f, s):
  match rr:
    case B.R{+tq, mq, gq, o}:
      match f:
        case Conj{ft, f2}:
          match s:
            case Conj{s1, s2}:
              le_eq_r(x, S.num(S.mean(B.tm(tq), d)), qv(tq, d), tm_qv(tq, d, ft), s1)

law space_fin:
  for rr: B.R
  for -x: Nat
  for -y: Nat
  for +z: Nat
  for +d: S.D
  for -v: S.D
  for f: F3(rr)
  for s: SR(rr, x, y, z, d, d, v)
  {Nat.is_le(Nat.add(S.cells(d), z), S.said_space(bterm(rr), d)) == True{} : Bool}

def space_fin(rr, x, y, z, d, v, f, s):
  match rr:
    case B.R{tq, +mq, +gq, o}:
      match f:
        case Conj{ft, Conj{+fm, +fg}}:
          match s:
            case Conj{s1, Conj{s2, Conj{s3, s4}}}:
              le_eq_r(Nat.add(S.cells(d), z), S.num(S.mean(B.on(S.Add{}, S.Prim{S.Cells{}}, B.tm(B.qadd(mq, gq))), d)), Nat.add(S.num(S.nat(S.cells(d))), S.num(S.mean(B.tm(B.qadd(mq, gq)), d))), on_add_v(S.Prim{S.Cells{}}, B.tm(B.qadd(mq, gq)), d), le_r2(Nat.add(S.cells(d), z), S.num(S.nat(S.cells(d))), S.num(S.mean(B.tm(B.qadd(mq, gq)), d)), S.cells(d), qv(B.qadd(mq, gq), d), num_nat(S.cells(d)), tm_qv(B.qadd(mq, gq), d, qadd_f(mq, gq, fm, fg)), le_add(S.cells(d), S.cells(d), z, qv(B.qadd(mq, gq), d), le_refl(S.cells(d)), le_eq_r(z, qv(B.qadd(mq, gq), d), Nat.add(qv(mq, d), qv(gq, d)), qadd_v(mq, gq, d, qadd_f(mq, gq, fm, fg)), s3))))

# What B.an says of a term run on the datum d itself.
law sound_top:
  for +t: S.T
  for +d: S.D
  for f: F3(B.an(t, B.Ex{B.any()}))
  SR(B.an(t, B.Ex{B.any()}), S.time(t, d), S.made(t, d), S.peak(t, d), d, d, S.mean(t, d))

def sound_top(t, d, f):
  sound(t, S.left(d), False{}, B.Ex{B.any()}, B.any(), d, d, gh_mk(t, S.left(d), B.Ex{B.any()}, d, d, f, Conj{{==}, Conj{Unit{}, Unit{}}}, {==}))

def L.time(t, b, d, e):
  +t1 = t
  +d1 = d
  +e1 = e
  %res_some(B.an(t1, B.Ex{B.any()}), b, e1) : {Nat.is_le(S.time(t1, d1), S.said_time(unsome(_, S.Same{}), d1)) == True{} : Bool}
  time_fin(B.an(t1, B.Ex{B.any()}), S.time(t1, d1), S.made(t1, d1), S.peak(t1, d1), d1, S.mean(t1, d1), res_f3(B.an(t1, B.Ex{B.any()}), b, e1), sound_top(t1, d1, res_f3(B.an(t1, B.Ex{B.any()}), b, e1)))

def L.space(t, b, d, e):
  +t1 = t
  +d1 = d
  +e1 = e
  %res_some(B.an(t1, B.Ex{B.any()}), b, e1) : {Nat.is_le(S.space(t1, d1), S.said_space(unsome(_, S.Same{}), d1)) == True{} : Bool}
  space_fin(B.an(t1, B.Ex{B.any()}), S.time(t1, d1), S.made(t1, d1), S.peak(t1, d1), d1, S.mean(t1, d1), res_f3(B.an(t1, B.Ex{B.any()}), b, e1), sound_top(t1, d1, res_f3(B.an(t1, B.Ex{B.any()}), b, e1)))

# The laws a text states
# ----------------------

# What an expression answers, read as a number.
def N(+e: W.LE, +d: S.D) -> Nat:
  S.num(S.mean(W.lc(e), d))

# A loop whose turn always goes on runs its turn once for each of its
# fuel.
def iterate(+g: S.T, n: S.D, +s: S.D) -> S.D:
  match n:
    case S.Atom{}:
      s
    case S.Pair{a, b}:
      iterate(g, b, S.mean(g, s))

law iter_run:
  for +g: S.T
  for n: S.D
  for -x: S.D
  for -y: S.D
  for +s: S.D
  {iterate(g, n, s) == S.mean.go(S.Iter{S.Both{S.Lit{1n}, g}}, n, S.Pair{S.Pair{x, y}, s}) : S.D}

def iter_run(g, n, x, y, s):
  match n:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      iter_run(g, b, S.Atom{}, S.Atom{}, S.mean(g, s))

law run0:
  for +g: S.T
  for v: S.D
  for +s: S.D
  {iterate(g, v, s) == S.mean.go(S.Iter{S.Both{S.Lit{1n}, g}}, v, S.Pair{v, s}) : S.D}

def run0(g, v, s):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      iter_run(g, S.Pair{a, b}, a, b, s)

# The turn of W.revt.
def gr(f: S.T) -> S.T:
  S.Both{S.Then{S.Left{}, S.Right{}}, S.Both{S.Then{S.Then{S.Left{}, S.Left{}}, f}, S.Right{}}}

law rev_len:
  for +f: S.T
  for n: S.D
  for +acc: S.D
  {S.num(S.right(iterate(gr(f), n, S.Pair{n, acc}))) == Nat.add(S.num(n), S.num(acc)) : Nat}

def rev_len(f, n, acc):
  match n:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      Equal.trans(Nat, S.num(S.right(iterate(gr(f), b, S.Pair{b, S.Pair{S.mean(f, a), acc}}))), Nat.add(S.num(b), 1n+S.num(acc)), 1n+Nat.add(S.num(b), S.num(acc)), rev_len(f, b, S.Pair{S.mean(f, a), acc}), add_succ_r(S.num(b), S.num(acc)))

law revt_len:
  for +f: S.T
  for +v: S.D
  {S.num(S.mean(W.revt(f), v)) == S.num(v) : Nat}

def revt_len(f, v):
  Equal.trans(Nat, S.num(S.mean(W.revt(f), v)), Nat.add(S.num(v), 0n), S.num(v), (%run0(gr(f), v, S.Pair{v, S.Atom{}}) : {S.num(S.right(_)) == Nat.add(S.num(v), 0n) : Nat}; rev_len(f, v, S.Atom{})), add_zero_r(S.num(v)))

# A list mapped is as long as the list.
law map_len:
  for +f: S.T
  for +p: S.T
  for +d: S.D
  {S.num(S.mean(S.Then{p, W.mapt(f)}, d)) == S.num(S.mean(p, d)) : Nat}

def map_len(f, p, d):
  Equal.trans(Nat, S.num(S.mean(S.Then{p, W.mapt(f)}, d)), S.num(S.mean(W.revt(f), S.mean(p, d))), S.num(S.mean(p, d)), revt_len(S.Same{}, S.mean(W.revt(f), S.mean(p, d))), revt_len(f, S.mean(p, d)))

# The sum of a list's numbers.
def sumspec(v: S.D) -> Nat:
  match v:
    case S.Atom{}:
      0n
    case S.Pair{a, b}:
      Nat.add(S.num(a), sumspec(b))

def gs() -> S.T:
  S.Both{S.Then{S.Left{}, S.Right{}}, B.on(S.Add{}, S.Then{S.Left{}, S.Left{}}, S.Right{})}

law sum_run:
  for n: S.D
  for +acc: S.D
  {S.num(S.right(iterate(gs(), n, S.Pair{n, acc}))) == Nat.add(sumspec(n), S.num(acc)) : Nat}

def sum_run(n, acc):
  match n:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      Equal.trans(Nat, S.num(S.right(iterate(gs(), b, S.Pair{b, S.nat(Nat.add(S.num(a), S.num(acc)))}))), Nat.add(sumspec(b), Nat.add(S.num(a), S.num(acc))), Nat.add(Nat.add(S.num(a), sumspec(b)), S.num(acc)), (%num_nat(Nat.add(S.num(a), S.num(acc))) : {S.num(S.right(iterate(gs(), b, S.Pair{b, S.nat(Nat.add(S.num(a), S.num(acc)))}))) == Nat.add(sumspec(b), _) : Nat}; sum_run(b, S.nat(Nat.add(S.num(a), S.num(acc))))), Equal.trans(Nat, Nat.add(sumspec(b), Nat.add(S.num(a), S.num(acc))), Nat.add(S.num(a), Nat.add(sumspec(b), S.num(acc))), Nat.add(Nat.add(S.num(a), sumspec(b)), S.num(acc)), add_left_comm(sumspec(b), S.num(a), S.num(acc)), Equal.sym(Nat, Nat.add(Nat.add(S.num(a), sumspec(b)), S.num(acc)), Nat.add(S.num(a), Nat.add(sumspec(b), S.num(acc))), add_assoc(S.num(a), sumspec(b), S.num(acc)))))

law sum_v:
  for +p: S.T
  for +d: S.D
  {S.num(S.mean(S.Then{p, W.sumt()}, d)) == sumspec(S.mean(p, d)) : Nat}

def sum_v(p, d):
  Equal.trans(Nat, S.num(S.mean(S.Then{p, W.sumt()}, d)), Nat.add(sumspec(S.mean(p, d)), 0n), sumspec(S.mean(p, d)), (%run0(gs(), S.mean(p, d), S.Pair{S.mean(p, d), S.Atom{}}) : {S.num(S.right(_)) == Nat.add(sumspec(S.mean(p, d)), 0n) : Nat}; sum_run(S.mean(p, d), S.Atom{})), add_zero_r(sumspec(S.mean(p, d))))

# A list, each of its members read as a number.
def canon(v: S.D) -> S.D:
  match v:
    case S.Atom{}:
      S.Atom{}
    case S.Pair{a, b}:
      S.Pair{S.nat(S.num(a)), canon(b)}

law sumspec_canon:
  for v: S.D
  {sumspec(canon(v)) == sumspec(v) : Nat}

def sumspec_canon(v):
  match v:
    case S.Atom{}:
      {==}
    case S.Pair{+a, +b}:
      %sumspec_canon(b) : {Nat.add(S.num(S.nat(S.num(a))), sumspec(canon(b))) == Nat.add(S.num(a), _) : Nat}
      %num_nat(S.num(a)) : {Nat.add(S.num(S.nat(S.num(a))), sumspec(canon(b))) == Nat.add(_, sumspec(canon(b))) : Nat}
      {==}

law sum_canon:
  for +v: S.D
  for +w: S.D
  for e: {canon(v) == canon(w) : S.D}
  {sumspec(v) == sumspec(w) : Nat}

def sum_canon(v, w, e):
  %sumspec_canon(w) : {sumspec(v) == _ : Nat}
  %e : {sumspec(v) == sumspec(_) : Nat}
  Equal.sym(Nat, sumspec(canon(v)), sumspec(v), sumspec_canon(v))

law len_v:
  for +p: S.T
  for +d: S.D
  {S.num(S.mean(B.on(S.Add{}, p, S.Drop{}), d)) == S.num(S.mean(p, d)) : Nat}

def len_v(p, d):
  Equal.trans(Nat, S.num(S.mean(B.on(S.Add{}, p, S.Drop{}), d)), Nat.add(S.num(S.mean(p, d)), 0n), S.num(S.mean(p, d)), on_add_v(p, S.Drop{}, d), add_zero_r(S.num(S.mean(p, d))))

law add_sub_cancel:
  for +x: Nat
  for y: Nat
  {Nat.sub(Nat.add(x, y), y) == x : Nat}

def add_sub_cancel(x, y):
  match y:
    case 0n:
      %Equal.sym(Nat, Nat.add(x, 0n), x, add_zero_r(x)) : {Nat.sub(_, 0n) == x : Nat}
      sub_zero(x)
    case 1n++q:
      %Equal.sym(Nat, Nat.add(x, 1n+q), 1n+Nat.add(x, q), add_succ_r(x, q)) : {Nat.sub(_, 1n+q) == x : Nat}
      add_sub_cancel(x, q)

law eq_refl:
  for x: Nat
  {Nat.is_eq(x, x) == True{} : Bool}

def eq_refl(x):
  match x:
    case 0n:
      {==}
    case 1n+p:
      eq_refl(p)

# Two expressions that are the same text are the same.
law eeq_ok:
  for a: W.LE
  for b: W.LE
  for +e: {W.eeq(a, b) == True{} : Bool}
  {a == b : W.LE}

def eeq_ok(a, b, e):
  match a:
    case W.EVar{+x1}:
      match b:
        case W.EVar{+x2}:
          %eq_ok(x1, x2, e) : {W.EVar{x1} == W.EVar{_} : W.LE}
          {==}
        case W.ENum{+x2}:
          ft({W.EVar{x1} == W.ENum{x2} : W.LE}, e)
        case W.EAdd{+x2, +y2}:
          ft({W.EVar{x1} == W.EAdd{x2, y2} : W.LE}, e)
        case W.ESub{+x2, +y2}:
          ft({W.EVar{x1} == W.ESub{x2, y2} : W.LE}, e)
        case W.ENil{}:
          ft({W.EVar{x1} == W.ENil{} : W.LE}, e)
        case W.ECons{+x2, +y2}:
          ft({W.EVar{x1} == W.ECons{x2, y2} : W.LE}, e)
        case W.ESum{+x2}:
          ft({W.EVar{x1} == W.ESum{x2} : W.LE}, e)
        case W.ELen{+x2}:
          ft({W.EVar{x1} == W.ELen{x2} : W.LE}, e)
        case W.EMap{+f2, +x2}:
          ft({W.EVar{x1} == W.EMap{f2, x2} : W.LE}, e)
    case W.ENum{+x1}:
      match b:
        case W.EVar{+x2}:
          ft({W.ENum{x1} == W.EVar{x2} : W.LE}, e)
        case W.ENum{+x2}:
          %eq_ok(x1, x2, e) : {W.ENum{x1} == W.ENum{_} : W.LE}
          {==}
        case W.EAdd{+x2, +y2}:
          ft({W.ENum{x1} == W.EAdd{x2, y2} : W.LE}, e)
        case W.ESub{+x2, +y2}:
          ft({W.ENum{x1} == W.ESub{x2, y2} : W.LE}, e)
        case W.ENil{}:
          ft({W.ENum{x1} == W.ENil{} : W.LE}, e)
        case W.ECons{+x2, +y2}:
          ft({W.ENum{x1} == W.ECons{x2, y2} : W.LE}, e)
        case W.ESum{+x2}:
          ft({W.ENum{x1} == W.ESum{x2} : W.LE}, e)
        case W.ELen{+x2}:
          ft({W.ENum{x1} == W.ELen{x2} : W.LE}, e)
        case W.EMap{+f2, +x2}:
          ft({W.ENum{x1} == W.EMap{f2, x2} : W.LE}, e)
    case W.EAdd{+x1, +y1}:
      match b:
        case W.EVar{+x2}:
          ft({W.EAdd{x1, y1} == W.EVar{x2} : W.LE}, e)
        case W.ENum{+x2}:
          ft({W.EAdd{x1, y1} == W.ENum{x2} : W.LE}, e)
        case W.EAdd{+x2, +y2}:
          %eeq_ok(x1, x2, and_l(W.eeq(x1, x2), W.eeq(y1, y2), e)) : {W.EAdd{x1, y1} == W.EAdd{_, y2} : W.LE}
          %eeq_ok(y1, y2, and_r(W.eeq(x1, x2), W.eeq(y1, y2), e)) : {W.EAdd{x1, y1} == W.EAdd{x1, _} : W.LE}
          {==}
        case W.ESub{+x2, +y2}:
          ft({W.EAdd{x1, y1} == W.ESub{x2, y2} : W.LE}, e)
        case W.ENil{}:
          ft({W.EAdd{x1, y1} == W.ENil{} : W.LE}, e)
        case W.ECons{+x2, +y2}:
          ft({W.EAdd{x1, y1} == W.ECons{x2, y2} : W.LE}, e)
        case W.ESum{+x2}:
          ft({W.EAdd{x1, y1} == W.ESum{x2} : W.LE}, e)
        case W.ELen{+x2}:
          ft({W.EAdd{x1, y1} == W.ELen{x2} : W.LE}, e)
        case W.EMap{+f2, +x2}:
          ft({W.EAdd{x1, y1} == W.EMap{f2, x2} : W.LE}, e)
    case W.ESub{+x1, +y1}:
      match b:
        case W.EVar{+x2}:
          ft({W.ESub{x1, y1} == W.EVar{x2} : W.LE}, e)
        case W.ENum{+x2}:
          ft({W.ESub{x1, y1} == W.ENum{x2} : W.LE}, e)
        case W.EAdd{+x2, +y2}:
          ft({W.ESub{x1, y1} == W.EAdd{x2, y2} : W.LE}, e)
        case W.ESub{+x2, +y2}:
          %eeq_ok(x1, x2, and_l(W.eeq(x1, x2), W.eeq(y1, y2), e)) : {W.ESub{x1, y1} == W.ESub{_, y2} : W.LE}
          %eeq_ok(y1, y2, and_r(W.eeq(x1, x2), W.eeq(y1, y2), e)) : {W.ESub{x1, y1} == W.ESub{x1, _} : W.LE}
          {==}
        case W.ENil{}:
          ft({W.ESub{x1, y1} == W.ENil{} : W.LE}, e)
        case W.ECons{+x2, +y2}:
          ft({W.ESub{x1, y1} == W.ECons{x2, y2} : W.LE}, e)
        case W.ESum{+x2}:
          ft({W.ESub{x1, y1} == W.ESum{x2} : W.LE}, e)
        case W.ELen{+x2}:
          ft({W.ESub{x1, y1} == W.ELen{x2} : W.LE}, e)
        case W.EMap{+f2, +x2}:
          ft({W.ESub{x1, y1} == W.EMap{f2, x2} : W.LE}, e)
    case W.ENil{}:
      match b:
        case W.EVar{+x2}:
          ft({W.ENil{} == W.EVar{x2} : W.LE}, e)
        case W.ENum{+x2}:
          ft({W.ENil{} == W.ENum{x2} : W.LE}, e)
        case W.EAdd{+x2, +y2}:
          ft({W.ENil{} == W.EAdd{x2, y2} : W.LE}, e)
        case W.ESub{+x2, +y2}:
          ft({W.ENil{} == W.ESub{x2, y2} : W.LE}, e)
        case W.ENil{}:
          {==}
        case W.ECons{+x2, +y2}:
          ft({W.ENil{} == W.ECons{x2, y2} : W.LE}, e)
        case W.ESum{+x2}:
          ft({W.ENil{} == W.ESum{x2} : W.LE}, e)
        case W.ELen{+x2}:
          ft({W.ENil{} == W.ELen{x2} : W.LE}, e)
        case W.EMap{+f2, +x2}:
          ft({W.ENil{} == W.EMap{f2, x2} : W.LE}, e)
    case W.ECons{+x1, +y1}:
      match b:
        case W.EVar{+x2}:
          ft({W.ECons{x1, y1} == W.EVar{x2} : W.LE}, e)
        case W.ENum{+x2}:
          ft({W.ECons{x1, y1} == W.ENum{x2} : W.LE}, e)
        case W.EAdd{+x2, +y2}:
          ft({W.ECons{x1, y1} == W.EAdd{x2, y2} : W.LE}, e)
        case W.ESub{+x2, +y2}:
          ft({W.ECons{x1, y1} == W.ESub{x2, y2} : W.LE}, e)
        case W.ENil{}:
          ft({W.ECons{x1, y1} == W.ENil{} : W.LE}, e)
        case W.ECons{+x2, +y2}:
          %eeq_ok(x1, x2, and_l(W.eeq(x1, x2), W.eeq(y1, y2), e)) : {W.ECons{x1, y1} == W.ECons{_, y2} : W.LE}
          %eeq_ok(y1, y2, and_r(W.eeq(x1, x2), W.eeq(y1, y2), e)) : {W.ECons{x1, y1} == W.ECons{x1, _} : W.LE}
          {==}
        case W.ESum{+x2}:
          ft({W.ECons{x1, y1} == W.ESum{x2} : W.LE}, e)
        case W.ELen{+x2}:
          ft({W.ECons{x1, y1} == W.ELen{x2} : W.LE}, e)
        case W.EMap{+f2, +x2}:
          ft({W.ECons{x1, y1} == W.EMap{f2, x2} : W.LE}, e)
    case W.ESum{+x1}:
      match b:
        case W.EVar{+x2}:
          ft({W.ESum{x1} == W.EVar{x2} : W.LE}, e)
        case W.ENum{+x2}:
          ft({W.ESum{x1} == W.ENum{x2} : W.LE}, e)
        case W.EAdd{+x2, +y2}:
          ft({W.ESum{x1} == W.EAdd{x2, y2} : W.LE}, e)
        case W.ESub{+x2, +y2}:
          ft({W.ESum{x1} == W.ESub{x2, y2} : W.LE}, e)
        case W.ENil{}:
          ft({W.ESum{x1} == W.ENil{} : W.LE}, e)
        case W.ECons{+x2, +y2}:
          ft({W.ESum{x1} == W.ECons{x2, y2} : W.LE}, e)
        case W.ESum{+x2}:
          %eeq_ok(x1, x2, e) : {W.ESum{x1} == W.ESum{_} : W.LE}
          {==}
        case W.ELen{+x2}:
          ft({W.ESum{x1} == W.ELen{x2} : W.LE}, e)
        case W.EMap{+f2, +x2}:
          ft({W.ESum{x1} == W.EMap{f2, x2} : W.LE}, e)
    case W.ELen{+x1}:
      match b:
        case W.EVar{+x2}:
          ft({W.ELen{x1} == W.EVar{x2} : W.LE}, e)
        case W.ENum{+x2}:
          ft({W.ELen{x1} == W.ENum{x2} : W.LE}, e)
        case W.EAdd{+x2, +y2}:
          ft({W.ELen{x1} == W.EAdd{x2, y2} : W.LE}, e)
        case W.ESub{+x2, +y2}:
          ft({W.ELen{x1} == W.ESub{x2, y2} : W.LE}, e)
        case W.ENil{}:
          ft({W.ELen{x1} == W.ENil{} : W.LE}, e)
        case W.ECons{+x2, +y2}:
          ft({W.ELen{x1} == W.ECons{x2, y2} : W.LE}, e)
        case W.ESum{+x2}:
          ft({W.ELen{x1} == W.ESum{x2} : W.LE}, e)
        case W.ELen{+x2}:
          %eeq_ok(x1, x2, e) : {W.ELen{x1} == W.ELen{_} : W.LE}
          {==}
        case W.EMap{+f2, +x2}:
          ft({W.ELen{x1} == W.EMap{f2, x2} : W.LE}, e)
    case W.EMap{f1, x1}:
      ft({W.EMap{f1, x1} == b : W.LE}, e)

law saddk_ok:
  for z: Bool
  for +x: W.LE
  for +k: Nat
  for +d: S.D
  for ez: {B.isz(k) == z : Bool}
  {N(W.saddk(z, x, k), d) == Nat.add(N(x, d), S.num(S.nat(k))) : Nat}

def saddk_ok(z, x, k, d, ez):
  match z:
    case True{}:
      %Equal.sym(Nat, k, 0n, isz_ok(k, ez)) : {N(x, d) == Nat.add(N(x, d), S.num(S.nat(_))) : Nat}
      Equal.sym(Nat, Nat.add(N(x, d), 0n), N(x, d), add_zero_r(N(x, d)))
    case False{}:
      on_add_v(W.lc(x), S.Lit{k}, d)

# Each rule keeps what its expression answers.
law sadd_ok:
  for +a: W.LE
  for b: W.LE
  for +d: S.D
  {N(W.sadd(a, b), d) == Nat.add(N(a, d), N(b, d)) : Nat}

def sadd_ok(a, b, d):
  match b:
    case W.ENum{+k}:
      saddk_ok(B.isz(k), a, k, d, {==})
    case W.EVar{+x}:
      on_add_v(W.lc(a), W.lc(W.EVar{x}), d)
    case W.EAdd{+x, +y}:
      on_add_v(W.lc(a), W.lc(W.EAdd{x, y}), d)
    case W.ESub{+x, +y}:
      on_add_v(W.lc(a), W.lc(W.ESub{x, y}), d)
    case W.ENil{}:
      on_add_v(W.lc(a), W.lc(W.ENil{}), d)
    case W.ECons{+x, +y}:
      on_add_v(W.lc(a), W.lc(W.ECons{x, y}), d)
    case W.ESum{+x}:
      on_add_v(W.lc(a), W.lc(W.ESum{x}), d)
    case W.ELen{+x}:
      on_add_v(W.lc(a), W.lc(W.ELen{x}), d)
    case W.EMap{+f, +x}:
      on_add_v(W.lc(a), W.lc(W.EMap{f, x}), d)

law ssubk_ok:
  for same: Bool
  for +a: W.LE
  for +b: W.LE
  for +y: W.LE
  for +d: S.D
  for +ef: {W.eeq(b, y) == same : Bool}
  {N(W.ssubk(same, a, b, y), d) == Nat.sub(N(W.EAdd{a, b}, d), N(y, d)) : Nat}

def ssubk_ok(same, a, b, y, d, ef):
  match same:
    case True{}:
      %eeq_ok(b, y, ef) : {N(a, d) == Nat.sub(N(W.EAdd{a, b}, d), N(_, d)) : Nat}
      %Equal.sym(Nat, N(W.EAdd{a, b}, d), Nat.add(N(a, d), N(b, d)), on_add_v(W.lc(a), W.lc(b), d)) : {N(a, d) == Nat.sub(_, N(b, d)) : Nat}
      Equal.sym(Nat, Nat.sub(Nat.add(N(a, d), N(b, d)), N(b, d)), N(a, d), add_sub_cancel(N(a, d), N(b, d)))
    case False{}:
      on_sub_v(W.lc(W.EAdd{a, b}), W.lc(y), d)

law ssub_ok:
  for a: W.LE
  for +b: W.LE
  for +d: S.D
  {N(W.ssub(a, b), d) == Nat.sub(N(a, d), N(b, d)) : Nat}

def ssub_ok(a, b, d):
  match a:
    case W.EAdd{+x, +y}:
      ssubk_ok(W.eeq(y, b), x, y, b, d, {==})
    case W.EVar{+x}:
      on_sub_v(W.lc(W.EVar{x}), W.lc(b), d)
    case W.ENum{+x}:
      on_sub_v(W.lc(W.ENum{x}), W.lc(b), d)
    case W.ESub{+x, +y}:
      on_sub_v(W.lc(W.ESub{x, y}), W.lc(b), d)
    case W.ENil{}:
      on_sub_v(W.lc(W.ENil{}), W.lc(b), d)
    case W.ECons{+x, +y}:
      on_sub_v(W.lc(W.ECons{x, y}), W.lc(b), d)
    case W.ESum{+x}:
      on_sub_v(W.lc(W.ESum{x}), W.lc(b), d)
    case W.ELen{+x}:
      on_sub_v(W.lc(W.ELen{x}), W.lc(b), d)
    case W.EMap{+f, +x}:
      on_sub_v(W.lc(W.EMap{f, x}), W.lc(b), d)

law ssum_ok:
  for l: W.LE
  for +d: S.D
  {N(W.ssum(l), d) == sumspec(S.mean(W.lc(l), d)) : Nat}

def ssum_ok(l, d):
  match l:
    case W.ENil{}:
      {==}
    case W.ECons{+x, +y}:
      %ssum_ok(y, d) : {N(W.sadd(x, W.ssum(y)), d) == Nat.add(N(x, d), _) : Nat}
      sadd_ok(x, W.ssum(y), d)
    case W.EVar{+x}:
      sum_v(W.lc(W.EVar{x}), d)
    case W.ENum{+x}:
      sum_v(W.lc(W.ENum{x}), d)
    case W.EAdd{+x, +y}:
      sum_v(W.lc(W.EAdd{x, y}), d)
    case W.ESub{+x, +y}:
      sum_v(W.lc(W.ESub{x, y}), d)
    case W.ESum{+x}:
      sum_v(W.lc(W.ESum{x}), d)
    case W.ELen{+x}:
      sum_v(W.lc(W.ELen{x}), d)
    case W.EMap{+f, +x}:
      sum_v(W.lc(W.EMap{f, x}), d)

law slen_ok:
  for l: W.LE
  for +d: S.D
  {N(W.slen(l), d) == S.num(S.mean(W.lc(l), d)) : Nat}

def slen_ok(l, d):
  match l:
    case W.ENil{}:
      {==}
    case W.EMap{+f, +x}:
      Equal.trans(Nat, N(W.slen(x), d), S.num(S.mean(W.lc(x), d)), S.num(S.mean(W.lc(W.EMap{f, x}), d)), slen_ok(x, d), Equal.sym(Nat, S.num(S.mean(S.Then{W.lc(x), W.mapt(f)}, d)), S.num(S.mean(W.lc(x), d)), map_len(f, W.lc(x), d)))
    case W.EVar{+x}:
      len_v(W.lc(W.EVar{x}), d)
    case W.ENum{+x}:
      len_v(W.lc(W.ENum{x}), d)
    case W.EAdd{+x, +y}:
      len_v(W.lc(W.EAdd{x, y}), d)
    case W.ESub{+x, +y}:
      len_v(W.lc(W.ESub{x, y}), d)
    case W.ECons{+x, +y}:
      len_v(W.lc(W.ECons{x, y}), d)
    case W.ESum{+x}:
      len_v(W.lc(W.ESum{x}), d)
    case W.ELen{+x}:
      len_v(W.lc(W.ELen{x}), d)

# What making an expression simpler keeps: read as a number, the number;
# read as a list, each of its numbers.
def NormOk(+e: W.LE, s: Bool, +d: S.D) -> Type:
  match s:
    case True{}:
      {N(W.norm(e, True{}), d) == N(e, d) : Nat}
    case False{}:
      {canon(S.mean(W.lc(W.norm(e, False{})), d)) == canon(S.mean(W.lc(e), d)) : S.D}

law norm_ok:
  for e: W.LE
  for s: Bool
  for +d: S.D
  NormOk(e, s, d)

def norm_ok(e, s, d):
  match e:
    case W.EVar{i}:
      match s:
        case True{}:
          {==}
        case False{}:
          {==}
    case W.ENum{k}:
      match s:
        case True{}:
          {==}
        case False{}:
          {==}
    case W.EAdd{+a, +b}:
      match s:
        case True{}:
          %Equal.sym(Nat, N(W.EAdd{a, b}, d), Nat.add(N(a, d), N(b, d)), on_add_v(W.lc(a), W.lc(b), d)) : {N(W.sadd(W.norm(a, True{}), W.norm(b, True{})), d) == _ : Nat}
          %norm_ok(a, True{}, d) : {N(W.sadd(W.norm(a, True{}), W.norm(b, True{})), d) == Nat.add(_, N(b, d)) : Nat}
          %norm_ok(b, True{}, d) : {N(W.sadd(W.norm(a, True{}), W.norm(b, True{})), d) == Nat.add(N(W.norm(a, True{}), d), _) : Nat}
          sadd_ok(W.norm(a, True{}), W.norm(b, True{}), d)
        case False{}:
          {==}
    case W.ESub{+a, +b}:
      match s:
        case True{}:
          %Equal.sym(Nat, N(W.ESub{a, b}, d), Nat.sub(N(a, d), N(b, d)), on_sub_v(W.lc(a), W.lc(b), d)) : {N(W.ssub(W.norm(a, True{}), W.norm(b, True{})), d) == _ : Nat}
          %norm_ok(a, True{}, d) : {N(W.ssub(W.norm(a, True{}), W.norm(b, True{})), d) == Nat.sub(_, N(b, d)) : Nat}
          %norm_ok(b, True{}, d) : {N(W.ssub(W.norm(a, True{}), W.norm(b, True{})), d) == Nat.sub(N(W.norm(a, True{}), d), _) : Nat}
          ssub_ok(W.norm(a, True{}), W.norm(b, True{}), d)
        case False{}:
          {==}
    case W.ENil{}:
      match s:
        case True{}:
          {==}
        case False{}:
          {==}
    case W.ECons{+a, +l}:
      match s:
        case True{}:
          {==}
        case False{}:
          %norm_ok(a, True{}, d) : {S.Pair{S.nat(N(W.norm(a, True{}), d)), canon(S.mean(W.lc(W.norm(l, False{})), d))} == S.Pair{S.nat(_), canon(S.mean(W.lc(l), d))} : S.D}
          %norm_ok(l, False{}, d) : {S.Pair{S.nat(N(W.norm(a, True{}), d)), canon(S.mean(W.lc(W.norm(l, False{})), d))} == S.Pair{S.nat(N(W.norm(a, True{}), d)), _} : S.D}
          {==}
    case W.ESum{+l}:
      match s:
        case True{}:
          Equal.trans(Nat, N(W.ssum(W.norm(l, False{})), d), sumspec(S.mean(W.lc(W.norm(l, False{})), d)), N(W.ESum{l}, d), ssum_ok(W.norm(l, False{}), d), Equal.trans(Nat, sumspec(S.mean(W.lc(W.norm(l, False{})), d)), sumspec(S.mean(W.lc(l), d)), N(W.ESum{l}, d), sum_canon(S.mean(W.lc(W.norm(l, False{})), d), S.mean(W.lc(l), d), norm_ok(l, False{}, d)), Equal.sym(Nat, N(W.ESum{l}, d), sumspec(S.mean(W.lc(l), d)), sum_v(W.lc(l), d))))
        case False{}:
          {==}
    case W.ELen{+l}:
      match s:
        case True{}:
          Equal.trans(Nat, N(W.slen(l), d), S.num(S.mean(W.lc(l), d)), N(W.ELen{l}, d), slen_ok(l, d), Equal.sym(Nat, N(W.ELen{l}, d), S.num(S.mean(W.lc(l), d)), len_v(W.lc(l), d)))
        case False{}:
          {==}
    case W.EMap{f, l}:
      match s:
        case True{}:
          {==}
        case False{}:
          {==}

# A law that is proved is true of every datum.
law prove_ok:
  for +l: W.LE
  for +r: W.LE
  for +d: S.D
  for e: {W.prove(l, r) == True{} : Bool}
  {S.yes(S.mean(W.lawt(l, r), d)) == True{} : Bool}

def prove_ok(l, r, d, e):
  %norm_ok(l, True{}, d) : {S.yes(S.truth(Nat.is_eq(_, N(r, d)))) == True{} : Bool}
  %norm_ok(r, True{}, d) : {S.yes(S.truth(Nat.is_eq(N(W.norm(l, True{}), d), _))) == True{} : Bool}
  %eeq_ok(W.norm(l, True{}), W.norm(r, True{}), e) : {S.yes(S.truth(Nat.is_eq(N(W.norm(l, True{}), d), N(_, d)))) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_eq(N(W.norm(l, True{}), d), N(W.norm(l, True{}), d)), True{}, eq_refl(N(W.norm(l, True{}), d))) : {S.yes(S.truth(_)) == True{} : Bool}
  {==}

law all_ok:
  for cs: List<&2, W.Claim>
  for k: Nat
  for +d: S.D
  for +e: {W.okall(cs) == True{} : Bool}
  {S.yes(S.mean(S.claim(W.terms(cs), k), d)) == True{} : Bool}

def all_ok(cs, k, d, e):
  match cs:
    case Nil{}:
      {==}
    case Con{c, +rest}:
      match c:
        case W.Claim{nm, +l, +r}:
          match k:
            case 0n:
              prove_ok(l, r, d, and_l(W.prove(l, r), W.okall(rest), e))
            case 1n+j:
              all_ok(rest, j, d, and_r(W.prove(l, r), W.okall(rest), e))

def isdone(r: Result<&2, &2, String, S.Built>) -> Bool:
  match r:
    case Fail{x}:
      False{}
    case Done{b}:
      True{}

def undone(r: Result<&2, &2, String, S.Built>, dflt: S.Built) -> S.Built:
  match r:
    case Fail{x}:
      dflt
    case Done{b}:
      b

law done_is:
  for -r: Result<&2, &2, String, S.Built>
  for -b: S.Built
  for e: {r == Done{b} : Result<&2, &2, String, S.Built>}
  {isdone(r) == True{} : Bool}

def done_is(r, b, e):
  %Equal.sym(Result<&2, &2, String, S.Built>, r, Done{b}, e) : {isdone(_) == True{} : Bool}
  {==}

law seal2_laws:
  for ok: Bool
  for bd: Maybe<&2, S.T>
  for -st: S.T
  for +cs: List<&2, W.Claim>
  for -b: S.Built
  for k: Nat
  for +d: S.D
  for h: {W.okall(cs) == ok : Bool}
  for e: {W.seal2(ok, bd, st, cs) == Done{b} : Result<&2, &2, String, S.Built>}
  {S.yes(S.mean(S.claim(S.laws(b), k), d)) == True{} : Bool}

def seal2_laws(ok, bd, st, cs, b, k, d, h, e):
  match ok:
    case False{}:
      ft({S.yes(S.mean(S.claim(S.laws(b), k), d)) == True{} : Bool}, done_is(W.seal2(False{}, bd, st, cs), b, e))
    case True{}:
      match bd:
        case None{}:
          ft({S.yes(S.mean(S.claim(S.laws(b), k), d)) == True{} : Bool}, done_is(W.seal2(True{}, None{}, st, cs), b, e))
        case Some{c}:
          %e : {S.yes(S.mean(S.claim(S.laws(undone(_, S.Built{S.Same{}, []})), k), d)) == True{} : Bool}
          all_ok(cs, k, d, h)

law seal_laws:
  for res: Result<&2, &2, String, W.Prog>
  for -b: S.Built
  for k: Nat
  for +d: S.D
  for e: {W.seal(res) == Done{b} : Result<&2, &2, String, S.Built>}
  {S.yes(S.mean(S.claim(S.laws(b), k), d)) == True{} : Bool}

def seal_laws(res, b, k, d, e):
  match res:
    case Fail{x}:
      ft({S.yes(S.mean(S.claim(S.laws(b), k), d)) == True{} : Bool}, done_is(W.seal(Fail{x}), b, e))
    case Done{p}:
      match p:
        case W.Prog{+st, +cs}:
          seal2_laws(W.okall(cs), B.bound(st), st, cs, b, k, d, {==}, e)

def L.lawful(text, b, k, d, e):
  +d1 = d
  seal_laws(X.parse(text), b, k, d1, e)

law seal2_bd:
  for ok: Bool
  for bd: Maybe<&2, S.T>
  for -st: S.T
  for -cs: List<&2, W.Claim>
  for -b: S.Built
  for h: {bd == B.bound(st) : Maybe<&2, S.T>}
  for e: {W.seal2(ok, bd, st, cs) == Done{b} : Result<&2, &2, String, S.Built>}
  exs c: S.T
  {I.bound(S.step(b)) == Some{c} : Maybe<&2, S.T>}

def seal2_bd(ok, bd, st, cs, b, h, e):
  match ok:
    case False{}:
      (S.Same{}, ft({I.bound(S.step(b)) == Some{S.Same{}} : Maybe<&2, S.T>}, done_is(W.seal2(False{}, bd, st, cs), b, e)))
    case True{}:
      match bd:
        case None{}:
          (S.Same{}, ft({I.bound(S.step(b)) == Some{S.Same{}} : Maybe<&2, S.T>}, done_is(W.seal2(True{}, None{}, st, cs), b, e)))
        case Some{+c}:
          (c, (%e : {I.bound(S.step(undone(_, S.Built{S.Same{}, []}))) == Some{c} : Maybe<&2, S.T>}; Equal.sym(Maybe<&2, S.T>, Some{c}, B.bound(st), h)))

law seal_bd:
  for res: Result<&2, &2, String, W.Prog>
  for -b: S.Built
  for e: {W.seal(res) == Done{b} : Result<&2, &2, String, S.Built>}
  exs c: S.T
  {I.bound(S.step(b)) == Some{c} : Maybe<&2, S.T>}

def seal_bd(res, b, e):
  match res:
    case Fail{x}:
      (S.Same{}, ft({I.bound(S.step(b)) == Some{S.Same{}} : Maybe<&2, S.T>}, done_is(W.seal(Fail{x}), b, e)))
    case Done{p}:
      match p:
        case W.Prog{+st, +cs}:
          seal2_bd(W.okall(cs), B.bound(st), st, cs, b, {==}, e)

def L.bounded(text, b, e):
  seal_bd(X.parse(text), b, e)
