import Base
import ./Spec.bend as S
import ./Bench.bend as B
import ./impl/Newtel.bend as I

# The judge's command: the benchmark programs of Bench.bend through the
# implementation, by the names LAWS.bend asks of it and by nothing else.
# README.md says what a judge does with it. Built by impl/build.sh:
#
#   bend Judge.bend -o impl/bin/judge
#
#   judge one   PROGRAM SIZE [SIZE]   the answer, by I.one
#   judge many  PROGRAM SIZE [SIZE]   the answer, by I.many
#   judge bound PROGRAM SIZE [SIZE]   the bound, computed and not run
#   judge cost  PROGRAM SIZE [SIZE]   the steps and cells of the counted run
#
#   counter N     add N to 0                             answer: the total
#   gcd K         gcd of (fib(K + 1), fib(K))            answer: it
#   gcdmod K      the same, the remainder by a loop      answer: it
#   sumlist N     the sum of N numbers, 1000 each        answer: it
#   loop N        N turns that each add 2                answer: 2 * N
#   maptree K M   tri of each of 2^K leaves, each M      answer: the nodes of the tree answered
#   sumrange K N  tri(N) + ... + tri(N + 2^K - 1)        answer: it
#
# It prints one line (`answer A`, `bound STEPS CELLS`, `no bound` or
# `cost STEPS CELLS`), then `ms E`: the milliseconds that line took, the
# making of the input and of the code included, the process's start not.
#
# This file is the human's. It is the only thing here with effects.

type Prog is Data:
  Counter{}
  Gcd{}
  Gcdmod{}
  Sumlist{}
  Loop{}
  Maptree{}
  Sumrange{}
  Other{}

def prog.if(hit: Bool, p: Prog, rest: Prog) -> Prog:
  match hit:
    case True{}:
      p
    case False{}:
      rest

def prog(+name: String) -> Prog:
  prog.if(String.eq(name, "counter"), Counter{},
    prog.if(String.eq(name, "gcd"), Gcd{},
      prog.if(String.eq(name, "gcdmod"), Gcdmod{},
        prog.if(String.eq(name, "sumlist"), Sumlist{},
          prog.if(String.eq(name, "loop"), Loop{},
            prog.if(String.eq(name, "maptree"), Maptree{},
              prog.if(String.eq(name, "sumrange"), Sumrange{}, Other{})))))))

# The program, as Bench.bend has it. Its first size is in the term only
# for the two trees, which are that deep.
def term(p: Prog, k: Nat) -> S.T:
  match p:
    case Counter{}:
      B.counter()
    case Gcd{}:
      B.gcd()
    case Gcdmod{}:
      B.gcdmod()
    case Sumlist{}:
      B.sumlist()
    case Loop{}:
      B.loop()
    case Maptree{}:
      B.maptree(k)
    case Sumrange{}:
      B.sumrange(k)
    case Other{}:
      S.Same{}

# What of the answer (state', output) is shown: the output as a number,
# or, for a tree, its nodes.
def shown(p: Prog) -> S.T:
  match p:
    case Maptree{}:
      S.Then{S.Right{}, S.Prim{S.Nodes{}}}
    case _:
      S.Right{}

# The inputs of Bench.bend, made with the implementation's own names.
def reps(n: Nat, +x: I.Val) -> I.Val:
  match n:
    case 0n:
      I.num(0n)
    case 1n+m:
      I.pair(x, reps(m, x))

def fulls(+k: Nat, +x: I.Val) -> I.Val:
  match k:
    case 0n:
      x
    case 1n+j:
      I.pair(fulls(j, x), fulls(j, x))

def input(p: Prog, +a: Nat, b: Nat) -> I.Val:
  match p:
    case Counter{}:
      I.num(a)
    case Gcd{}:
      I.pair(I.num(B.fib(1n+a)), I.num(B.fib(a)))
    case Gcdmod{}:
      I.pair(I.num(B.fib(1n+a)), I.num(B.fib(a)))
    case Sumlist{}:
      reps(a, I.num(1000n))
    case Loop{}:
      I.num(a)
    case Maptree{}:
      fulls(a, I.num(b))
    case Sumrange{}:
      I.num(b)
    case Other{}:
      I.num(0n)

# The first call of a session: on (the atom, input).
def first(i: I.Val) -> I.Val:
  I.pair(I.num(0n), i)

def said(mb: Maybe<&2, S.T>, v: I.Val) -> String:
  match mb:
    case None{}:
      "no bound"
    case Some{b}:
      +r = I.one(I.compile(b), v)
      "bound " ++ Nat.show(I.nat(I.one(I.compile(S.Left{}), r))) ++ " " ++ Nat.show(I.nat(I.one(I.compile(S.Right{}), r)))

def counted(+t: S.T, +v: I.Val) -> String:
  "cost " ++ Nat.show(I.steps(t, v)) ++ " " ++ Nat.show(I.cells(t, v))

type Mode is Data:
  One{}
  Many{}
  Bound{}
  Cost{}
  Bad{}

def mode.if(hit: Bool, m: Mode, rest: Mode) -> Mode:
  match hit:
    case True{}:
      m
    case False{}:
      rest

def mode(+name: String) -> Mode:
  mode.if(String.eq(name, "one"), One{},
    mode.if(String.eq(name, "many"), Many{},
      mode.if(String.eq(name, "bound"), Bound{},
        mode.if(String.eq(name, "cost"), Cost{}, Bad{}))))

def line(m: Mode, +p: Prog, +a: Nat, b: Nat) -> String:
  match m:
    case One{}:
      "answer " ++ Nat.show(I.nat(I.one(I.compile(S.Then{term(p, a), shown(p)}), first(input(p, a, b)))))
    case Many{}:
      "answer " ++ Nat.show(I.nat(I.many(I.compile(S.Then{term(p, a), shown(p)}), first(input(p, a, b)))))
    case Bound{}:
      said(I.bound(term(p, a)), first(input(p, a, b)))
    case Cost{}:
      counted(term(p, a), first(input(p, a, b)))
    case Bad{}:
      "usage: judge one|many|bound|cost PROGRAM SIZE [SIZE]"

def size(r: Maybe<&2, Nat>) -> Nat:
  match r:
    case None{}:
      0n
    case Some{n}:
      n

def second(rest: List<String>) -> Nat:
  match rest:
    case Nil{}:
      0n
    case Con{b, more}:
      size(Nat.read(b))

def start(args: List<String>) -> IO(Unit):
  match args:
    case Con{self, Con{m, Con{name, Con{a, rest}}}}:
      do IO<Unit>:
        t0 : Nat <- IO.now()
        IO.print(line(mode(m), prog(name), size(Nat.read(a)), second(rest)))
        t1 : Nat <- IO.now()
        IO.print("ms " ++ Nat.show(Nat.sub(t1, t0)))
    case _:
      IO.print("usage: judge one|many|bound|cost PROGRAM SIZE [SIZE]")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    start(args)
