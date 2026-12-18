import Base
import ../Spec.bend as S
import ./Newtel.bend as I
import ./Surface.bend as X

# The command: a text of the surface language, run as a session.
#
#   newtel FILE [--bound] [--budget STEPS CELLS] [--check]
#
# It builds FILE (I.build: the step has a bound and each law is proved, or
# the text is refused with a line that says why, and a failing status).
# Then it reads a datum from each line of its input, calls the step on
# (state, input), prints the output on a line and keeps the state, from
# the atom.
#
#   --bound    before each step, print `bound STEPS CELLS`: what the
#              step's bound says of (state, input), computed, not run
#   --budget   refuse a step whose bound is over STEPS or over CELLS: it
#              prints `refused STEPS CELLS`, and the state stays
#   --check    build only: print `accepted` and read no input
#
# This file is the only thing of the implementation with effects.

# Data, read and shown
# --------------------

type DR is Data:
  DOk{v: I.Val}
  DErr{}

def dpair(a: DR, b: DR) -> DR:
  match a:
    case DErr{}:
      DErr{}
    case DOk{x}:
      match b:
        case DErr{}:
          DErr{}
        case DOk{y}:
          DOk{I.pair(x, y)}

# A datum: 12, (a, b) or [a, b, c].
def dv(sx: X.SX) -> DR:
  match sx:
    case X.XSym{s}:
      DErr{}
    case X.XNum{n}:
      DOk{I.num(n)}
    case X.XEnd{}:
      DOk{I.num(0n)}
    case X.XRow{h, t}:
      dpair(dv(h), dv(t))
    case X.XCon{a, r}:
      match r:
        case X.XCon{b, r2}:
          match r2:
            case X.XEnd{}:
              dpair(dv(a), dv(b))
            case _:
              DErr{}
        case _:
          DErr{}

type Dat is Data:
  Blank{}
  Bad{}
  Good{v: I.Val}

def dat1(r: DR) -> Dat:
  match r:
    case DErr{}:
      Bad{}
    case DOk{v}:
      Good{v}

def datk(r: Result<&2, &2, String, X.SX>) -> Dat:
  match r:
    case Fail{e}:
      Bad{}
    case Done{fs}:
      match fs:
        case X.XEnd{}:
          Blank{}
        case X.XCon{d, rest}:
          match rest:
            case X.XEnd{}:
              dat1(dv(d))
            case _:
              Bad{}
        case _:
          Bad{}

def datum(line: String) -> Dat:
  datk(X.forms(line))

def show(v: I.Val) -> String:
  match v:
    case I.Num{n}:
      Nat.show(n)
    case I.Cons{len, nodes, cells, a, b}:
      "(" ++ show(a) ++ ", " ++ show(b) ++ ")"

# A step
# ------

type Cfg is Data:
  Cfg{code: I.Code, bcode: I.Code, says: Bool, cap: Bool, steps: Nat, cells: Nat}

# The two numbers a bound answers, as Judge.bend reads them.
def said(+r: I.Val) -> Nat & Nat:
  (I.nat(I.one(I.compile(S.Left{}), r)), I.nat(I.one(I.compile(S.Right{}), r)))

def fin(+r: I.Val) -> IO(I.Val):
  do IO<I.Val>:
    IO.print(show(I.one(I.compile(S.Right{}), r)))
    return I.one(I.compile(S.Left{}), r)

def run(code: I.Code, x: I.Val) -> IO(I.Val):
  fin(I.many(code, x))

def over(cap: Bool, +s: Nat, +c: Nat, +ms: Nat, +mc: Nat) -> Bool:
  match cap:
    case False{}:
      False{}
    case True{}:
      Bool.or(Nat.is_lt(ms, s), Nat.is_lt(mc, c))

def gate(stop: Bool, says: Bool, +s: Nat, +c: Nat, code: I.Code, x: I.Val, state: I.Val) -> IO(I.Val):
  match stop:
    case True{}:
      do IO<I.Val>:
        IO.print("refused " ++ Nat.show(s) ++ " " ++ Nat.show(c))
        return state
    case False{}:
      match says:
        case True{}:
          do IO<I.Val>:
            IO.print("bound " ++ Nat.show(s) ++ " " ++ Nat.show(c))
            run(code, x)
        case False{}:
          run(code, x)

def gated(sc: Nat & Nat, says: Bool, cap: Bool, ms: Nat, mc: Nat, code: I.Code, x: I.Val, state: I.Val) -> IO(I.Val):
  match sc:
    case (+s, +c):
      gate(over(cap, s, c, ms, mc), says, s, c, code, x, state)

def turn2(need: Bool, code: I.Code, bcode: I.Code, says: Bool, cap: Bool, ms: Nat, mc: Nat, +state: I.Val, +v: I.Val) -> IO(I.Val):
  match need:
    case False{}:
      run(code, I.pair(state, v))
    case True{}:
      gated(said(I.one(bcode, I.pair(state, v))), says, cap, ms, mc, code, I.pair(state, v), state)

def turn(cfg: Cfg, state: I.Val, v: I.Val) -> IO(I.Val):
  match cfg:
    case Cfg{code, bcode, +says, +cap, ms, mc}:
      turn2(Bool.or(says, cap), code, bcode, says, cap, ms, mc, state, v)

def line(d: Dat, cfg: Cfg, state: I.Val) -> IO(I.Val):
  match d:
    case Blank{}:
      IO.pure(I.Val, state)
    case Bad{}:
      IO.die(I.Val, 1, "newtel: not a datum: write 12, (a, b) or [a, b, c], each number under 2^48")
    case Good{v}:
      turn(cfg, state, v)

def lines(ls: List<&2, String>, +cfg: Cfg, state: I.Val) -> IO(I.Val):
  match ls:
    case Nil{}:
      IO.pure(I.Val, state)
    case Con{l, rest}:
      IO.bind(I.Val, I.Val, line(datum(l), cfg, state), s2 => lines(rest, cfg, s2))

# Input
# -----

def isnl(c: Char) -> Bool:
  U32.is_eq(Char.to_u32(c), 10)

def keep(nl: Bool, c: Char, acc: String) -> String:
  match nl:
    case True{}:
      ""
    case False{}:
      SCon{c, acc}

def wholek(nl: Bool, acc: String, rest: List<&2, String>) -> List<&2, String>:
  match nl:
    case True{}:
      Con{String.reverse(acc), rest}
    case False{}:
      rest

# The whole lines of a piece of input, and what is left after the last.
def whole(s: String, +acc: String) -> List<&2, String>:
  match s:
    case SNil{}:
      []
    case SCon{+c, t}:
      wholek(isnl(c), acc, whole(t, keep(isnl(c), c, acc)))

def left(s: String, acc: String) -> String:
  match s:
    case SNil{}:
      String.reverse(acc)
    case SCon{+c, t}:
      left(t, keep(isnl(c), c, acc))

def last(pending: String) -> List<&2, String>:
  match pending:
    case SNil{}:
      []
    case SCon{c, t}:
      [SCon{c, t}]

def done(f: File, u: I.Val) -> IO(Unit):
  File.close(f)

# The session: piece by piece of the input, as it comes.
def feed(fuel: Nat, +cfg: Cfg, +pending: String, state: I.Val, fr: File & Result<&1, &1, U32 & String, String>) -> IO(Unit):
  match fuel:
    case 0n:
      IO.die(Unit, 1, "newtel: the input is too long")
    case 1n+k:
      match fr:
        case (f, r):
          match r:
            case Fail{(code, m)}:
              IO.die(Unit, 1, "newtel: input: " ++ m)
            case Done{s}:
              match s:
                case SNil{}:
                  IO.bind(I.Val, Unit, lines(last(pending), cfg, state), done(f))
                case SCon{+c, +t}:
                  IO.bind(I.Val, Unit, lines(whole(SCon{c, t}, String.reverse(pending)), cfg, state), s2 =>
                    IO.bind(File & Result<&1, &1, U32 & String, String>, Unit, File.read(f, 65536), feed(k, cfg, left(SCon{c, t}, String.reverse(pending)), s2)))

# The text of a file.
def slurp(fuel: Nat, acc: String, fr: File & Result<&1, &1, U32 & String, String>) -> IO(String):
  match fuel:
    case 0n:
      IO.die(String, 1, "newtel: the text is too long")
    case 1n+k:
      match fr:
        case (f, r):
          match r:
            case Fail{(code, m)}:
              IO.die(String, 1, "newtel: " ++ m)
            case Done{s}:
              match s:
                case SNil{}:
                  do IO<String>:
                    File.close(f)
                    return acc
                case SCon{c, t}:
                  IO.bind(File & Result<&1, &1, U32 & String, String>, String, File.read(f, 65536), slurp(k, acc ++ SCon{c, t}))

# The command line
# ----------------

type Opt is Data:
  Opt{ok: Bool, says: Bool, check: Bool, cap: Bool, nums: List<&2, Nat>}

def optn(r: Maybe<&2, Nat>, o: Opt) -> Opt:
  match r:
    case None{}:
      match o:
        case Opt{ok, says, check, cap, nums}:
          Opt{False{}, says, check, cap, nums}
    case Some{n}:
      match o:
        case Opt{ok, says, check, cap, nums}:
          Opt{ok, says, check, cap, Con{n, nums}}

def opt1(b: Bool, k: Bool, g: Bool, +a: String, o: Opt) -> Opt:
  match b:
    case True{}:
      match o:
        case Opt{ok, says, check, cap, nums}:
          Opt{ok, True{}, check, cap, nums}
    case False{}:
      match k:
        case True{}:
          match o:
            case Opt{ok, says, check, cap, nums}:
              Opt{ok, says, True{}, cap, nums}
        case False{}:
          match g:
            case True{}:
              match o:
                case Opt{ok, says, check, cap, nums}:
                  Opt{ok, says, check, True{}, nums}
            case False{}:
              optn(Nat.read(a), o)

def opts(args: List<String>) -> Opt:
  match args:
    case Nil{}:
      Opt{True{}, False{}, False{}, False{}, []}
    case Con{+a, rest}:
      opt1(String.eq(a, "--bound"), String.eq(a, "--check"), String.eq(a, "--budget"), a, opts(rest))

def usage() -> String:
  "usage: newtel FILE [--bound] [--budget STEPS CELLS] [--check] < LINES"

def bcode(mb: Maybe<&2, S.T>) -> I.Code:
  match mb:
    case None{}:
      I.compile(S.Both{S.Drop{}, S.Drop{}})
    case Some{b}:
      I.compile(b)

def session(+t: S.T, says: Bool, cap: Bool, ms: Nat, mc: Nat) -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open("/dev/stdin", "r"))
    IO.bind(File & Result<&1, &1, U32 & String, String>, Unit, File.read(f, 65536),
      feed(Nat.mul(4294967295n, 65535n), Cfg{I.compile(t), bcode(I.bound(t)), says, cap, ms, mc}, "", I.num(0n)))

def go(check: Bool, t: S.T, says: Bool, cap: Bool, ms: Nat, mc: Nat) -> IO(Unit):
  match check:
    case True{}:
      IO.print("accepted")
    case False{}:
      session(t, says, cap, ms, mc)

def built(r: Result<&2, &2, String, S.Built>, says: Bool, check: Bool, cap: Bool, ms: Nat, mc: Nat) -> IO(Unit):
  match r:
    case Fail{e}:
      IO.die(Unit, 1, "newtel: refused: " ++ e)
    case Done{b}:
      go(check, S.step(b), says, cap, ms, mc)

def withtext(text: String, o: Opt) -> IO(Unit):
  match o:
    case Opt{ok, says, check, cap, nums}:
      match ok:
        case False{}:
          IO.die(Unit, 2, usage())
        case True{}:
          match cap:
            case False{}:
              built(I.build(text), says, check, False{}, 0n, 0n)
            case True{}:
              match nums:
                case Con{ms, Con{mc, Nil{}}}:
                  built(I.build(text), says, check, True{}, ms, mc)
                case _:
                  IO.die(Unit, 2, usage())

def start(args: List<String>) -> IO(Unit):
  match args:
    case Con{self, Con{path, rest}}:
      do IO<Unit>:
        f : File <- IO.try(File, File.open(path, "r"))
        text : String <- IO.bind(File & Result<&1, &1, U32 & String, String>, String, File.read(f, 65536), slurp(1000000n, ""))
        withtext(text, opts(rest))
    case _:
      IO.die(Unit, 2, usage())

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    start(args)
