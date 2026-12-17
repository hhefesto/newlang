# tlb: telomare-laws' bounds for a session, call by call.
#
#   tlb bound FILE.tel INPUTS    each call's input size, T.time and T.space
#   tlb count FILE.tel INPUTS    the same, then the counted run's steps and cells
#   tlb ahead FILE.tel INPUTS    as bound, and the last call is not run: only
#                                its first line is printed (what is known
#                                before the run, and what knowing it costs)
#
# The session is LAWS.bend's: the program is called on the atom, then on
# (line, state) for each line of the file INPUTS, while the state is a pair.
# A call prints two lines:
#
#   SIZE <tab> T.time <tab> T.space [<tab> steps <tab> cells]
#   ms <tab> MILLISECONDS <tab> ANSWER
#
# SIZE is S.size of the call's input, the only thing of the input the
# bounds read. MILLISECONDS is what the first line took to compute (the
# bounds; with `count`, the counted run T.run too). ANSWER is what the
# call shows. The state goes on through T.go, the code `telomare` runs.
#
# `count` runs T.run, which goes through every round of a `twice` whether
# the round has work or not: on a program with `^ 32` it does not end in
# any useful time. It is for programs whose loops are written short.
#
# telomare-laws is beside this file as ./telomare-laws (its Spec.bend and
# impl/), at 76ecb5b.
import Base
import ./telomare-laws/Spec.bend as S
import ./telomare-laws/impl/Telomare.bend as T
import ./telomare-laws/impl/Lang.bend as L

def fuel() -> Nat:
  U32.to_nat(4000000000)

def fin(io: File & Result<&1, &1, U32 & String, String>) -> IO(Unit):
  match io:
    case (f, r):
      File.close(f)

# a whole file, read to its end (telomare-laws' impl/Main.bend's)
def slurp(n: Nat, io: File & Result<&1, &1, U32 & String, String>,
  acc: List<&2, String>) -> IO(String):
  match n:
    case 0n:
      do IO<String>:
        fin(io)
        return L.cat_rev(acc, "")
    case 1n+z:
      match io:
        case (f, Fail{e}):
          do IO<String>:
            File.close(f)
            return L.cat_rev(acc, "")
        case (f, Done{SNil{}}):
          do IO<String>:
            File.close(f)
            return L.cat_rev(acc, "")
        case (f, Done{SCon{c, t}}):
          do IO<String>:
            r : File & Result<&1, &1, U32 & String, String> <- File.read(f, 65536)
            slurp(z, r, SCon{c, t} <> acc)

def file(path: String) -> IO(String):
  do IO<String>:
    f : File <- IO.try(File, File.open(path, "r"))
    r : File & Result<&1, &1, U32 & String, String> <- File.read(f, 65536)
    slurp(fuel(), r, [])

# A text's first line, and the lines after it.
type Ls is Data:
  Ls{+head: String, +rest: List<&2, String>}

def lines.put(c: Char, x: Ls) -> Ls:
  match x:
    case Ls{h, r}:
      Ls{SCon{c, h}, r}

def lines.cut(x: Ls) -> Ls:
  match x:
    case Ls{h, r}:
      Ls{"", h <> r}

def lines.go(s: String) -> Ls:
  match s:
    case SNil{}:
      Ls{"", []}
    case SCon{Chr{10}, t}:
      lines.cut(lines.go(t))
    case SCon{c, t}:
      lines.put(c, lines.go(t))

def full(ls: List<&2, String>) -> List<&2, String>:
  match ls:
    case Nil{}:
      []
    case Con{SNil{}, r}:
      full(r)
    case Con{SCon{c, t}, r}:
      SCon{c, t} <> full(r)

# The lines of a text that are not empty.
def lines.all(x: Ls) -> List<&2, String>:
  match x:
    case Ls{h, r}:
      full(h <> r)

def lines(s: String) -> List<&2, String>:
  lines.all(lines.go(s))

# A call's bounds, and its counted run if asked.
def bounds(+p: T.Program, +n: Nat) -> String:
  Nat.show(n) ++ "\t" ++ Nat.show(T.time(p, n)) ++ "\t" ++ Nat.show(T.space(p, n))

def counted(+r: S.Run) -> String:
  "\t" ++ Nat.show(S.time(r)) ++ "\t" ++ Nat.show(S.space(r))

def row(+p: T.Program, +d: S.D, count: Bool) -> String:
  match count:
    case False{}:
      bounds(p, S.size(d))
    case True{}:
      bounds(p, S.size(d)) ++ counted(T.run(p, d))

def shown(a: S.D) -> String:
  match a:
    case S.Atom{}:
      "end"
    case S.Pair{show, st}:
      L.show(show)

# What comes after an answer: nothing, or the next call's input.
type Nx is Data:
  Stop{}
  Go{+d: S.D}

def line_d(x: L.Line) -> S.D:
  match x:
    case L.Line{d, ok}:
      d

def next(l: String, a: S.D) -> Nx:
  match a:
    case S.Atom{}:
      Stop{}
    case S.Pair{show, S.Atom{}}:
      Stop{}
    case S.Pair{show, S.Pair{x, y}}:
      Go{S.Pair{line_d(L.read_line(l)), S.Pair{x, y}}}

def call(+p: T.Program, +co: T.Code, count: Bool, +d: S.D) -> IO(S.D):
  do IO<S.D>:
    t0 : Nat <- IO.now()
    IO.print(row(p, d, count))
    t1 : Nat <- IO.now()
    +a : S.D = T.go(co, d)
    IO.print("ms\t" ++ Nat.show(Nat.sub(t1, t0)) ++ "\t" ++ shown(a))
    return a

# The session's last call: with `ahead`, only its bounds.
def last(ahead: Bool, +p: T.Program, +co: T.Code, count: Bool, +d: S.D) -> IO(Unit):
  match ahead:
    case True{}:
      IO.print(row(p, d, count))
    case False{}:
      do IO<Unit>:
        a : S.D <- call(p, co, count, d)
        IO.pure(Unit, Unit{})

def calls(ls: List<&2, String>, +p: T.Program, +co: T.Code, +count: Bool, +ahead: Bool, x: Nx) -> IO(Unit):
  match ls x:
    case Nil{} Stop{}:
      IO.pure(Unit, Unit{})
    case Con{l, rest} Stop{}:
      IO.pure(Unit, Unit{})
    case Nil{} Go{+d}:
      last(ahead, p, co, count, d)
    case Con{l, rest} Go{+d}:
      do IO<Unit>:
        a : S.D <- call(p, co, count, d)
        calls(rest, p, co, count, ahead, next(l, a))

def report(errs: List<&2, String>) -> IO(Unit):
  match errs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{e, r}:
      do IO<Unit>:
        report(r)
        IO.print_err("tlb: " ++ e)

def session(+count: Bool, +ahead: Bool, ps: L.Parsed, inputs: String) -> IO(Unit):
  match ps:
    case L.Parsed{env, Nil{}}:
      +p : T.Program = T.of(L.program(env))
      calls(lines(inputs), p, T.code(T.compile(p)), count, ahead, Go{S.Atom{}})
    case L.Parsed{env, Con{e, r}}:
      do IO<Unit>:
        report(Con{e, r})
        IO.exit(1)

def usage() -> IO(Unit):
  do IO<Unit>:
    IO.print_err("usage: tlb bound|count|ahead FILE.tel INPUTS")
    IO.exit(2)

def run(+count: Bool, +ahead: Bool, path: String, inputs: String) -> IO(Unit):
  do IO<Unit>:
    src : String <- file(path)
    ins : String <- file(inputs)
    session(count, ahead, L.parse_text(src), ins)

def go(args: List<String>) -> IO(Unit):
  match args:
    case self <> "bound" <> path <> inputs <> rest:
      run(False{}, False{}, path, inputs)
    case self <> "count" <> path <> inputs <> rest:
      run(True{}, False{}, path, inputs)
    case self <> "ahead" <> path <> inputs <> rest:
      run(False{}, True{}, path, inputs)
    case _:
      usage()

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(args)
