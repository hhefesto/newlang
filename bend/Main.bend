import Base
import ./Core.bend as C
import ./Text.bend as T
import ./Cost.bend as M
import ./bend-libm/tools/Io.bend as Io

# nl: newlang's core tools, in Bend. What `newlang eval` and
# `newlang run --backend interpreter --cost --measure` answer, from the
# .core and .cost.core files `newlang build` writes.

def usage() -> String:
  "usage:\n" ++
  "  nl eval FILE VALUE                apply a core term (or a cost file's) to a value, the library native\n" ++
  "  nl eval-ref FILE VALUE            the same, straight from the grammar: no intrinsics\n" ++
  "  nl time FILE VALUE                eval, with the milliseconds of each phase on stderr\n" ++
  "  nl size FILE                      the term's size as a tree\n" ++
  "  nl boundary STATE INPUT           the value a step is applied to: ((|s|, |i|), (s, i))\n" ++
  "  nl step FILE.core STATE INPUT     one step: the output, then the new state\n" ++
  "  nl bound FILE.cost.core STATE INPUT          the step's bounds, from its cost file\n" ++
  "  nl measure MODEL FILE.core STATE INPUT       the step's exact cost (reference or digits)\n" ++
  "  nl fresh MODEL FILE.core STATE INPUT         the same, counting only the storage the step allocates\n" ++
  "  nl host MODEL FILE.core FILE.cost.core STATE INPUT   bound, measured and output, the two at once\n" ++
  "  nl run MODEL FILE.core FILE.cost.core STATE INPUTS    the host: an input per line of the file INPUTS;\n" ++
  "                                    each step's bound, exact cost and output\n" ++
  "  nl run-cost | run-measure | run-plain ...            the same with only the bound, only the cost, neither\n" ++
  "Values: 12, (a, b), [a, b, c], \"text\"."

def die(msg: String) -> IO(Unit):
  IO.die(Unit, 1, msg)

# eval
# ----

def eval.out(t: T.Parsed, x: Maybe<&2, C.Val>, intr: Bool) -> IO(Unit):
  match t x:
    case T.Bad{msg} x:
      die(msg)
    case T.Good{t} None{}:
      die("cannot parse the value")
    case T.Good{t} Some{x}:
      IO.print(T.show(C.eval(intr, t, x)))

def cmd_eval(intr: Bool, file: String, v: String) -> IO(Unit):
  do IO<Unit>:
    src : String <- Io.read_file(file)
    eval.out(T.term(src), T.value(v), intr)

def ms(a: Nat, b: Nat) -> String:
  Nat.show(Nat.sub(b, a))

def code_size(c: C.Code) -> Nat:
  match c:
    case C.KPair{f, g}:
      1n+Nat.add(code_size(f), code_size(g))
    case C.KThen{f, g}:
      1n+Nat.add(code_size(f), code_size(g))
    case C.KRepeat{h}:
      1n+code_size(h)
    case c:
      1n

def time.run(+code: C.Code, x: C.Val, +t0: Nat, +t1: Nat) -> IO(Unit):
  do IO<Unit>:
    IO.print_err("code nodes " ++ Nat.show(code_size(code)))
    +t2 : Nat <- IO.now()
    IO.print(T.show(C.run(code, x)))
    +t3 : Nat <- IO.now()
    IO.print_err("ms: parse " ++ ms(t0, t1) ++ ", compile " ++ ms(t1, t2) ++ ", run " ++ ms(t2, t3))

def time.go(t: T.Parsed, x: Maybe<&2, C.Val>, +t0: Nat) -> IO(Unit):
  match t x:
    case T.Bad{msg} x:
      die(msg)
    case T.Good{t} None{}:
      die("cannot parse the value")
    case T.Good{+t} Some{x}:
      do IO<Unit>:
        IO.print_err("term nodes " ++ Nat.show(C.size(t)))
        +t1 : Nat <- IO.now()
        time.run(C.compile(True{}, t), x, t0, t1)

def cmd_time(file: String, v: String) -> IO(Unit):
  do IO<Unit>:
    +t0 : Nat <- IO.now()
    src : String <- Io.read_file(file)
    time.go(T.term(src), T.value(v), t0)

def size.out(t: T.Parsed) -> IO(Unit):
  match t:
    case T.Bad{msg}:
      die(msg)
    case T.Good{t}:
      IO.print(Nat.show(C.size(t)) ++ " term nodes")

def cmd_size(file: String) -> IO(Unit):
  do IO<Unit>:
    src : String <- Io.read_file(file)
    size.out(T.term(src))

# The host's boundary (app/Main.hs's host)
# ----------------------------------------

# ((|s|, |i|), (s, i)): the sizes, then the state and the input
def boundary(+s: C.Val, +i: C.Val) -> C.Val:
  C.pairV(C.pairV(C.N{C.nodes(s)}, C.N{C.nodes(i)}), C.pairV(s, i))

def both(s: Maybe<&2, C.Val>, i: Maybe<&2, C.Val>) -> Maybe<&2, C.Val>:
  match s i:
    case Some{s} Some{i}:
      Some{boundary(s, i)}
    case s i:
      None{}

def step.out(t: T.Parsed, x: Maybe<&2, C.Val>) -> IO(Unit):
  match t x:
    case T.Bad{msg} x:
      die(msg)
    case T.Good{t} None{}:
      die("cannot parse the state or the input")
    case T.Good{t} Some{x}:
      do IO<Unit>:
        +r : C.Val = C.eval(True{}, t, x)
        IO.print(T.show(C.sndV(r)))
        IO.print(T.show(C.fstV(r)))

def cmd_step(file: String, s: String, i: String) -> IO(Unit):
  do IO<Unit>:
    src : String <- Io.read_file(file)
    step.out(T.term(src), both(T.value(s), T.value(i)))

# Bounds (Report.hs)
# ------------------

# a cost file opens with: -- newlang-cost 1 MODEL SCHEMA
type Hdr is Data:
  NoHdr{}
  Hdr{+model: String, +schema: String}

def word(+ws: List<&2, String>, n: Nat) -> String:
  Maybe.default(&2, String, List.get(&2, String, ws, n), "")

def hdr.go(ok: Bool, +ws: List<&2, String>) -> Hdr:
  match ok:
    case True{}:
      Hdr{word(ws, 3n), word(ws, 4n)}
    case False{}:
      NoHdr{}

def hdr(+ws: List<&2, String>) -> Hdr:
  hdr.go(Bool.and(String.eq(word(ws, 0n), "--"), Bool.and(String.eq(word(ws, 1n), "newlang-cost"), String.eq(word(ws, 2n), "1"))), ws)

def line.go(nl: Bool, c: U32, rest: String) -> String:
  match nl:
    case True{}:
      SNil{}
    case False{}:
      SCon{Chr{c}, rest}

def first_line(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{Chr{+c}, t}:
      line.go(U32.is_eq(c, 10), c, first_line(t))

def header(src: String) -> Hdr:
  hdr(String.split(first_line(src), ' '))

def as_nat(v: C.Val) -> Maybe<&2, Nat>:
  match v:
    case C.N{n}:
      Some{n}
    case C.P{a, b}:
      None{}

def fields2(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Maybe<&2, String>:
  match a b:
    case Some{t} Some{s}:
      Some{"time " ++ Nat.show(t) ++ ", space " ++ Nat.show(s)}
    case a b:
      None{}

def fields3(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, c: Maybe<&2, Nat>) -> Maybe<&2, String>:
  match a b c:
    case Some{t} Some{s} Some{al}:
      Some{"time " ++ Nat.show(t) ++ ", space " ++ Nat.show(s) ++ ", allocation " ++ Nat.show(al)}
    case a b c:
      None{}

# the report's fields (Report.hs's decodeReport): (time, space), or
# (time, (space, allocation))
def fields(alloc: Bool, +v: C.Val) -> Maybe<&2, String>:
  match alloc:
    case False{}:
      fields2(as_nat(C.fstV(v)), as_nat(C.sndV(v)))
    case True{}:
      fields3(as_nat(C.fstV(v)), as_nat(C.fstV(C.sndV(v))), as_nat(C.sndV(C.sndV(v))))

def bound.line(f: Maybe<&2, String>, model: String) -> String:
  match f:
    case None{}:
      "bound:    the cost report is not of its schema"
    case Some{s}:
      "bound:    " ++ s ++ "  (" ++ model ++ " model)"

# the bound a cost file answers on a boundary
def bound(h: Hdr, t: C.Ch, x: C.Val) -> String:
  match h:
    case NoHdr{}:
      "bound:    missing or unsupported cost metadata"
    case Hdr{model, schema}:
      bound.line(fields(String.eq(schema, "allocation"), C.eval(True{}, t, x)), model)

def bound.out(h: Hdr, t: T.Parsed, x: Maybe<&2, C.Val>) -> IO(Unit):
  match t x:
    case T.Bad{msg} x:
      die(msg)
    case T.Good{t} None{}:
      die("cannot parse the state or the input")
    case T.Good{t} Some{x}:
      IO.print(bound(h, t, x))

def cmd_bound(file: String, s: String, i: String) -> IO(Unit):
  do IO<Unit>:
    +src : String <- Io.read_file(file)
    bound.out(header(src), T.term(src), both(T.value(s), T.value(i)))

# Exact cost (Cost.hs)
# --------------------

def measured(r: M.Run, model: String) -> String:
  match r:
    case M.Ran{val, time, space, alloc}:
      "measured: time " ++ Nat.show(time) ++ ", space " ++ Nat.show(space) ++ "  (" ++ model ++ " model)\n" ++
      "allocated: " ++ Nat.show(alloc) ++ "\n" ++
      T.show(C.sndV(val))

def measure.out(+model: String, fresh: Bool, t: T.Parsed, x: Maybe<&2, C.Val>) -> IO(Unit):
  match t x:
    case T.Bad{msg} x:
      die(msg)
    case T.Good{t} None{}:
      die("cannot parse the state or the input")
    case T.Good{t} Some{x}:
      IO.print(measured(M.measure(String.eq(model, "digits"), fresh, t, x), model))

def cmd_measure(fresh: Bool, model: String, file: String, s: String, i: String) -> IO(Unit):
  do IO<Unit>:
    src : String <- Io.read_file(file)
    measure.out(model, fresh, T.term(src), both(T.value(s), T.value(i)))

def measured.of(+model: String, step: C.Ch, x: C.Val) -> String:
  measured(M.measure(String.eq(model, "digits"), False{}, step, x), model)

# bound and measure are independent: the two run at once
def host.both(+model: String, h: Hdr, step: C.Ch, cost: C.Ch, +x: C.Val) -> String:
  b m = bound(h, cost, x) measured.of(model, step, x)
  b ++ "\n" ++ m

def host.out(model: String, h: Hdr, step: T.Parsed, cost: T.Parsed, x: Maybe<&2, C.Val>) -> IO(Unit):
  match step cost x:
    case T.Bad{msg} cost x:
      die(msg)
    case T.Good{t} T.Bad{msg} x:
      die(msg)
    case T.Good{t} T.Good{c} None{}:
      die("cannot parse the state or the input")
    case T.Good{t} T.Good{c} Some{x}:
      IO.print(host.both(model, h, t, c, x))

def cmd_host(model: String, file: String, costfile: String, s: String, i: String) -> IO(Unit):
  do IO<Unit>:
    src : String <- Io.read_file(file)
    +csrc : String <- Io.read_file(costfile)
    host.out(model, header(csrc), T.term(src), T.term(csrc), both(T.value(s), T.value(i)))

# The host (app/Main.hs's host, with --cost and --measure)
# ---------------------------------------------------------

# a line's answer: its text (bound, measured, output) and the state
# after it. kind: 0n a step, 1n a blank line, 2n an input not parsed
type Stepped is Data:
  Stepped{+kind: Nat, +text: String, +state: C.Val}

def stepped.state(r: Stepped) -> C.Val:
  match r:
    case Stepped{kind, text, state}:
      state

def measured.line(time: Nat, space: Nat, model: String) -> String:
  "measured: time " ++ Nat.show(time) ++ ", space " ++ Nat.show(space) ++ "  (" ++ model ++ " model)\n"

# the bound a compiled cost program answers on a boundary
def bound.code(schema: String, cost: C.Code, x: C.Val, model: String) -> String:
  bound.line(fields(String.eq(schema, "allocation"), C.run(cost, x)), model) ++ "\n"

def answered(pre: String, +val: C.Val) -> Stepped:
  Stepped{0n, pre ++ T.show(C.sndV(val)), C.fstV(val)}

def ran(pre: String, r: M.Run, model: String) -> Stepped:
  match r:
    case M.Ran{val, time, space, alloc}:
      answered(pre ++ measured.line(time, space, model), val)

# One step. The bound and the step (measured or not) are independent:
# the two run at once. Each is one call, so that its work is inside the
# parallel task.
def one(cost: Bool, meas: Bool, +model: String, schema: String, step: C.Code, costc: C.Code, +x: C.Val) -> Stepped:
  match cost meas:
    case True{} True{}:
      b r = bound.code(schema, costc, x, model) M.measure_code(step, False{}, x)
      ran(b, r, model)
    case True{} False{}:
      b v = bound.code(schema, costc, x, model) C.run(step, x)
      answered(b, v)
    case False{} True{}:
      ran("", M.measure_code(step, False{}, x), model)
    case False{} False{}:
      answered("", C.run(step, x))

def blank(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+c}, t}:
      Bool.and(Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 9)), blank(t))

def line(skip: Bool, i: Maybe<&2, C.Val>, cost: Bool, meas: Bool, model: String, schema: String, step: C.Code, costc: C.Code, +s: C.Val) -> Stepped:
  match skip i:
    case True{} i:
      Stepped{1n, "", s}
    case False{} None{}:
      Stepped{2n, "", s}
    case False{} Some{i}:
      one(cost, meas, model, schema, step, costc, boundary(s, i))

def emit(r: Stepped) -> IO(Unit):
  match r:
    case Stepped{0n, text, state}:
      IO.print(text)
    case Stepped{1n, text, state}:
      IO.pure(Unit, Unit{})
    case Stepped{2n+k, text, state}:
      die("cannot parse an input")

def run.loop(lines: List<&2, String>, +cost: Bool, +meas: Bool, +model: String, +schema: String, +step: C.Code, +costc: C.Code, +s: C.Val) -> IO(Unit):
  match lines:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+l, rest}:
      do IO<Unit>:
        +r : Stepped = line(blank(l), T.value(l), cost, meas, model, schema, step, costc, s)
        emit(r)
        run.loop(rest, cost, meas, model, schema, step, costc, stepped.state(r))

# The step's code is the model's: with the reference model nothing is
# an intrinsic, measured or not (Main.hs's stepCode).
def run.go(cost: Bool, meas: Bool, +model: String, h: Hdr, step: T.Parsed, costt: T.Parsed, s: Maybe<&2, C.Val>, inputs: String) -> IO(Unit):
  match h step costt s:
    case NoHdr{} step costt s:
      die("missing or unsupported cost metadata")
    case Hdr{m, schema} T.Bad{msg} costt s:
      die(msg)
    case Hdr{m, schema} T.Good{t} T.Bad{msg} s:
      die(msg)
    case Hdr{m, schema} T.Good{t} T.Good{c} None{}:
      die("cannot parse the state")
    case Hdr{m, schema} T.Good{t} T.Good{c} Some{s}:
      run.loop(String.lines(inputs), cost, meas, model, schema, C.compile(String.eq(model, "digits"), t), C.compile(True{}, c), s)

# The cost file is read and prepared only when the bound is asked for.
def cmd_run(cost: Bool, meas: Bool, +model: String, file: String, costfile: String, s: String, inputs: String) -> IO(Unit):
  match cost:
    case True{}:
      do IO<Unit>:
        src : String <- Io.read_file(file)
        +csrc : String <- Io.read_file(costfile)
        ins : String <- Io.read_file(inputs)
        run.go(True{}, meas, model, header(csrc), T.term(src), T.term(csrc), T.value(s), ins)
    case False{}:
      do IO<Unit>:
        src : String <- Io.read_file(file)
        ins : String <- Io.read_file(inputs)
        run.go(False{}, meas, model, Hdr{model, "standard"}, T.term(src), T.Good{C.Id{}}, T.value(s), ins)

def boundary.out(x: Maybe<&2, C.Val>) -> IO(Unit):
  match x:
    case None{}:
      die("cannot parse the state or the input")
    case Some{x}:
      IO.print(T.show(x))

# the value a step and its cost program are applied to
def cmd_boundary(s: String, i: String) -> IO(Unit):
  boundary.out(both(T.value(s), T.value(i)))

def pick(n: Nat, +a: List<&2, String>) -> IO(Unit):
  match n:
    case 0n:
      cmd_eval(True{}, Io.arg(a, 2n), Io.arg(a, 3n))
    case 1n:
      cmd_eval(False{}, Io.arg(a, 2n), Io.arg(a, 3n))
    case 2n:
      cmd_size(Io.arg(a, 2n))
    case 3n:
      cmd_step(Io.arg(a, 2n), Io.arg(a, 3n), Io.arg(a, 4n))
    case 4n:
      cmd_bound(Io.arg(a, 2n), Io.arg(a, 3n), Io.arg(a, 4n))
    case 5n:
      cmd_measure(False{}, Io.arg(a, 2n), Io.arg(a, 3n), Io.arg(a, 4n), Io.arg(a, 5n))
    case 6n:
      cmd_measure(True{}, Io.arg(a, 2n), Io.arg(a, 3n), Io.arg(a, 4n), Io.arg(a, 5n))
    case 7n:
      cmd_host(Io.arg(a, 2n), Io.arg(a, 3n), Io.arg(a, 4n), Io.arg(a, 5n), Io.arg(a, 6n))
    case 8n:
      cmd_time(Io.arg(a, 2n), Io.arg(a, 3n))
    case 9n:
      cmd_run(True{}, True{}, Io.arg(a, 2n), Io.arg(a, 3n), Io.arg(a, 4n), Io.arg(a, 5n), Io.arg(a, 6n))
    case 10n:
      cmd_boundary(Io.arg(a, 2n), Io.arg(a, 3n))
    case 11n:
      cmd_run(True{}, False{}, Io.arg(a, 2n), Io.arg(a, 3n), Io.arg(a, 4n), Io.arg(a, 5n), Io.arg(a, 6n))
    case 12n:
      cmd_run(False{}, True{}, Io.arg(a, 2n), Io.arg(a, 3n), Io.arg(a, 4n), Io.arg(a, 5n), Io.arg(a, 6n))
    case 13n:
      cmd_run(False{}, False{}, Io.arg(a, 2n), Io.arg(a, 3n), Io.arg(a, 4n), Io.arg(a, 5n), Io.arg(a, 6n))
    case 14n+p:
      IO.print(usage())

def which(+c: String) -> Nat:
  Bool.pick(Nat, String.eq(c, "eval"), 0n,
  Bool.pick(Nat, String.eq(c, "eval-ref"), 1n,
  Bool.pick(Nat, String.eq(c, "size"), 2n,
  Bool.pick(Nat, String.eq(c, "step"), 3n,
  Bool.pick(Nat, String.eq(c, "bound"), 4n,
  Bool.pick(Nat, String.eq(c, "measure"), 5n,
  Bool.pick(Nat, String.eq(c, "fresh"), 6n,
  Bool.pick(Nat, String.eq(c, "host"), 7n,
  Bool.pick(Nat, String.eq(c, "time"), 8n,
  Bool.pick(Nat, String.eq(c, "run"), 9n,
  Bool.pick(Nat, String.eq(c, "boundary"), 10n,
  Bool.pick(Nat, String.eq(c, "run-cost"), 11n,
  Bool.pick(Nat, String.eq(c, "run-measure"), 12n,
  Bool.pick(Nat, String.eq(c, "run-plain"), 13n, 14n))))))))))))))

def main() -> IO(Unit):
  do IO<Unit>:
    raw : List<String> <- IO.args()
    +args : List<&2, String> = Io.share(raw)
    pick(which(Io.arg(args, 1n)), args)
