# newlang and telomare-laws, compared: the slides. What a slide says is
# this value; how it looks is bend-deck's view of it. Every animation's
# frames and every computed table come from Moves.bend, which runs the
# translations and the meanings themselves.

import Base
import ./bend-deck/Doc.bend as D
import ./Moves.bend as M
import ./LawsCode.bend as LC

# Where things come from
# ----------------------

def src.both() -> String:
  "newlang (github.com/sfultong/newlang) at e676e31: src/Core/Term.hs, src/Core/Value.hs, proofs/bend/Spec.bend; telomare-laws (~/src/telomare-laws, a local repository) at 76ecb5b: Spec.bend, impl/Telomare.bend; read on 2026-12-16"

def src.ran() -> String:
  "both repositories read and run on olimpo, 2026-12-16"

def src.law(+names: String) -> String:
  "bend-functor examples/newtel/LAWS.bend at 269e6b5: " ++ names ++ "; proved in its PROOF.bend (check.zsh: 33 of 33 files ALL PROOFS CHECK, Bend 2.0.39 and upstream 0e2f38f7, 2026-12-16)"

def src.moves(+name: String) -> String:
  "computed by this deck's Moves.bend, on bend-functor's copies of the two languages (examples/newtel at 269e6b5); this deck's law " ++ name ++ " ties its end to what the translation or the meaning answers"

def src.table() -> String:
  "computed by this deck's Moves.bend when the deck is built, with bend-functor's G, F, eval, mean and need (examples/newtel at 269e6b5)"

def src.surf(+parts: String) -> String:
  "newlang (github.com/sfultong/newlang) at e676e31: " ++ parts ++ "; read on 2026-12-17"

def src.check(+files: String) -> String:
  "`newlang check` and `newlang types` (e676e31) on this deck's probe/surface/: " ++ files ++ "; run on olimpo, 2026-12-17"

def src.nl(+what: String) -> String:
  "bend/ on this branch (its README.md): " ++ what ++ "; olimpo (16 cores), 2026-12-17"

# The slides
# ----------

def s.title() -> D.Slide:
  D.Slide{"compare and contrast", "newlang and telomare-laws: two total languages over the same trees", [
    D.P{"Both are point-free languages over binary trees with one leaf, made so that a program's time and space are bounded before it runs. Their cores share six forms and differ in two things: how a program branches, and how it repeats."},
    D.P{"This deck sets the two side by side, then carries programs from one to the other with two translations, G (telomare-laws' floor to newlang) and F(w) (newlang to the floor, at a fuel w). The animations are the translations and the programs themselves, run a step at a time."},
    D.P{"Two parts were added on 2026-12-17: newlang's surface language, the one its programs are written in (slides 14 to 17), and newlang's core written again in Bend, with its speed and its bounds set against the Haskell original's (slides 18 to 20)."},
    D.Cards{[
      D.Card{"6", "forms the two cores share: identity, the leaf, pairing, two projections, composition", D.KMeasured{}, src.both()},
      D.Card{"7 and 8", "forms in newlang's core and in telomare-laws' floor: `Iter` on one side, `If` and `Twice` on the other", D.KMeasured{}, src.both()},
      D.Card{"31", "laws about the two translations, level by level up to adjunction, each proved in Bend", D.KProved{}, src.law("all 31")},
      D.Card{"42 of 42", "wrong versions of those laws and proofs refused by the checker", D.KTested{}, "bend-functor mutants.zsh at 269e6b5: 354 of 354 refused, 42 of them examples/newtel's; 2026-12-16"}]},
    D.Note{"In one line: the floor fits inside newlang exactly, the floor is newlang with its fuel said, and newlang itself says more than any floor program can."}]}

def s.share() -> D.Slide:
  D.Slide{"compare", "What they share", [
    D.Ul{[
      "The goal: A total, referentially transparent language over binary trees (one atom, one pair), with time and space bounded before a step runs.",
      "No effects: A program is a step from (state, input) to (state, output).",
      "A point-free core: Six forms mean the same in both: identity, the constant leaf, pairing, the two projections, composition.",
      "The proof setup: The same pinned Bend 2.0.39 and the same layout: `Spec.bend`, `LAWS.bend`, `PROOF.bend`. newlang's Bend model even uses telomare-laws' names `Drop`, `Both`, `Then`.",
      "An example: Both ship a tic-tac-toe."]},
    D.Claim{D.KMeasured{}, "Both gates pass. newlang's Bend check prints ALL PROOFS CHECK and rejects all 10 of its own mutants; its compiler builds and 7 of 7 test suites pass. telomare-laws' `bend PROOF.bend --verdict` prints ALL PROOFS CHECK, and a mutant of it (`Left` for `Right`) is rejected.", src.ran()}]}

def s.cores() -> D.Slide:
  D.Slide{"compare", "The two cores, form by form", [
    D.Tbl{["meaning", "newlang", "telomare-laws"], [
      ["identity", "`Id`", "`Same`"],
      ["the constant leaf", "`Zero` (`Drop` in its Bend model)", "`Drop`"],
      ["pairing", "`Pair f g` (`Both`)", "`Both{p, q}`"],
      ["projections", "`Fst`, `Snd`", "`Left`, `Right`"],
      ["composition", "`Comp f g` (`Then`)", "`Then{p, q}`"],
      ["branching", "none: `cond` is derived from `Iter`", "`If{t, p, q}`"],
      ["repetition", "`Iter f`: once for each pair down a counter in the input", "`Twice{p}`: p, then p again"]],
      src.both()},
    D.Pre{"# newlang (proofs/bend/Spec.bend)        # telomare-laws (Spec.bend)\ntype Tree is Data:                       type D is Data:\n  Zero{}                                   Atom{}\n  Pair{+a: Tree, +b: Tree}                 Pair{+a: D, +b: D}\n\ntype Term is Data:                       type F is Data:\n  Id{}                                     Same{}\n  Drop{}                                   Drop{}\n  Fst{}                                    Left{}\n  Snd{}                                    Right{}\n  Both{+f: Term, +g: Term}                 Both{+p: F, +q: F}\n  Then{+f: Term, +g: Term}                 Then{+p: F, +q: F}\n  Iter{+f: Term}                           If{+t: F, +p: F, +q: F}\n                                           Twice{+p: F}"},
    D.P{"The values are the same type up to the leaf's name, so a value needs no translation. Only programs do, and only for three forms."}]}

def s.turns() -> D.Slide:
  D.Slide{"contrast", "Where the turns come from: the input, or the text", [
    D.P{"This is the one real difference between the cores. newlang's `Iter{f}` runs f once for each pair down a counter it finds in its input. The floor's `Twice{p}` runs p twice, and that is all the repetition the floor has: n of them, nested, are 2^n runs."},
    D.Morph{"iter", M.m.iter(), src.moves("iter_end")},
    D.Morph{"twice", M.m.twice(), src.moves("twice_end")},
    D.Note{"Numbers here are unary trees: 0 is the leaf, and n + 1 is the pair (leaf, n). The first animation adds 3 to 2 because its input says 3; the second adds 4 to anything."}]}

def s.branch() -> D.Slide:
  D.Slide{"contrast", "Branching: a form in the floor, three loops in newlang", [
    D.P{"The floor has `If{t, p, q}`: p where t answers a pair, q where it answers the leaf. newlang's core has no branch. It derives one, `cond`, from `Iter`. G, the translation from the floor to newlang, has to write that out."},
    D.Morph{"gif", M.m.g.if(), src.moves("g_if_end")},
    D.Claim{D.KProved{}, "G's square is exact: G(f) means in newlang what f means in the floor, for every floor program f and every input. The `If` case rests on newlang's own law `branch` (its `cond` is the choice it is derived to be) and on the swap of the arms.", src.law("sq.G; Trans.bend's G.sq and pick.eq; New.bend's branch")}]}

def s.gtwice() -> D.Slide:
  D.Slide{"G: floor to newlang", "G keeps the meaning and doubles the text", [
    D.P{"newlang has no `Twice` either. G writes the body twice under a `Then`, at every `Twice` it meets."},
    D.Morph{"gtwice", M.m.g.twice(), src.moves("g_twice_end")},
    D.Tbl{["`Twice`s around `Left`", "forms in the floor's text", "forms in G's newlang text"], M.size.rows(7n, 0n), src.table()},
    D.Claim{D.KProved{}, "`G(Twice{p})` is `Then{G(p), G(p)}`, so G is not one to one: `Twice{Same}` and `Then{Same, Same}` go to the same newlang text. `Twice` adds no meaning to the floor, only shorter text.", src.law("G.twice, G.same.text")}]}

def s.fiter() -> D.Slide:
  D.Slide{"F(w): newlang to the floor", "F(w) turns `Iter` into a guarded step under w `Twice`s", [
    D.P{"Going the other way, the six shared forms go to themselves and `Iter` is the problem: the floor cannot ask its input how many turns to take. F takes a fuel w and writes a loop that takes at most 2^w turns: one guarded step, under w `Twice`s."},
    D.Morph{"fiter", M.m.f.iter(), src.moves("f_iter_end")},
    D.Note{"The fuel is part of the translation, not of the program: the same newlang text gives a different floor program at each w."}]}

def s.cut() -> D.Slide:
  D.Slide{"F(w): newlang to the floor", "What F(w) keeps, and where it cuts", [
    D.P{"F(w)'s floor program takes 2^w guarded steps, whatever the input. If the counter runs out first, the remaining steps do nothing and the answer is newlang's. If the steps run out first, the loop stops where it is."},
    D.Morph{"cut", M.m.cut(), src.moves("cut_end")},
    D.Tbl{["input", "newlang's `Iter{Snd}`", "`F(0, Iter{Snd})`", "`F(1, Iter{Snd})`", "`F(2, Iter{Snd})`"], M.cut.table(6n, 0n), src.table()},
    D.Claim{D.KProved{}, "F(w)'s square is exact from newlang cut at w: F(w, t) means in the floor what t means with every `Iter` stopped after 2^w turns. From newlang's own meaning it has no square, at any w.", src.law("sq.F, sq.FF, F.not.sq")},
    D.Claim{D.KProved{}, "G is exact into newlang cut at any w, even 0: a floor program, taken to newlang, never needs more than one turn of a loop.", src.law("sq.G.cut, sq.G0")}]}

def s.back() -> D.Slide:
  D.Slide{"both ways", "The way back: the meaning returns, the text does not", [
    D.P{"Send a floor program out through G and back through F(w). What comes back means the same at every w, but it is not the text that left."},
    D.Morph{"back", M.m.back(), src.moves("back_end")},
    D.Claim{D.KProved{}, "Both round trips come back in meaning at every w: a floor program from newlang at any fuel, and a newlang program cut at w from the floor. Neither comes back on the nose: a `Twice` comes back a `Then`.", src.law("back.T, back.N, back.not.nose")}]}

def s.reach() -> D.Slide:
  D.Slide{"contrast", "What the floor cannot say", [
    D.P{"A floor program reads its input only to a depth its text fixes: `need(f, k)` is how deep f must read to answer down to depth k. newlang's subtraction, `Iter{Snd}`, reads as deep as its counter says."},
    D.P{"So each floor program f names the two inputs that defeat it. With r = `need(f, 1)`, subtraction answers the leaf at (r, r) and a pair at (r, r + 1), and f cannot tell the two apart."},
    D.Tbl{["floor program f", "r = `need(f, 1)`", "`Iter{Snd}` at (r, r)", "`Iter{Snd}` at (r, r + 1)", "f at (r, r)", "f at (r, r + 1)"], M.reach.rows(), src.table()},
    D.Claim{D.KProved{}, "The floor is local: inputs that agree down to `need(f, k)` get answers that agree down to k. So no floor program is newlang's subtraction.", "bend-functor examples/newtel/Local.bend at 269e6b5: local, sub.not.floor; checked with the rest (check.zsh, 33 of 33, 2026-12-16)"}]}

def s.ladder() -> D.Slide:
  D.Slide{"the result", "How the two languages sit", [
    D.Anim{"ladder", 3n, 2n,
      [D.Band{0n, 1n, "newlang", D.ZStage{}}, D.Band{2n, 1n, "telomare-laws", D.ZDev{}}],
      [D.Stop{0n, 0n, "newlang", "Iter: turns from the input", D.ZStage{}},
       D.Stop{0n, 1n, "fuelled newlang", "a term and its fuel w", D.ZStage{}},
       D.Stop{2n, 1n, "the floor", "Twice: turns from the text", D.ZDev{}},
       D.Stop{2n, 0n, "the floor's reach", "a depth its text fixes", D.ZGate{}}],
      [D.Hop{2n, 0n, "G", "G takes every floor program to a newlang program that means the same (`sq.G`). The floor fits inside newlang.", D.Lands{}},
       D.Hop{0n, 3n, "F(w)", "F(w) from newlang itself is turned back: `Iter{Snd}` reads as deep as its counter says, past any depth a floor text fixes (`F.not.sq`, `sub.not.floor`). No translation back is G's adjoint on either side (`no.unit`, `no.counit`).", D.Refused{}},
       D.Hop{0n, 1n, "say w", "Say the fuel: a newlang term with a w, every `Iter` stopped after 2^w turns. That is another language, fuelled newlang.", D.Lands{}},
       D.Hop{1n, 2n, "F, G0", "Between fuelled newlang and the floor, F one way and G0 the other (a floor program at fuel 0): each is the other's adjoint on both sides, unit and counit invertible (`adj.FG`, `adj.GF`, `unit.inv`, `counit.inv`). The floor is newlang with its fuel said.", D.Lands{}}],
      src.law("sq.G, F.not.sq, no.unit, no.counit, sq.FF, sq.G0, adj.FG.l, adj.FG.r, adj.GF.l, adj.GF.r, unit.inv, counit.inv")}]}

def s.levels() -> D.Slide:
  D.Slide{"the result", "Level by level, up to adjunction", [
    D.P{"The same comparison as bend-squares' ladder: each level asks more of the translations than the one before. A row opens to show its laws as they are written."},
    D.Laws{["level", "what holds", "what it tells us"], [
      D.Law{"0. order", "Both languages are total, so \"q answers what p answers\" goes both ways.", "The order is an equivalence: no program can refine another.", LC.order()},
      D.Law{"1. homomorphism", "In both, the identity means the identity and `Then` means composition.", "The six shared forms mean the same; the languages differ only in how they branch and repeat.", LC.hom()},
      D.Law{"2. functor", "G and F(w) keep the identity and `Then` on the text; G keeps the order and reflects it.", "G is not one to one: n `Twice`s become 2^n copies. `Twice` is shorter text, not more meaning.", LC.functor()},
      D.Law{"3. squares", "G's square is exact, into newlang and into newlang cut at any w. F(w)'s is exact only from newlang cut at w.", "The floor embeds in newlang. A floor program never needs more than one turn of a loop.", LC.squares()},
      D.Law{"4. the way back", "Both round trips come back in meaning at every w, and not on the nose.", "A `Twice` comes back as a `Then`: the translations agree on meaning, not on text.", LC.back()},
      D.Law{"5. adjunction", "Between fuelled newlang and the floor, F is left and right adjoint to G0, with unit and counit invertible. Between newlang itself and the floor there is none.", "The floor is newlang with its fuel said, and fuel 0 is already enough for every floor program. newlang itself says more.", LC.adj()}],
      "bend-functor examples/newtel/LAWS.bend at 269e6b5; this deck's check `lawtext` finds every line shown in that file"}]}

def s.beyond() -> D.Slide:
  D.Slide{"contrast", "Beyond the cores", [
    D.P{"The cores are close. The two projects around them are not: newlang is a far more expressive language with a thinner proof story, and telomare-laws is a tiny language whose implementation is itself proved."},
    D.Tbl{["", "telomare-laws", "newlang"], [
      ["Numbers", "unary trees", "spines of leaves stored as integers and charged by binary digits; native add, mul, divmod"],
      ["Bound", "`T.time(p, n)` and `T.space(p, n)`, from the input's size alone", "a second \"cost program\" run on the actual input; a size-only entry is reserved (spec 14.7)"],
      ["Proved in Bend", "9 laws about the implementation itself, for all programs: total, time, space, floor, honest counts, one = many = gpu", "17 laws about a Bend model of the core: lowering, early exit, fuel tests, reference time and allocation"],
      ["Not proved", "the parser; the OpenCL GPU route (C, fuzzed)", "the Haskell compiler (tied to the model by 323 fixture cases), peak space, the surface prover, the arena and x86 backends"],
      ["Implementation", "Bend only", "Haskell, a C99 runtime, an x86-64 ahead-of-time backend, Haskell and C host bindings"],
      ["Surface", "point-free text, macros; no recursion, no types", "Haskell-like: data types, pattern matching, lambdas, recursion with a measure, contracts, compiler-checked laws, law-carrying interfaces, modules, a prelude"],
      ["Parallelism", "within a step: `many` is 5 to 6.4 times faster on 16 threads; a `gpu` law and an OpenCL route", "`--jobs N` across records only, when the step keeps its state; no GPU"],
      ["Physical constants", "stated: 100 ns a step, 32 bytes a cell", "required by its spec (15.1), not published; its README says the limits give no time or memory guarantee"]],
      src.ran()},
    D.Claim{D.KMeasured{}, "The number representations show in one run. A running sum with input 20 000 000 takes 3.4 s in telomare-laws. newlang's counter takes 0.25 s for 10^12, and that is all startup: it takes the same 0.25 s for input 1, where telomare-laws takes 3 ms.", "run on olimpo, 2026-12-16, one run each"}]}

# newlang's surface language
# --------------------------

def s.surface() -> D.Slide:
  D.Slide{"newlang's surface", "What you write: equations and one `step`", [
    D.P{"Nobody writes the seven-form core by hand. A newlang program is a `.surface` file: a small, total, typed language that reads like Haskell. The compiler infers the types, proves what the file promises, and writes two core terms: the step, and a predictor that computes the step's cost bound from the same input."},
    D.Pre{"-- examples/gcd.surface\ngcd a b decreasing b\ngcd a 0 = a\ngcd a b = gcd b (a mod b)\n\nstep (_, (s, i)) = case i of\n  RawPair a b -> (s, gcd (spine a) (spine b))\n  _ -> (s, 0)"},
    D.Pre{"$ newlang types examples/gcd.surface\ngcd : Nat -> Nat -> Nat\nstep : ((Nat, Nat), (Raw, Raw)) -> (Raw, Nat)\ngcd decreasing b\n$ newlang build examples/gcd.surface -o out      # out/gcd.core, out/gcd.cost.core\n$ echo '(1071, 462)' | newlang run out/gcd.core --backend interpreter --cost --measure\nbound:    time 155678, space 6026  (reference model)\nmeasured: time 132051, space 87  (reference model)\n21"},
    D.Cards{[
      D.Card{"452", "core forms in the step that `gcd.surface` compiles to", D.KMeasured{}, src.nl("`nl size` on the files `newlang build` (e676e31) writes for examples/gcd.surface")},
      D.Card{"530,618", "core forms in its predictor, 2,557 of them distinct: the program that computes the bound", D.KMeasured{}, src.nl("`nl size` on gcd.cost.core, reference model")}]},
    D.Ul{[
      "Expressions: equations with patterns, `let`, lambdas, pairs, lists, `case` and `if`. Types are inferred; a signature is written with `::`.",
      "Declarations: `data`, interfaces with laws and their implementations, modules with `import` and `export`, and a prelude in every file.",
      "Tools: `types` prints the inferred interface, `check` proves the file, `ir` shows the first-order program left after erasure, `build` writes the two core files."]},
    D.Claim{D.KMeasured{}, "The three commands above print what is shown, on newlang at e676e31.", "run on olimpo, 2026-12-17: /tmp/nl/result/bin/newlang, built from e676e31"}]}

def s.boundary() -> D.Slide:
  D.Slide{"newlang's surface", "The boundary: one step over raw trees", [
    D.P{"`step` is the whole program. It takes `((|s|, |i|), (s, i))`, the two sizes and then the state and the input, and answers the new state and the output. The host calls it once for each input; the first state is 0."},
    D.P{"State and input arrive as `Raw` trees, and every tree is a valid input: there is no check at the boundary. The program decodes what it was given with `RawPair` and `RawZero`, and says what it answers for everything else."},
    D.Pre{"-- examples/shapes.surface\ndata Shape = Circle Nat | Rect Nat Nat\n\narea :: Shape -> Nat\narea (Circle r) = 3 * r * r\narea (Rect w h) = w * h\n\ndecodeShape (RawPair RawZero (RawPair r RawZero)) = fmapMaybe Circle (decodeNat r)\ndecodeShape (RawPair (RawPair RawZero RawZero) (RawPair w (RawPair h RawZero))) =\n  if Nat w then fmapMaybe (Rect w) (decodeNat h) else Nothing\ndecodeShape _ = Nothing\n\nstep (_, (s, i)) =\n  let shapes = map decodeShape (rawList i)\n  in if all isJust shapes then (s, addAll 1 (map area (catMaybes shapes))) else (s, [])"},
    D.Tbl{["the host writes", "the tree"], [
      ["`0`", "the leaf"],
      ["`n + 1`", "the pair (0, n): a numeral is a spine of leaves"],
      ["`[a, b, c]`", "(a, (b, (c, 0)))"],
      ["a constructor with fields", "`(tag, [fields])`, tags numbered from zero: `Circle 5` is `(0, [5])`, `Rect 7 8` is `(1, [7, 8])`"]],
      src.surf("surface-language.md (Run a program; Boundary and limits), spec.txt 8.1 to 8.5")},
    D.Claim{D.KMeasured{}, "On the input `[(1, [7, 8]), (1, [2, 3]), (0, [5])]` the step answers `[57, 7, 76]`: each area and one more. On `[(2, [1])]` and on `7`, which are not lists of shapes, it answers `0`, the empty list.", "`newlang run shapes.core --backend interpreter` (e676e31), olimpo, 2026-12-17"},
    D.Note{"For generated Haskell and C bindings a program declares `data Input` and `data Output`, or a `wire` alias, and writes the conversions at `step`, as examples/tictactoe.surface does."}]}

def s.oblig() -> D.Slide:
  D.Slide{"newlang's surface", "What the compiler proves before it compiles", [
    D.P{"A file states its obligations beside its code, and the compiler proves each one for all inputs with a symbolic verifier, whether or not anything uses it. A failed proof rejects the module. What is proved is then erased: obligations cost nothing when the step runs."},
    D.Tbl{["you write", "what it asks", "the compiler answers"], [
      ["`law cancel n = pred (succ n) == n`", "a Boolean claim, for every n", "ok"],
      ["`law wrong n = pred n + 1 == n`", "the same; false at 0", "cannot prove: the postcondition of @Wrong.@law.wrong must hold"],
      ["`divide :: Nat -> Nat -> Nat` and `divide x y = x / y`", "the divisor of `/` is a `Positive`, a refinement of `Nat`", "[expected Positive]: cannot prove: the value must satisfy its annotation"],
      ["the same, with `divide x y requires y > 0`", "a contract: every caller must show it", "ok"],
      ["`rem x y requires y > 0 ensures \\r -> r < y`", "a promise about the result", "ok"],
      ["`divide x y = x / y` with no signature, then `half x = divide x 2` and `bad x = divide x 0`", "the requirement is inferred and moves to each caller", "`half` passes; checking @Div3.bad: cannot prove: the value must satisfy its annotation"],
      ["`implementation sub :: Monoid Nat where empty = 0; combine = (-)`", "the interface's laws, at the implementation, with no caller", "checking law sub.associative: cannot prove"]],
      src.check("Law, Wrong, Div, Div2, Rem, Div3, Mon")},
    D.Pre{"-- lib/Prelude.surface\ninterface Magma a where\n  combine :: a -> a -> a\n\ninterface Semigroup a extends Magma a where\n  law associative x y z = combine (combine x y) z === combine x (combine y z)\n\ninterface UnitalMagma a extends Magma a where\n  empty :: a\n  law left x = combine empty x === x\n  law right x = combine x empty === x\n\ninterface Monoid a extends Semigroup a, UnitalMagma a\n\n-- a client: the signature asks for the laws that regrouping needs\nchunk :: Monoid a -> a -> a -> a\nchunk m x y = combine m x (combine m y (empty m))"},
    D.Ul{[
      "Interfaces carry laws: A `Semigroup` is a `Magma` whose `combine` is proved associative, so code that regroups its inputs has a reason to.",
      "No instances: An implementation is a value passed as the first argument, there is no registry, and specialization removes it from the compiled step.",
      "Generic code: `derive unit both choice named` reads a declaration's shape (`structure T`) through four handlers, for the empty payload, a product, an alternative and a constructor's name; equality, folds and maps come from that, per library, not per type.",
      "Modules: An export list hides constructors and `structure T`, so a client can build values and cannot take them apart."]},
    D.Claim{D.KOpen{}, "The proofs are about results, not costs, and the compiler rewrites no code with them. Proof search is bounded: it can reject a true equation, and a valid program when it lacks a fact. Some obligations, through local binders and higher-order parameters, are checked only after specialization.", src.surf("surface-language.md, Scope of equational proofs; Boundary and limits")}]}

def s.recur() -> D.Slide:
  D.Slide{"newlang's surface", "Recursion: a measure, then fuel, then a bound", [
    D.P{"The core's only loop is `iter`, and it takes its turns from a counter in its input (slide 4). So the surface allows recursion, self and mutual, tail or not, only where something provably goes down: that something becomes the loop's fuel, and the fuel is what the predictor's bound is computed from."},
    D.Tbl{["you write", "the compiler answers", "the fuel"], [
      ["`size (Node l _ r) = 1 + size l + size r`", "accepted: structural (spec 11.2)", "from the argument's node count, itself bounded from the sizes at the boundary (11.7)"],
      ["`gcd a 0 = a` and `gcd a b = gcd b (a mod b)`", "`gcd decreasing argument 2`: a measure it inferred (11.5)", "the measure at entry, plus one"],
      ["the same under `gcd a b decreasing b`", "`gcd decreasing b`: a stated measure, proved to go down (11.3)", "the measure at entry, plus one"],
      ["`loop a b = loop b a`", "cannot bound the recursion of @Loop.loop: no argument gets structurally smaller in every recursive call (spec 11.2). State a measure with a decreasing clause (11.3), or pass an explicit fuel argument (11.6b).", "none: rejected"]],
      src.check("Gcd0, Loop, and examples/gcd.surface, examples/tree.surface; the fuel column is spec.txt 11.2, 11.3 and 11.7")},
    D.Ul{[
      "One loop a group: A fuelled repeat drives each recursive group; calls that are not tail calls keep their pending returns on an explicit stack (spec 11.1).",
      "No escape hatch: There are no lexicographic measures and no unproven recursion. The idiom is an explicit fuel parameter, which makes the function structural on the fuel (11.6).",
      "Fuel is settled once: That the fuel of 11.2 and 11.3 suffices is argued for the rules, not proved for each program (11.8)."]},
    D.Claim{D.KMeasured{}, "The bound follows the step, input by input. For gcd under the reference model: on (1071, 462), time 155,678 bounded and 132,051 measured; on (200, 199), 330,510 and 291,513; on (2000, 1999), 36,362,025 and 32,999,771. That last bound takes newlang 75 s to compute.", src.nl("`newlang eval gcd.cost.core` (e676e31) and `nl bound`, `nl measure` on the three boundaries, one run each")},
    D.Note{"Spec 14.7 reserves a second entry that would bound a step from the sizes alone. Today the bound is a program run on the actual input."}]}

# newlang's core in Bend
# ----------------------

def s.nl() -> D.Slide:
  D.Slide{"newlang in Bend", "newlang's core, written again in Bend", [
    D.P{"`nl` is newlang's interpreter host in Bend 2.0.39, in `bend/` on this branch. It reads the `.core` and `.cost.core` files that `newlang build` writes and answers what `newlang eval` and `newlang run --backend interpreter --cost --measure` answer, line for line."},
    D.Cards{[
      D.Card{"40 of 40", "runs print the same 672 lines in both: 5 programs, 2 cost models, 4 ways, 84 steps, each with its bound, its exact cost and its output", D.KTested{}, src.nl("test/parity.sh, the check `nl-parity` of the root flake")},
      D.Card{"18", "laws about the Bend code, proved: Bend's checker, then BendTT's kernel", D.KProved{}, src.nl("LAWS.bend, PROOF.bend; `bend PROOF.bend --verdict` prints ALL PROOFS CHECK, the check `nl-proofs`")},
      D.Card{"2,096", "lines of Bend for 1,224 of Haskell: no fuel it does not need, nothing `@unsafe`", D.KMeasured{}, src.nl("`wc -l` on Core, Cost, Text and Main.bend, and on newlang's Term, Value, Library, Eval, Cost, Text, Report and app/Main.hs")},
      D.Card{"2^48 - 1", "the largest numeral `nl` holds; past it the program stops. Haskell's `Natural` has no limit", D.KMeasured{}, src.nl("Bend 2.0.39's `Nat` is a machine number; the runtime stops with `a Nat past the largest immediate 2^48-1`")}]},
    D.Tbl{["part", "newlang (Haskell)", "`nl` (Bend)"], [
      ["terms, values, the library's defining terms", "`Term.hs`, `Value.hs`, `Library.hs`", "`Core.bend`"],
      ["preparing a term into code with the six intrinsics, and its meaning", "`Eval.hs`", "`Core.bend`"],
      ["the reference machine: a step's exact time, live storage and allocation, under both cost models", "`Cost.hs`", "`Cost.bend`"],
      ["core files, and the host's notation for values", "`Text.hs`, `Value.hs`", "`Text.bend`"],
      ["the host's loop, a cost file's header and report", "`app/Main.hs`, `Report.hs`", "`Main.bend`"],
      ["the surface compiler, the generator of cost programs, the printer of core files", "yes", "not ported: `nl` runs the files newlang builds"],
      ["the C runtime (arena) and the x86-64 back end", "yes", "not ported"],
      ["the predictor's two native shortcuts (`nativeSpine`, `nativeSpace`)", "yes", "not ported: a cost program runs as any other term"]],
      src.nl("What is here")},
    D.Ul{[
      "A term is the list of its factors: Composition is an append and `id` the empty list, so a term is always in newlang's canonical form, and the forms the compiler looks for are prefixes of a list.",
      "Every recursion is on a part of its input: Bend checks termination. The parsers fold over their tokens with a stack of open brackets; a loop counts its fuel's spine down.",
      "The cost machine's state is threaded by hand: It is affine. Live storage is counted by marking cells in an array, with an epoch for each observation, where `Cost.hs` builds a set each time."]},
    D.Claim{D.KOpen{}, "Not proved: that `nl` agrees with newlang on every program and input (only the 40 runs), the cost machine, and the parsers. tictactoe is not among the programs: its cost file did not build in 10 GB.", src.nl("What is checked")}]}

def s.speed() -> D.Slide:
  D.Slide{"newlang in Bend", "Speed: the same work in both", [
    D.P{"The same files and inputs through both implementations, one run at a time, the best of three. Shorter is faster. `nl` is Bend 2.0.39 compiled through C; newlang is GHC's."},
    D.Bars{"nl (Bend)", "newlang (GHC)", [
      D.Group{"`iter(add 2)`, 2*10^7 turns, no intrinsics", [D.Bar{"nl", 3200000, True{}}, D.Bar{"newlang", 1170000, False{}}]},
      D.Group{"gcd's bound at (1071, 462), from the cost file", [D.Bar{"nl", 1183000, True{}}, D.Bar{"newlang", 371000, False{}}]},
      D.Group{"tree's bound, from the cost file", [D.Bar{"nl", 3225000, True{}}, D.Bar{"newlang", 1840000, False{}}]},
      D.Group{"shapes' bound, from the cost file", [D.Bar{"nl", 536000, True{}}, D.Bar{"newlang", 649000, False{}}]},
      D.Group{"gcd: 9 steps, each with its exact cost", [D.Bar{"nl", 85000, True{}}, D.Bar{"newlang", 130000, False{}}]},
      D.Group{"tree: 10 steps, each with its exact cost", [D.Bar{"nl", 380000, True{}}, D.Bar{"newlang", 554000, False{}}]}],
      src.nl("test/bench.tsv and test/bench2.tsv, reference model; the first row is one run of each on a term written for it")},
    D.Tbl{["program, model", "steps only", "with the bound", "with the exact cost", "with both"], [
      ["counter, reference", "0.003 / 0.002", "0.090 / 0.180", "0.008 / 0.003", "0.093 / 0.182"],
      ["counter, digits", "0.003 / 0.002", "0.022 / 0.037", "0.004 / 0.002", "0.023 / 0.038"],
      ["gcd, reference", "0.007 / 0.006", "2.000 / 4.613", "0.130 / 0.085", "2.112 / 4.656"],
      ["gcd, digits", "0.004 / 0.003", "0.169 / 0.099", "0.006 / 0.004", "0.169 / 0.107"],
      ["sumlist, reference", "0.003 / 0.002", "0.184 / 0.222", "0.009 / 0.004", "0.192 / 0.227"],
      ["sumlist, digits", "0.003 / 0.002", "0.125 / 0.081", "0.007 / 0.004", "0.126 / 0.078"],
      ["shapes, reference", "0.004 / 0.009", "9.976 / 0.663", "0.014 / 0.016", "10.028 / 0.646"],
      ["shapes, digits", "0.005 / 0.009", "8.145 / 0.519", "0.011 / 0.013", "8.150 / 0.544"],
      ["tree, reference", "0.009 / 0.028", "21.079 / 6.503", "0.554 / 0.380", "21.466 / 6.423"],
      ["tree, digits", "0.006 / 0.017", "16.417 / 1.637", "0.063 / 0.053", "16.259 / 1.599"]],
      src.nl("test/bench.zsh on test/inputs: the whole host run with its start, wall seconds, newlang / nl (test/bench.tsv)")},
    D.Claim{D.KMeasured{}, "As an interpreter of long loops, `nl` takes 1.8 to 3.9 times as long as newlang (the bounds of counter, gcd, sumlist and tree under the reference model; 2.7 times on the plain loop). About half of its time there is Bend's memory management.", src.nl("test/bench2.tsv; `perf` on the plain loop: 37% in `exec`")},
    D.Claim{D.KMeasured{}, "Measuring a step's exact cost, `nl` is level with newlang or ahead of it in all ten rows. With the bound, the shapes and tree rows do not compare two interpreters: newlang's host makes the cost program again at every start, and `nl` reads the built file (next slide).", src.nl("test/bench.tsv")},
    D.Note{"What runs in parallel in `nl`: a step's bound and the step itself, as two tasks. What does not: one step is one core, since each turn of an `iter` needs the one before, and a pair's two components are too small to pay for a task (tried: 1.20 s against 1.21 s)."}]}

def s.bounds() -> D.Slide:
  D.Slide{"newlang in Bend", "Calculating the bound, in both", [
    D.P{"A step's bound is not a formula over sizes. It is a second program, the predictor, applied to the same boundary value as the step (spec 14.1). So a bound costs twice: making the predictor, which only newlang does, and running it, which both do."},
    D.Tbl{["program, model", "bound (time, space)", "measured (time, space)", "`newlang build`, s", "newlang runs the predictor, s", "`nl` runs it, s", "`nl`: read + prepare + run, ms"], [
      ["counter, reference", "(279997, 8085)", "(234929, 71)", "0.32", "0.423", "1.640", "33 + 6 + 1600"],
      ["counter, digits", "(63, 72)", "(63, 58)", "0.27", "0.012", "0.051", "24 + 2 + 24"],
      ["gcd, reference", "(155678, 6026)", "(132051, 87)", "1.30", "0.371", "1.183", "72 + 37 + 1107"],
      ["gcd, digits", "(585, 84)", "(497, 64)", "0.49", "0.033", "0.068", "39 + 12 + 14"],
      ["sumlist, reference", "(18776, 268)", "(14671, 49)", "0.47", "0.069", "0.198", "39 + 13 + 143"],
      ["sumlist, digits", "(452, 68)", "(396, 49)", "0.42", "0.030", "0.064", "51 + 11 + 8"],
      ["shapes, reference", "(7256, 425)", "(6310, 92)", "12.32", "0.649", "0.536", "155 + 279 + 127"],
      ["shapes, digits", "(4265, 254)", "(3550, 83)", "10.01", "0.519", "0.432", "155 + 238 + 78"],
      ["tree, reference", "(313514, 9446)", "(294616, 199)", "23.44", "1.840", "3.225", "267 + 552 + 2483"],
      ["tree, digits", "(13583, 709)", "(11437, 196)", "19.63", "1.046", "0.875", "246 + 454 + 234"]],
      src.nl("test/bench2.zsh (test/bench2.tsv), one boundary a program: counter at state 300 and input 4000, gcd at (1071, 462), sumlist at [10, 20, 30, 40, 50, 60], shapes at three shapes, tree at 7 after five inserts; measured is `nl host`; `newlang build` is one run")},
    D.Claim{D.KTested{}, "The two implementations compute the same bound: in all ten rows here, and at each of the 84 steps of the 40 parity runs.", src.nl("test/bench2.zsh compares the two answers; test/parity.sh")},
    D.Claim{D.KMeasured{}, "The bound holds in every row. In time it is close: the measured time is 78% to 100% of it. In space it is loose under the reference model (gcd: 6026 bounded, 87 live at the peak) and closer under digits (84 against 64).", src.nl("the table above")},
    D.Claim{D.KMeasured{}, "Making the predictor is the larger cost for the two larger programs. newlang's host with `--cost` makes it again from the step at every start: about 10 s for shapes and 21 s for tree before the first bound, for predictors of 3.9 and 7.6 million forms. `nl` reads the built file, which is why it finishes tree's ten steps in 6.4 s against 21.5 s.", src.nl("test/bench.tsv (with the bound, against steps only); `nl size` on the cost files")},
    D.Claim{D.KMeasured{}, "Running the predictor is where `nl` is slower: under the reference model its run alone is 1.1 s for gcd, 1.6 s for counter and 2.5 s for tree. Under digits, and for shapes, most of `nl`'s time is reading and preparing the file.", src.nl("test/bench2.tsv")},
    D.Claim{D.KOpen{}, "Not built: the generator of cost programs in Bend, so `nl` cannot make a bound for a new program; and a translation of core terms into Bend functions, in place of an interpreter, which is where more speed would come from.", src.nl("What is here")}]}

def s.take() -> D.Slide:
  D.Slide{"what follows", "What each could take from the other", [
    D.Ul{[
      "telomare-laws from newlang: `Iter` gives loops sized by the data instead of a hand-picked tower of `Twice`s. With it a program no longer reads to a depth its text fixes (`sub.not.floor`); what that does to the floor's time and space laws is not worked out here.",
      "telomare-laws from newlang: integer numerals and a typed surface, the other two gaps on its side.",
      "newlang from telomare-laws: bounds from the input's size alone, proofs about the real implementation rather than a model of it, and the one = many = gpu laws.",
      "Both, from this comparison: for programs that state their fuel, the two cores translate into each other with nothing lost in meaning. That is the part of a shared back end these laws cover; costs are not in them."]},
    D.Facts{[
      D.Fact{D.KProved{}, "The floor embeds in newlang, exactly.", src.law("sq.G")},
      D.Fact{D.KProved{}, "The floor is newlang with its fuel said: an adjoint equivalence.", src.law("adj.FG.l, adj.FG.r, adj.GF.l, adj.GF.r, unit.inv, counit.inv")},
      D.Fact{D.KProved{}, "newlang itself has no translation back that is G's adjoint on either side.", src.law("no.unit, no.counit")},
      D.Fact{D.KOpen{}, "All of this is about meaning. Neither side's cost laws are in it: nothing here says what G or F(w) do to a program's time or space bound.", "bend-functor examples/newtel/LAWS.bend at 269e6b5 states no cost law"},
      D.Fact{D.KOpen{}, "\"newlang cut at w\" is the example's own definition. That it agrees with newlang wherever no `Iter` needs more than 2^w turns is not proved.", "bend-functor examples/newtel/Cut.bend at 269e6b5"},
      D.Fact{D.KOpen{}, "The two languages here are bend-squares' copies of the two specs' terms and meanings. newlang's compiler and telomare-laws' implementation are tied to those specs by their own proofs and tests, not by this deck.", "bend-functor examples/newtel/New.bend and Tel.bend at 269e6b5"},
      D.Fact{D.KOpen{}, "Because Bend's templates take only closed arguments, the adjunction is stated for fuelled programs (every w at once) rather than once for each w.", "bend-functor examples/newtel/Cut.bend at 269e6b5: Fuelled"},
      D.Fact{D.KMeasured{}, "Every frame of every rewrite in this deck is computed from G, F, eval and mean; each animation's end is checked against them by a law of the deck.", "this deck's LAWS.bend and PROOF.bend: nix flake check, proofs"}]},
    D.Links{[
      D.Link{"newlang", "https://github.com/sfultong/newlang"},
      D.Link{"bend-squares, with examples/newtel", "https://github.com/hhefesto/bend-squares"},
      D.Link{"Telomare from its laws", "https://telomare-laws.hhefesto.dev"},
      D.Link{"bend-deck", "https://github.com/hhefesto/bend-deck"}]}]}

def deck() -> List<&2, D.Slide>:
  [s.title(), s.share(), s.cores(), s.turns(), s.branch(), s.gtwice(), s.fiter(), s.cut(), s.back(), s.reach(), s.ladder(), s.levels(), s.beyond(), s.surface(), s.boundary(), s.oblig(), s.recur(), s.nl(), s.speed(), s.bounds(), s.take()]
