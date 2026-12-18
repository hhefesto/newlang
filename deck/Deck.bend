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

def src.cmp(+what: String) -> String:
  "compare/ on this branch (its README.md): " ++ what ++ "; telomare-laws at 76ecb5b, newlang at e676e31, `nl` at de75af2; olimpo (16 cores), 2026-12-17"

# The slides
# ----------

def s.title() -> D.Slide:
  D.Slide{"compare and contrast", "newlang and telomare-laws: two total languages over the same trees", [
    D.P{"Both are point-free languages over binary trees with one leaf, made so that a program's time and space are bounded before it runs. Their cores share six forms and differ in two things: how a program branches, and how it repeats."},
    D.P{"This deck sets the two side by side, then carries programs from one to the other with two translations, G (telomare-laws' floor to newlang) and F(w) (newlang to the floor, at a fuel w). The animations are the translations and the programs themselves, run a step at a time."},
    D.P{"Two parts were added on 2026-12-17: newlang's surface language, the one its programs are written in (slides 14 to 17), and newlang's core written again in Bend, with its speed and its bounds set against the Haskell original's (slides 18 to 20). A third part, the same day: the same three programs run in telomare-laws, in newlang and in that Bend core, with their speed and their bounds side by side (slides 21 to 23)."},
    D.P{"A fourth part, 2026-12-18: newtel, a language built from laws alone. Its laws were written first, in Bend, with the three's numbers as the ones to beat; an implementer that saw only those laws built it, proved all eighteen of them, and passed eight of the nine measured ones (slides 24 to 31). Its core is set beside the others form by form on slides 25 and 26."},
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

# The three, run side by side
# ---------------------------

def k.four() -> List<&2, D.Mark>:
  [D.Mark{D.HOther{}, "telomare-laws (Bend, one core)"}, D.Mark{D.HThird{}, "newlang, interpreter (GHC)"}, D.Mark{D.HEven{}, "newlang, arena (C runtime)"}, D.Mark{D.HMine{}, "nl (Bend)"}]

def r.four(+task: String, +tel: U32, +int: U32, +arena: U32, +nl: U32) -> D.Race:
  D.Race{task, [D.Run{D.HOther{}, "telomare-laws", tel}, D.Run{D.HThird{}, "newlang, interpreter", int}, D.Run{D.HEven{}, "newlang, arena", arena}, D.Run{D.HMine{}, "nl", nl}]}

def k.bound() -> List<&2, D.Mark>:
  [D.Mark{D.HOther{}, "telomare-laws: its formula"}, D.Mark{D.HThird{}, "newlang, reference model"}, D.Mark{D.HMine{}, "nl, reference model"}, D.Mark{D.HEven{}, "newlang, digits model"}, D.Mark{D.HOpen{}, "nl, digits model"}]

def r.bound(+task: String, +tel: U32, +href: U32, +nref: U32, +hdig: U32, +ndig: U32) -> D.Race:
  D.Race{task, [D.Run{D.HOther{}, "telomare-laws", tel}, D.Run{D.HThird{}, "newlang, reference", href}, D.Run{D.HMine{}, "nl, reference", nref}, D.Run{D.HEven{}, "newlang, digits", hdig}, D.Run{D.HOpen{}, "nl, digits", ndig}]}

def sh.used(+what: String, +used: U32, +rest: U32) -> D.Share:
  D.Share{what, [D.Part{D.HWin{}, used}, D.Part{D.HOpen{}, rest}]}

def s.three() -> D.Slide:
  D.Slide{"the three, run", "The same three programs, in newlang and in telomare-laws", [
    D.P{"So far the two languages were compared by their cores. Here they run. Three of newlang's example programs (counter, gcd, sumlist) are written again in telomare-laws' own language, and the same inputs go through telomare-laws' command, through newlang (its interpreter and its arena) and through `nl`, newlang's core in Bend."},
    D.Tbl{["program", "in newlang", "in telomare-laws", "what the telomare-laws text must also say"], [
      ["counter", "`step (_, (s, i)) = (rawAdd s i, rawAdd s i)`", "telomare-laws' own `sum.tel`: move one from the input to the total, `^ 32`", "the most turns the loop may take: 2^32"],
      ["gcd", "`gcd a b = gcd b (a mod b)`, with `decreasing b`", "Euclid by subtraction: one loop that only moves cells, `^ 32`", "the most turns, and an algorithm whose bound can be computed"],
      ["sumlist", "`total (x : xs) = rawAdd x (total xs)`", "one loop over (list, sum): move one from the first number to the sum, `^ 32`", "the most turns"]],
      src.cmp("counter.tel, gcd.tel, sumlist.tel; newlang's examples/counter.surface, gcd.surface, sumlist.surface")},
    D.Pre{"# gcd.tel: the state is (a, (b, s)); s counts what was taken from both\na = left\nb = right left\ns = right right\nmore = if(a, if(b, 1, s), if(b, s, 0))            # a pair while there is work\ndec  = (a left, (b left, (s, 0)))                 # (a - 1, (b - 1, s + 1))\nbout = (a, (s, 0))                                # b ran out: go on with (a, s)\naout = (s, (b, 0))                                # a ran out: go on with (s, b)\nturn = if(more, if(a, if(b, dec, bout), aout), same)\ngcd  = (left, (right, 0)) ; turn ^ 32 ; if(a, a, if(b, b, s))\nmain = if(same, (left gcd, 1), (0, 1))"},
    D.Claim{D.KTested{}, "They answer the same: 39 answers over five sessions in telomare-laws, newlang's interpreter and `nl` (a check of the flake), and all 17 timed sessions in every one that answered in time.", src.cmp("parity.sh, the check `tel-parity` of the root flake; the column `answers` of speed.tsv")},
    D.Claim{D.KMeasured{}, "How a program is written decides whether telomare-laws can bound it. Euclid with a remainder loop inside (`gcd-mod.tel`) answers the same, and its bound cannot be computed: it doubles at each of Euclid's turns, and at 32 turns it stops with `a Nat past the largest immediate 2^48-1`. The bound reads sizes only, so it cannot see that a remainder is smaller than its divisor.", src.cmp("`tlb ahead` on gcd-mod.tel with Euclid's loop written `^ 0` to `^ 5`: T.space 25 million, 57 million, 245 million, 4.0 * 10^9, 1.0 * 10^12, then the stop")},
    D.Note{"Two differences are under everything that follows. A number: in telomare-laws n is n pairs; in newlang it is an integer, charged by its digits or, under the reference cost model, by its length. A loop's turns: in telomare-laws the text says the most there can be; in newlang the input does."}]}

def s.tspeed() -> D.Slide:
  D.Slide{"the three, run", "Speed: it turns on how large the numbers are", [
    D.P{"One session of one input, the whole process with its start: wall seconds, the best of three, one run at a time. Shorter is faster."},
    D.Runs{k.four(), [
      r.four("counter: add 1 000", 3000, 4400, 6000, 3500),
      r.four("counter: add 10 000 000", 1666700, 4600, 6100, 3400),
      r.four("gcd of 987 and 610", 3300, 4600, 6500, 4800),
      r.four("gcd of 1 346 269 and 832 040", 471600, 4900, 6500, 5400),
      r.four("sumlist: 10 numbers of 1 000", 4800, 4600, 6400, 4000),
      r.four("sumlist: 10 000 numbers of 1 000 (newlang's interpreter: none in 60 s)", 1616800, 0, 6800, 1149800)],
      src.cmp("bench.zsh, speed.tsv; `nl` with the library native (the digits model's step)")},
    D.P{"telomare-laws against newlang's interpreter on the counter, as the number added grows: ahead while both are at their start, behind once the number's size is the work."},
    D.Ratios{"telomare-laws faster", "newlang's interpreter faster", [
      D.Ratio{"add 10", 161}, D.Ratio{"add 100", 157}, D.Ratio{"add 1 000", 147}, D.Ratio{"add 10 000", 107}, D.Ratio{"add 100 000", 28}, D.Ratio{"add 1 000 000", 4}],
      src.cmp("speed.tsv: newlang_interpreter_s over telomare_s; at 10 000 000 it is 0.003")},
    D.Tbl{["session", "telomare-laws", "newlang, interpreter", "newlang, arena", "`nl`", "`nl`, nothing native"], [
      ["counter: add 10", "0.0036", "0.0058", "0.0061", "0.0033", "0.0033"],
      ["counter: add 10 000", "0.0046", "0.0049", "0.0064", "0.0037", "0.0066"],
      ["counter: add 100 000", "0.0204", "0.0058", "0.0068", "0.0041", "0.0325"],
      ["counter: add 1 000 000", "0.1708", "0.0068", "0.0061", "0.0043", "0.2886"],
      ["counter: add 10 000 000", "1.6667", "0.0046", "0.0061", "0.0034", "2.8513"],
      ["gcd of (89, 55)", "0.0032", "0.0047", "0.0063", "0.0049", "0.0048"],
      ["gcd of (10946, 6765)", "0.0068", "0.0045", "0.0063", "0.0049", "0.0133"],
      ["gcd of (121393, 75025)", "0.0453", "0.0052", "0.0064", "0.0052", "0.0981"],
      ["gcd of (1346269, 832040)", "0.4716", "0.0049", "0.0065", "0.0054", "1.0211"],
      ["sumlist: 3 numbers of 1000", "0.0043", "0.0051", "0.0068", "0.0043", "0.0041"],
      ["sumlist: 100 numbers", "0.0194", "0.0047", "0.0064", "0.0041", "0.7118"],
      ["sumlist: 1 000 numbers", "0.1698", "0.0045", "0.0064", "0.0172", "none in 60 s"],
      ["sumlist: 10 000 numbers", "1.6168", "none in 60 s", "0.0068", "1.1498", "not tried"]],
      src.cmp("speed.tsv, 13 of its 17 rows; seconds")},
    D.Claim{D.KMeasured{}, "On small inputs the four take 3 to 7 ms, and that is their start: telomare-laws and `nl` 3 to 5 ms, newlang's interpreter 4 to 6, its arena 6 to 7.", src.cmp("speed.tsv")},
    D.Claim{D.KMeasured{}, "telomare-laws' time grows with the numbers themselves, about 0.17 microseconds a unit: 1.67 s to add ten million, 0.47 s for the gcd of 1346269 and 832040, 1.62 s to sum ten thousand thousands. newlang holds integers and stays at its start. On the counter the two cross between ten thousand and a hundred thousand.", src.cmp("speed.tsv")},
    D.Claim{D.KMeasured{}, "`nl` keeps up with newlang only with the library native. On the reference model's step, where nothing is native, it is slower than telomare-laws (2.85 s against 1.67 s to add ten million) and summing a list takes 0.71 s for 100 numbers and over 60 s for 1 000. And with the library native its time on a long list still grows faster than the list: 17 ms for 1 000 numbers, 1.15 s for 10 000.", src.cmp("speed.tsv: nl_s and nl_reference_s")},
    D.Claim{D.KOpen{}, "Not explained: newlang's interpreter did not sum 10 000 numbers in 60 s, nor 3 000 in 100 s, where it sums 1 000 in 4.5 ms and its arena sums 10 000 in 7 ms. The cause was not looked for.", src.cmp("speed.tsv; the 3 000 is one run by hand")},
    D.Note{"Each of these programs is one loop, so telomare-laws' `many` and `gpu` have nothing to split, and it ran on one core. Nothing was timed side by side: the times would disturb each other."}]}

def s.tbounds() -> D.Slide:
  D.Slide{"the three, run", "The bound: a formula of the size, or a second program", [
    D.P{"Both know a step's cost before running it, and mean different things by it. telomare-laws has `T.time(p, n)` and `T.space(p, n)`: functions of the program's text and of the input's size n, proved to hold for every program and input, with stated constants that turn them into seconds and bytes (100 ns a step and 5 ms; 32 bytes a cell and 8 MB). newlang has a second program, the predictor, run on the input itself, in the units of a cost model; it states no seconds."},
    D.P{"What it costs to know the bound of one step, before running it:"},
    D.Runs{k.bound(), [
      r.bound("counter: add 10 000 (the step itself: 0.005 s)", 4300, 1033000, 4327000, 14200, 89200),
      r.bound("gcd of 10946 and 6765 (the step itself: 0.005 s)", 4800, 3467200, 14110800, 37700, 232600),
      r.bound("sumlist: 10 numbers of 1 000 (the step itself: 0.005 s)", 3900, 2284100, 9491400, 33000, 174200)],
      src.cmp("ahead.tsv (`tlb ahead`: a whole process that reads the program and the input and prints the two bounds without running the call) and bounds.tsv (`newlang eval` and `nl eval` of the built cost file on the step's boundary)")},
    D.P{"How much of the bound the run then used. Every bar is one bound, as long as the others, cut where the run ended."},
    D.Shares{[D.Mark{D.HWin{}, "used by the run"}, D.Mark{D.HOpen{}, "bounded, not used"}], [
      sh.used("newlang, counter: add 10 000; reference model, time units", 634649, 52688),
      sh.used("newlang, gcd of 10946 and 6765; reference model, time units", 2070112, 311993),
      sh.used("newlang, gcd of 10946 and 6765; digits model, time units", 2356, 299),
      sh.used("telomare-laws, counter written `^ 13`: add 8 000; counted steps", 161555, 59157),
      sh.used("telomare-laws, counter written `^ 13`: add 8 000; microseconds taken, of those promised", 4700, 22371),
      sh.used("telomare-laws, counter written `^ 32`: add 10 000 000; milliseconds taken, of those promised", 1667, 10309260),
      sh.used("telomare-laws, gcd written `^ 32`: 1346269 and 832040; milliseconds taken, of those promised", 472, 15032354)],
      src.cmp("bounds.tsv (newlang's bound and `nl measure`), counted.tsv (`tlb count`: the counted run T.run) and speed.tsv; promised is T.time * 100 ns + 5 ms")},
    D.Tbl{["step", "telomare-laws: T.time", "promised", "taken, s", "newlang, reference: bound, measured (time)", "to compute it, s: newlang / `nl`", "newlang, digits: bound, measured (time)", "to compute it, s: newlang / `nl`"], [
      ["counter: add 10", "103 079 215 276", "2.9 hours", "0.0036", "333, 301", "0.02 / 0.05", "45, 41", "0.014 / 0.030"],
      ["counter: add 10 000", "103 079 245 246", "2.9 hours", "0.0046", "687 337, 634 649", "1.03 / 4.33", "125, 121", "0.014 / 0.089"],
      ["counter: add 100 000", "103 079 515 246", "2.9 hours", "0.0204", "8 137 979, 7 675 933", "10.2 / 43.0", "149, 145", "0.016 / 0.62"],
      ["counter: add 10 000 000", "103 109 215 246", "2.9 hours", "1.6667", "none in 60 s; 1 032 891 441 measured", "none / none", "205, 201", "0.014 / none"],
      ["gcd of (89, 55)", "150 323 855 814", "4.2 hours", "0.0032", "12 622, 10 538", "0.13 / 0.25", "687, 609", "0.038 / 0.065"],
      ["gcd of (10946, 6765)", "150 323 890 948", "4.2 hours", "0.0068", "2 382 105, 2 070 112", "3.47 / 14.1", "2 655, 2 356", "0.038 / 0.23"],
      ["gcd of (121393, 75025)", "150 324 248 362", "4.2 hours", "0.0453", "31 669 212, 28 259 800", "37.0 / none", "4 438, 3 991", "0.041 / 1.79"],
      ["gcd of (1346269, 832040)", "150 328 212 144", "4.2 hours", "0.4716", "none in 60 s; 372 954 937 measured", "none / none", "6 886, 6 226", "0.042 / 19.3"],
      ["sumlist: 3 numbers of 1000", "98 784 253 913", "2.7 hours", "0.0043", "99 281, 84 125", "0.19 / 0.70", "306, 258", "0.033 / 0.076"],
      ["sumlist: 10 numbers", "98 784 267 927", "2.7 hours", "0.0048", "1 665 628, 1 388 855", "2.28 / 9.49", "898, 744", "0.033 / 0.17"],
      ["sumlist: 100 numbers", "98 784 448 107", "2.7 hours", "0.0194", "none in 60 s; 183 274 699 measured", "none / none", "9 147, 7 430", "0.052 / 7.86"],
      ["sumlist: 1 000 numbers", "98 786 249 907", "2.7 hours", "0.1698", "none in 60 s", "none / none", "100 028, 80 008", "0.26 / none"]],
      src.cmp("bounds.tsv, 12 of its 17 steps, and speed.tsv; `none` is a run past 60 s")},
    D.Claim{D.KMeasured{}, "telomare-laws' bound costs almost nothing to know and does not run the program: 4 ms, the process's start, up to tens of thousands of cells of input, then the time to read the input (0.48 s for ten million cells).", src.cmp("ahead.tsv")},
    D.Claim{D.KMeasured{}, "And for these programs it says little: 2.9 hours and 1.6 TB for the counter, 4.2 hours for gcd and 2.7 for sumlist, whatever the input, for runs of 3 ms to 1.7 s. The loops are written `^ 32`, and the bound counts all 2^32 turns: the turns are in the text, not in the input. Written `^ 13`, for numbers under 8192, the counter is promised 25 to 27 ms and takes 3 to 5, and its counted run goes through 33% to 73% of the bounded steps.", src.cmp("bounds.tsv (tel_promised_s, tel_promised_bytes), counted.tsv")},
    D.Claim{D.KMeasured{}, "newlang's bound follows the input and is close: the measured time is 80% to 98% of it in all 27 rows where both were had. Space is loose under the reference model (adding 10 000: 20 044 bounded, 57 live at the peak) and closer under digits (59 against 43).", src.cmp("bounds.tsv: newlang_bound and newlang_measured")},
    D.Claim{D.KMeasured{}, "Under the reference model, where a numeral costs its length, newlang's bound is far dearer than the step it bounds: 1 s to bound adding 10 000, 10 s for 100 000 and over 60 s for a million, for a step that runs in 5 ms; 37 s for the gcd of 121393 and 75025. Under the digits model newlang takes 14 to 52 ms up to a list of a hundred numbers, and 2.3 s for ten thousand.", src.cmp("bounds.tsv: newlang_bound_s")},
    D.Claim{D.KMeasured{}, "`nl` computes the same bounds, in every row where both answered, and is slower at it: 2 to 4 times under the reference model, and under digits its time grows with the numbers (6 s at a million, none in 60 s at ten million) where newlang's stays at 14 ms. The predictor's two native shortcuts are not ported.", src.cmp("bounds.tsv: bench.zsh compares the two bounds and would write DIFFER; nl_bound_s")},
    D.Claim{D.KOpen{}, "Not compared: seconds against seconds. telomare-laws states constants and newlang does not, so newlang's bound cannot be held to a clock here. And three small programs, each one loop, are not a survey: nothing here has branching data, trees, or work that `many` could split.", src.cmp("its README's limits")}]}

# A fourth: newtel, built from its laws
# -------------------------------------

def src.meta(+what: String) -> String:
  "newtel-laws/ on the branch newtel-laws of hhefesto/newlang, at e699ac5: " ++ what ++ "; olimpo (AMD Ryzen 7 3700X, 8 cores, 16 threads), 2026-12-18"

def src.metalaws(+what: String) -> String:
  "newtel-laws/README.md on the branch newtel-laws of hhefesto/newlang, at e699ac5: " ++ what ++ "; the three's numbers measured on olimpo, 2026-12-17"

def k.five() -> List<&2, D.Mark>:
  [D.Mark{D.HOther{}, "telomare-laws"}, D.Mark{D.HThird{}, "newlang, interpreter"}, D.Mark{D.HEven{}, "newlang, arena"}, D.Mark{D.HOpen{}, "nl"}, D.Mark{D.HWin{}, "newtel"}]

def r.five(+task: String, +tel: U32, +int: U32, +arena: U32, +nl: U32, +nt: U32) -> D.Race:
  D.Race{task, [D.Run{D.HOther{}, "telomare-laws", tel}, D.Run{D.HThird{}, "newlang, interpreter", int}, D.Run{D.HEven{}, "newlang, arena", arena}, D.Run{D.HOpen{}, "nl", nl}, D.Run{D.HWin{}, "newtel", nt}]}

def k.ahead() -> List<&2, D.Mark>:
  [D.Mark{D.HOther{}, "telomare-laws: its formula"}, D.Mark{D.HEven{}, "newlang, digits model"}, D.Mark{D.HOpen{}, "nl, digits model"}, D.Mark{D.HWin{}, "newtel: its bound"}]

def r.ahead(+task: String, +tel: U32, +hdig: U32, +ndig: U32, +nt: U32) -> D.Race:
  D.Race{task, [D.Run{D.HOther{}, "telomare-laws", tel}, D.Run{D.HEven{}, "newlang, digits", hdig}, D.Run{D.HOpen{}, "nl, digits", ndig}, D.Run{D.HWin{}, "newtel", nt}]}

def s.meta() -> D.Slide:
  D.Slide{"from its laws", "A fourth: newtel, built from its laws alone", [
    D.P{"The three above were compared as they are. A fourth was then made from what the comparison showed: newtel. First its laws were written, in Bend: its core and what a run costs (`Spec.bend`), eighteen laws to prove (`LAWS.bend`), and nine to measure (M1 to M9 in its README), with the three's numbers from slides 18 to 23 as the ones to beat. Then an implementer was given those seven files and Bend's own guide, and nothing else, and built the language: a core, its bounds, a surface language and a command."},
    D.Anim{"meta", 4n, 2n,
      [D.Band{0n, 1n, "the laws, written first", D.ZDev{}}, D.Band{1n, 1n, "the implementer", D.ZStage{}}, D.Band{2n, 1n, "the gates", D.ZGate{}}, D.Band{3n, 1n, "what came out", D.ZProd{}}], [
      D.Stop{0n, 0n, "README.md", "M1 to M9, measured", D.ZDev{}},
      D.Stop{0n, 1n, "LAWS.bend", "18 laws over Spec.bend", D.ZDev{}},
      D.Stop{1n, 0n, "impl/", "core, bounds, surface", D.ZStage{}},
      D.Stop{1n, 1n, "PROOF.bend", "a def for each law", D.ZStage{}},
      D.Stop{2n, 0n, "the judge", "25 rows, best of ten", D.ZGate{}},
      D.Stop{2n, 1n, "--verdict", "ALL PROOFS CHECK", D.ZGate{}},
      D.Stop{3n, 0n, "MEASURED.md", "8 of 9 pass", D.ZData{}},
      D.Stop{3n, 1n, "newtel-laws", "a branch of hhefesto/newlang", D.ZProd{}}], [
      D.Hop{0n, 2n, "laws", "The implementer reads the seven files and `bend guide`, nothing else: not newlang, not telomare-laws, not nl. It may write only in impl/ and PROOF.bend.", D.Lands{}},
      D.Hop{1n, 3n, "laws", "PROOF.bend imports LAWS.bend and proves each law with a def of its name, about the code in impl/.", D.Lands{}},
      D.Hop{3n, 5n, "proofs", "`bend PROOF.bend --verdict` prints ALL PROOFS CHECK: all eighteen, no `@unsafe`, no foreign code behind a law's names.", D.Lands{}},
      D.Hop{2n, 4n, "build", "impl/build.sh builds the judge from Judge.bend, and newtel's own command; the judge runs the 25 rows of the README, one timed run at a time.", D.Lands{}},
      D.Hop{4n, 6n, "M6", "Sixteen threads against one must be 8 times faster on the two programs that split; they are 6.05 and 6.13. Turned back, recorded, and not weakened (slide 30).", D.Refused{}},
      D.Hop{5n, 7n, "push", "With the proofs checked and the seven files' hashes unchanged, the work was committed and pushed as the branch newtel-laws.", D.Lands{}}],
      src.meta("README.md, impl/MEASURED.md, the log of the branch (9489519, e699ac5)")},
    D.Claim{D.KProved{}, "All eighteen laws are proved of the implementation that was built: `bend PROOF.bend --verdict` prints ALL PROOFS CHECK, with no `@unsafe` in PROOF.bend or impl/.", src.meta("PROOF.bend (9843 lines) and LAWS.bend; Bend 2.0.39, as its flake.nix pins it")},
    D.Claim{D.KMeasured{}, "Eight of the nine measured laws pass. M6, sixteen threads against one, fails: 6.05 and 6.13 times, against 8.", src.meta("impl/MEASURED.md")},
    D.Claim{D.KTested{}, "The seven files of laws are as they were written: their sha256 sums were checked before each of the two commits.", src.meta("sha256sum -c of Spec.bend, LAWS.bend, Bench.bend, Judge.bend, README.md, flake.nix, flake.lock")},
    D.Note{"newtel was measured on 2026-12-18, the three on 2026-12-17, on the same machine. This diagram is written by hand from the branch's files; its stops and hops are not computed."}]}

def src.ast(+what: String) -> String:
  "newtel-laws/Spec.bend at e699ac5 (type T, type Op, mean.go, time.go); newlang's src/Core/Term.hs, Library.hs (Code, compile) and Eval.hs (runRepeat) at e676e31; `nl`'s bend/Core.bend and telomare-laws' Spec.bend at the commits of slide 2: " ++ what

def s.mast() -> D.Slide:
  D.Slide{"from its laws", "newtel's core beside the others, form by form", [
    D.P{"newtel's core has ten forms. Six are the six all of them share. The other four: `If` is the floor's; `Iter` and `Prim` are in neither language's text, but in the code newlang's host prepares a term into before it runs it (`nl` prepares the same code); and `Lit` is a number in one form, as the host holds one in one cell."},
    D.Tbl{["meaning", "telomare-laws' floor", "newlang (and `nl`)", "what newlang's host runs (and `nl`)", "newtel"], [
      ["identity", "`Same`", "`Id`", "`KId` (an empty `KSeq`)", "`Same`"],
      ["the constant leaf", "`Drop`", "`Zero`", "`KZero`", "`Drop`"],
      ["projections", "`Left`, `Right`", "`Fst`, `Snd`", "`KFst`, `KSnd`", "`Left`, `Right`"],
      ["pairing", "`Both{p, q}`", "`Pair f g`", "`KPair`", "`Both{p, q}`"],
      ["composition", "`Then{p, q}`", "`Comp f g`", "`KSeq` (`KThen` in `nl`)", "`Then{p, q}`"],
      ["branching", "`If{t, p, q}`", "none: `cond`, derived from three `Iter`s", "two `KRepeat`s, the test's answer their counter", "`If{c, p, q}`: only the arm chosen runs and is charged"],
      ["repetition", "`Twice{p}`: the turns are in the text", "`Iter f`: a turn for each pair of a counter in the input", "`KRepeat h`: a turn for each pair of the counter, and h's answer may end the loop", "`Iter{h}`: `KRepeat`, as a form of the language"],
      ["a number n", "n pairs, written out", "n pairs, written out: 2n + 1 forms", "a value `N{n}`: one cell", "`Lit{n}`: one form, one cell"],
      ["arithmetic", "loops of `Twice`", "library terms: add is 45 forms", "`KPrim`: the library's terms, found in the text and run natively", "`Prim{o}`: one form, one step"],
      ["forms", "8", "7", "7 (8 in `nl`), and 6 primitives", "10, and 9 operations"]],
      src.ast("the forms of each language's type of terms")},
    D.Pre{"# newtel (newtel-laws/Spec.bend)           # what newlang's host runs (nl: bend/Core.bend)\ntype T is Data:                            type Code is Data:\n  Same{}                                     KId{}\n  Drop{}                                     KZero{}\n  Left{}                                     KFst{}\n  Right{}                                    KSnd{}\n  Both{p: T, q: T}                           KPair{+f: Code, +g: Code}\n  Then{p: T, q: T}                           KThen{+f: Code, +g: Code}\n  If{c: T, p: T, q: T}                       # none: two KRepeats\n  Iter{h: T}                                 KRepeat{+h: Code}\n  Lit{k: Nat}                                # none: n KPairs deep\n  Prim{o: Op}                                KPrim{p: Prim}\n\ntype Op is Data:                           type Prim is Data:\n  Add{} Sub{} Mul{} Div{} Lt{} Eq{}          PAdd{} PMonus{} PMul{} PDivmod{} PLt{} PEq{}\n  Bits{} Nodes{} Cells{}                     # none: the sizes are not in newlang's library"},
    D.Note{"The two types are shown in newtel's order; `nl`'s lists the same forms in another. The data is the same in all four: one atom and one pair, and the number n is the atom under n pairs."}]}

def s.mfrom() -> D.Slide:
  D.Slide{"from its laws", "Where each new form comes from", [
    D.P{"newlang keeps its text to seven forms and recovers branching, loops that stop and arithmetic as patterns: `cond` and `Repeat` are written with `Iter`, and add, mul and the rest are library terms. Its host undoes part of that before it runs a term: a branch becomes two `KRepeat`s, and with intrinsics on, a library term it recognizes becomes a `KPrim`. newtel writes those forms in the language itself, where its laws and its bound can see them."},
    D.Anim{"ast", 4n, 5n,
      [D.Band{0n, 1n, "telomare-laws' floor", D.ZWorld{}}, D.Band{1n, 1n, "newlang's text (and nl's)", D.ZDev{}}, D.Band{2n, 1n, "what newlang's host runs", D.ZStage{}}, D.Band{3n, 1n, "newtel", D.ZProd{}}], [
      D.Stop{0n, 0n, "If{t, p, q}", "the floor's branch", D.ZWorld{}},
      D.Stop{0n, 2n, "Twice{p}", "turns fixed by the text", D.ZWorld{}},
      D.Stop{1n, 1n, "cond", "derived: three Iters", D.ZDev{}},
      D.Stop{1n, 3n, "Iter f", "turns from the input", D.ZDev{}},
      D.Stop{1n, 4n, "add, mul, ...", "add: 45 forms", D.ZDev{}},
      D.Stop{2n, 3n, "KRepeat h", "and h may end the loop", D.ZStage{}},
      D.Stop{2n, 4n, "KPrim p", "found in the text", D.ZStage{}},
      D.Stop{3n, 0n, "If{c, p, q}", "one form, one arm charged", D.ZProd{}},
      D.Stop{3n, 3n, "Iter{h}", "KRepeat, in the language", D.ZProd{}},
      D.Stop{3n, 4n, "Lit{k}, Prim{o}", "one form, one step", D.ZProd{}}], [
      D.Hop{0n, 7n, "If", "newtel keeps the floor's branch as one form: c chooses, and only the arm chosen runs and is charged (Spec.bend's mean.go and time.go).", D.Lands{}},
      D.Hop{2n, 7n, "cond", "newlang's branch is derived from three loops: `cond(fst, id, snd)` is 22 forms. newtel does not take it.", D.Refused{}},
      D.Hop{1n, 8n, "Twice", "newtel has no `Twice`: `Then{p, p}` says the same, and a loop's turns come from its input, not from its text.", D.Refused{}},
      D.Hop{3n, 5n, "prepare", "newlang's host prepares `Iter f` as a `KRepeat` whose body always goes on, and the derived `Repeat`, whose stopped state is a fixed point, as one that can end.", D.Lands{}},
      D.Hop{5n, 8n, "Iter", "newtel's `Iter{h}` is `KRepeat`: on (fuel, state), a turn for each pair of the fuel; h answers (go, state), and the atom for go ends the loop. The turns it does not run cost nothing.", D.Lands{}},
      D.Hop{4n, 6n, "intrinsics", "With intrinsics on, newlang's host finds the library's defining terms in a prepared composition and runs each as a `KPrim`.", D.Lands{}},
      D.Hop{6n, 9n, "Prim", "newtel writes arithmetic in the text: nine `Prim`s, one step and one made cell each whatever the numbers (`Div` three cells), and `Lit{k}`, the number k in one form.", D.Lands{}}],
      src.ast("this diagram")},
    D.Tbl{["newlang's text", "forms in newlang (its `termSize`)", "the same in newtel", "forms in newtel"], [
      ["add", "45", "`Prim{Add}`", "1"],
      ["monus", "43", "`Prim{Sub}`", "1"],
      ["mul", "97", "`Prim{Mul}`", "1"],
      ["lt", "74", "`Prim{Lt}`", "1"],
      ["eq", "141", "`Prim{Eq}`", "1"],
      ["divmod", "228", "`Prim{Div}`", "1"],
      ["`cond(fst, id, snd)`: id where fst is 0, else snd", "22", "`If{Left, Right, Same}`", "4"],
      ["the number 100", "201", "`Lit{100}`", "1"]],
      "`size` of `nl`'s bend/Core.bend (newlang's termSize) on addT, monusT, mulT, ltT, eqT, divmodT, cond(fst(), Id{}, snd()) and nat(100n), run with Bend 2.0.39 on olimpo, 2026-12-18; newtel's counted by hand from Spec.bend's type T"},
    D.Claim{D.KProved{}, "What newtel's implementation answers and counts is what Spec.bend says of these forms: for every term and datum, its answer is the term's meaning (law `one`), and its steps and cells are the run's, none added and none left out (laws `steps`, `cells`).", src.meta("LAWS.bend's one, steps and cells, proved in PROOF.bend; `bend PROOF.bend --verdict` prints ALL PROOFS CHECK")},
    D.Note{"The diagram is written by hand from the four languages' sources; its stops and hops are not computed. What newtel's forms mean and cost is from its Spec.bend."}]}

def s.mlaws() -> D.Slide:
  D.Slide{"from its laws", "What is proved, and what is measured", [
    D.P{"What Bend can state is proved: eighteen laws about answers, costs and bounds. What it cannot (speed, memory, threads, a session with the world) is measured by the judge against the README's numbers."},
    D.Tiles{[D.Mark{D.HThird{}, "proved in Bend"}, D.Mark{D.HWin{}, "measured: pass"}, D.Mark{D.HLose{}, "measured: fail"}], [
      D.Tile{D.HThird{}, "`whole`"}, D.Tile{D.HThird{}, "`number`"}, D.Tile{D.HThird{}, "`pair`"}, D.Tile{D.HThird{}, "`length`"}, D.Tile{D.HThird{}, "`total`"}, D.Tile{D.HThird{}, "`one`"},
      D.Tile{D.HThird{}, "`many`"}, D.Tile{D.HThird{}, "`steps`"}, D.Tile{D.HThird{}, "`cells`"}, D.Tile{D.HThird{}, "`closed`"}, D.Tile{D.HThird{}, "`ahead`"}, D.Tile{D.HThird{}, "`time`"},
      D.Tile{D.HThird{}, "`space`"}, D.Tile{D.HThird{}, "`flat`"}, D.Tile{D.HThird{}, "`exact_time`"}, D.Tile{D.HThird{}, "`exact_space`"}, D.Tile{D.HThird{}, "`lawful`"}, D.Tile{D.HThird{}, "`bounded`"},
      D.Tile{D.HWin{}, "M1 the same answers"}, D.Tile{D.HWin{}, "M2 a bound on every row"}, D.Tile{D.HWin{}, "M3 the bound is close"}, D.Tile{D.HWin{}, "M4 the bound is cheap"}, D.Tile{D.HWin{}, "M5 one core is fast"},
      D.Tile{D.HLose{}, "M6 many cores, 8 times"}, D.Tile{D.HWin{}, "M7 bounds are real"}, D.Tile{D.HWin{}, "M8 a program in the world"}, D.Tile{D.HWin{}, "M9 laws are checked"}],
      src.meta("PROOF.bend --verdict; impl/MEASURED.md, its table of verdicts")},
    D.Tbl{["law", "what it says"], [
      ["`whole`", "Every datum can be kept as the implementation keeps data, and nothing is lost."],
      ["`number`, `pair`, `length`", "A number made at once is the number; a pair is the pair of its data; a value read as a number is its right spine, counted."],
      ["`total`, `one`, `many`", "Every term answers every datum; on one core it answers what it means; on every core the same."],
      ["`steps`, `cells`", "The steps and cells the implementation counts are the run's: none added, none left out."],
      ["`closed`, `ahead`", "A bound is a term with no loop, and computing it takes no more steps than its text is long, whatever the datum."],
      ["`time`, `space`", "No run takes more steps, or holds more cells, than its bound says."],
      ["`flat`, `exact_time`, `exact_space`", "A term with no loop always has a bound, and it is exact: the very steps and cells of the run."],
      ["`lawful`, `bounded`", "A law stated in an accepted text of the surface language is true of every datum, and the step of an accepted text has a bound."]],
      src.metalaws("its table of laws")},
    D.Claim{D.KOpen{}, "A term with loops may have no bound, and is then refused: not every term can have one, since a bound has no loop and some costs grow faster than any loop-free term can count. Which programs must have one is said by the measured laws (M2), not proved.", src.metalaws("The laws")}]}

def s.mspeed() -> D.Slide:
  D.Slide{"from its laws", "Speed: newtel beside the three", [
    D.P{"The largest row of each of the three programs, whole process, wall time: newtel's the best of ten, the three's the best of three. Shorter is faster."},
    D.Runs{k.five(), [
      r.five("counter: add 10 000 000", 1666700, 4600, 6100, 3400, 2700),
      r.five("gcd of 1 346 269 and 832 040", 471600, 4900, 6500, 5400, 2770),
      r.five("sumlist: 10 000 numbers of 1 000 (newlang's interpreter: none in 60 s)", 1616800, 0, 6800, 1149800, 6490)],
      src.meta("impl/MEASURED.md, `judge one ... +RTS --threads 1`; the three's from compare/speed.tsv (slide 22)")},
    D.P{"newtel against the best of the three on the row, whichever it was (M5): to the right, newtel faster."},
    D.Ratios{"newtel faster", "the best of the three faster", [
      D.Ratio{"counter 10", 131}, D.Ratio{"counter 100", 111}, D.Ratio{"counter 10 000 000", 126}, D.Ratio{"gcd 10", 125}, D.Ratio{"gcd 30", 177}, D.Ratio{"sumlist 1 000", 141}, D.Ratio{"sumlist 10 000", 105}, D.Ratio{"loop 20 000 000", 1690}],
      src.meta("impl/MEASURED.md (one wall) against the README's M5 table (today's best, ms): 3.3/2.52, 2.8/2.53, 3.4/2.70, 3.2/2.55, 4.9/2.77, 4.5/3.19, 6.8/6.49, 1170/69.24")},
    D.Claim{D.KMeasured{}, "On one thread newtel is within the limit on all 25 rows: 2.52 to 3.19 ms where the limit is 5, 6.49 ms on sumlist 10 000 (newlang's arena: 6.8), 69 ms for 20 million turns of a loop (newlang: 1170, nl: 3200), and 214 and 254 ms for the two programs that split, held to 3000 and 3600.", src.meta("impl/MEASURED.md, M5")},
    D.Claim{D.KMeasured{}, "Its numbers stay at the process's start where telomare-laws' grow with them: a number is one cell, not a spine of that many pairs.", src.meta("impl/MEASURED.md, the rows; telomare-laws from compare/speed.tsv")},
    D.Claim{D.KOpen{}, "Not the same work to the letter: the three's sessions read their input as text, and `judge` builds its input inside the process. newtel's own command, which reads text, answered the README's sessions of counter, gcd and sumlist in 2.83, 2.98 and 2.82 ms (M8, slide 31).", src.metalaws("M5")},
    D.Note{"The register loops' times moved with where the C compiler placed them: code that those runs never execute made `one maptree` take 250 ms instead of 213, until two constructors were moved. The numbers here are of the build delivered."}]}

def s.mbounds() -> D.Slide:
  D.Slide{"from its laws", "The bound: known in 3 ms, and the run's own", [
    D.P{"newtel finds a step's bound without running it: it runs the step on the shapes of its datum, a run whose own cost the law `ahead` keeps to the length of the bound's text. What it costs to know the bound of the largest row (whole process; 0 is none within a minute):"},
    D.Runs{k.ahead(), [
      r.ahead("counter: add 10 000 000 (nl: none)", 484000, 13900, 0, 2670),
      r.ahead("gcd of 1 346 269 and 832 040", 105000, 42300, 19322000, 2860),
      r.ahead("sumlist: 10 000 numbers (nl: none)", 433000, 2281000, 0, 4250)],
      src.meta("impl/MEASURED.md, `judge bound ... +RTS --threads 1`, wall; the three's from the README's M4 table")},
    D.P{"How much of the bound the run used. Every bar is one bound, as long as the others, cut where the run ended."},
    D.Shares{[D.Mark{D.HWin{}, "used by the run"}, D.Mark{D.HOpen{}, "bounded, not used"}], [
      sh.used("newtel, gcd 30: steps", 381, 0),
      sh.used("newlang, digits model, gcd 30: steps", 6226, 660),
      sh.used("newtel, sumlist 1 000: steps", 14013, 0),
      sh.used("newlang, digits model, sumlist 1 000: steps", 80008, 20020),
      sh.used("newtel, gcd 15: steps", 201, 12),
      sh.used("newtel, gcdmod 10: steps (a loop inside Euclid's)", 305, 10312),
      sh.used("telomare-laws, gcd written `^ 32`: milliseconds taken, of those promised", 472, 15032354)],
      src.meta("impl/MEASURED.md, M3 (bound and cost); newlang's and telomare-laws' from the README's M3 table and compare/bounds.tsv (slide 23)")},
    D.Claim{D.KProved{}, "A bound is a term with no loop (`closed`), computing it takes no more steps than its text is long (`ahead`), and no run goes past it in steps or cells (`time`, `space`). A term with no loop always has one, and it is exact (`flat`, `exact_time`, `exact_space`).", src.meta("PROOF.bend --verdict, ALL PROOFS CHECK")},
    D.Claim{D.KMeasured{}, "On the 20 rows held to a ratio the bound is the counted run to the step on all but two (gcd 15: 1.060, gcd 25: 1.037), and its cells to within 8%. The ratios to beat were newlang's under digits, its closest: 1.02 to 1.25 in steps, 1.18 to 1.46 in cells.", src.meta("impl/MEASURED.md, M3")},
    D.Claim{D.KMeasured{}, "gcdmod is where the bound is far: 34.8 times the steps at K = 10, 4451 at 20, 558 418 at 30. Its inner loop's fuel is the dividend and its turns are the quotient, which nothing that does not run the loop can know; the README holds it to no ratio.", src.meta("impl/MEASURED.md, M3")},
    D.Claim{D.KMeasured{}, "Knowing the bound costs `ms 0` or `ms 1` inside the process on the 23 chain rows, and does not grow with the input; on maptree 10 ms against 220 for the run. The first measure was 22 ms, over its limit of 20.9; the run on shapes was then made to analyse a term once for both halves of a `Both`, the same bound to the step, the sharing proved.", src.meta("impl/MEASURED.md, M4")},
    D.Claim{D.KMeasured{}, "The bounds are real against telomare-laws' constants: every run within 5 ms + 100 ns a step, and in 8 MB + 64 bytes a cell (maptree: 5108 kB against 12 194).", src.meta("impl/MEASURED.md, M7")}]}

def s.mcores() -> D.Slide:
  D.Slide{"from its laws", "Many cores: six times, and this machine's ceiling", [
    D.P{"Two programs split: `maptree 12 10000` and `sumrange 12 10000`, trees of `Both`s twelve deep whose 4096 leaves each run a loop of about ten thousand turns. M6 asks sixteen threads to be 8 times faster than one, whole process."},
    D.Runs{[D.Mark{D.HOther{}, "`judge one`, 1 thread"}, D.Mark{D.HWin{}, "`judge many`, 16 threads"}], [
      D.Race{"maptree 12 10000", [D.Run{D.HOther{}, "one, 1 thread", 213680}, D.Run{D.HWin{}, "many, 16 threads", 35330}]},
      D.Race{"sumrange 12 10000", [D.Run{D.HOther{}, "one, 1 thread", 253680}, D.Run{D.HWin{}, "many, 16 threads", 41390}]}],
      src.meta("impl/MEASURED.md, M6")},
    D.P{"`judge many` inside the process, against itself on one thread, as threads are added (best of five):"},
    D.Ratios{"faster than one thread", "slower", [
      D.Ratio{"maptree, 2 threads", 192}, D.Ratio{"maptree, 4", 354}, D.Ratio{"maptree, 8", 633}, D.Ratio{"maptree, 12", 653}, D.Ratio{"maptree, 16", 653},
      D.Ratio{"sumrange, 2 threads", 195}, D.Ratio{"sumrange, 4", 365}, D.Ratio{"sumrange, 8", 646}, D.Ratio{"sumrange, 12", 630}, D.Ratio{"sumrange, 16", 663}],
      src.meta("impl/MEASURED.md, M6: `ms` 209, 109, 59, 33, 32, 32 (maptree) and 252, 129, 69, 39, 40, 38 (sumrange) on 1, 2, 4, 8, 12, 16 threads")},
    D.Tbl{["how many copies of `judge one maptree 12 10000` at once", "ms each"], [
      ["1, pinned to one CPU", "214"],
      ["8, one a core", "218 to 228"],
      ["2, on the two threads of one core", "428 and 429"],
      ["16, on all 16 CPUs", "429 to 477"]],
      src.meta("impl/MEASURED.md, M6: why 8 is out of reach")},
    D.Claim{D.KMeasured{}, "M6 fails on its ratio: 6.05 on maptree and 6.13 on sumrange, against 8. Its other parts pass: `many` on one thread is within 1.1 times `one`, and on the 23 chain rows sixteen threads cost nothing (the largest gap 7.05 ms against 6.49).", src.meta("impl/MEASURED.md, M6")},
    D.Claim{D.KMeasured{}, "8 is out of this machine's reach on these loops. It has 8 cores; a core's second thread adds nothing to a loop in registers (two copies on one core run half as fast each), so sixteen copies do 16 * 214 / 477 = 7.2 times the work of one. Bend's own tree of 4096 parallel calls, with no newtel in it, reaches the same 7.2.", src.meta("impl/MEASURED.md, M6")},
    D.Claim{D.KDecided{}, "Accepted as unreachable on this machine and recorded so; M6 stays failed, and the law is not changed.", src.meta("impl/MEASURED.md, M6; decided 2026-12-18")},
    D.Claim{D.KOpen{}, "Not measured: a machine with more than 8 cores. The README's ceiling of about 12 times was measured on work whose second hardware threads help; these loops' are not.", src.meta("impl/MEASURED.md, M6")}]}

def s.mworld() -> D.Slide:
  D.Slide{"from its laws", "What you write in newtel, and the laws it checks", [
    D.P{"newtel's surface language is the implementer's own design: a step from a state and an input to a new state and an answer, loops that say their fuel, and laws. gcd, as it was given to the judge:"},
    D.Pre{"; The loop's state is (x, y). A turn with y not 0 goes on with\n; (y, x % y); a turn with y = 0 stops, and x is the answer.\n; The fuel: 2 * bits(a + b) + 2 turns are always enough.\n(step (state (a b))\n  (pair state\n    (left\n      (loop (+ (* 2 (bits (+ a b))) 2) (pair a b) (x y)\n        (if y\n          (pair 1 (pair y (% x y)))\n          (pair 0 (pair x y)))))))"},
    D.Tbl{["program", "lines out (the README's)", "on 16 threads", "the bound of each step, with `--bound` (steps cells)", "whole session"], [
      ["counter", "5 12 12 312 4312 4324 1004324", "the same", "11 8; 11 10; 11 9; 11 10; 11 10; 11 10; 11 10", "2.83 ms"],
      ["gcd", "21 1 5 5 12 0 1 1 1 1", "the same", "369 39; 201 39; 145 32; 145 36; 201 39; 61 32; 341 39; 397 39; 369 39; 481 39", "2.98 ms"],
      ["sumlist", "6 0 210 7 3000 5", "the same", "55 27; 13 15; 97 39; 55 23; 55 27; 27 19", "2.82 ms"]],
      src.meta("impl/MEASURED.md, M8: `impl/bin/newtel impl/examples/P.nt < impl/examples/lines/P.in`")},
    D.Tbl{["law, in newtel", "printed", "status"], [
      ["`(law add-sub (n) (= (- (+ n 1) 1) n))`, `sum-nil`, `sum-one`, `map-length`", "`accepted`", "0"],
      ["`(law sub-add (n) (= (+ (- n 1) 1) n))`: false at 0", "`newtel: refused: law sub-add: not proved`", "1"],
      ["`(law sub-swap (a b) (= (- a b) (- b a)))`", "`newtel: refused: law sub-swap: not proved`", "1"],
      ["`(law sum-zero (xs) (= (sum xs) 0))`", "`newtel: refused: law sum-zero: not proved`", "1"]],
      src.meta("impl/MEASURED.md, M9: `impl/bin/newtel ... --check`")},
    D.Claim{D.KProved{}, "No law is tried on examples: a text is accepted when rewriting makes each law's two sides the same expression, and that this means the law holds for every argument is the law `lawful`. An accepted text's step has a bound (`bounded`).", src.meta("PROOF.bend --verdict; impl/MEASURED.md, M8 and M9")},
    D.Claim{D.KMeasured{}, "A number it cannot hold stops the command with a message and status 1, and no answer: tried with a number past 2^48 in the input, and with a sum past it. Bend holds a `Nat` in 48 bits, and since a pair carries its nodes the counter stops from a total of 2^47.", src.meta("impl/MEASURED.md, M8")},
    D.Claim{D.KOpen{}, "Which true laws rewriting cannot reach, and so refuses, was not looked for.", src.metalaws("What the laws leave open")}]}

def s.take() -> D.Slide:
  D.Slide{"what follows", "What each could take from the other", [
    D.Ul{[
      "telomare-laws from newlang: `Iter` gives loops sized by the data instead of a hand-picked tower of `Twice`s. With it a program no longer reads to a depth its text fixes (`sub.not.floor`); what that does to the floor's time and space laws is not worked out here.",
      "telomare-laws from newlang: integer numerals and a typed surface, the other two gaps on its side.",
      "newlang from telomare-laws: bounds from the input's size alone, proofs about the real implementation rather than a model of it, and the one = many = gpu laws.",
      "From the runs (slides 21 to 23): telomare-laws' bound is nearly free to know and comes in seconds, but it counts the turns the text allows, which here is 2^32 for a run of milliseconds. newlang's follows the input to within a fifth, and costs a run of its own that can be thousands of times the step's. A bound from the input's size alone that is as close as the predictor's is what neither has.",
      "From newtel (slides 24 to 31): a bound found without running the step, on its datum's shapes, proved to hold and exact on terms with no loop; on the rows measured it is the counted run to within 6% in steps and costs a process's start to know. It is far only where a loop's turns come from what an inner loop computes (gcdmod). Built from laws by an implementer that saw nothing else, and as fast as the best of the three or faster on every row the three ran.",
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
      D.Link{"newtel, from its laws (the branch newtel-laws)", "https://github.com/hhefesto/newlang/tree/newtel-laws/newtel-laws"},
      D.Link{"bend-deck", "https://github.com/hhefesto/bend-deck"}]}]}

def deck() -> List<&2, D.Slide>:
  [s.title(), s.share(), s.cores(), s.turns(), s.branch(), s.gtwice(), s.fiter(), s.cut(), s.back(), s.reach(), s.ladder(), s.levels(), s.beyond(), s.surface(), s.boundary(), s.oblig(), s.recur(), s.nl(), s.speed(), s.bounds(), s.three(), s.tspeed(), s.tbounds(), s.meta(), s.mast(), s.mfrom(), s.mlaws(), s.mspeed(), s.mbounds(), s.mcores(), s.mworld(), s.take()]
