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

# The slides
# ----------

def s.title() -> D.Slide:
  D.Slide{"compare and contrast", "newlang and telomare-laws: two total languages over the same trees", [
    D.P{"Both are point-free languages over binary trees with one leaf, made so that a program's time and space are bounded before it runs. Their cores share six forms and differ in two things: how a program branches, and how it repeats."},
    D.P{"This deck sets the two side by side, then carries programs from one to the other with two translations, G (telomare-laws' floor to newlang) and F(w) (newlang to the floor, at a fuel w). The animations are the translations and the programs themselves, run a step at a time."},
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
  [s.title(), s.share(), s.cores(), s.turns(), s.branch(), s.gtwice(), s.fiter(), s.cut(), s.back(), s.reach(), s.ladder(), s.levels(), s.beyond(), s.take()]
