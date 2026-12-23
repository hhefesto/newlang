# newlang and telomare-laws, compared: the slides. What a slide says is
# this value; how it looks is bend-deck's view of it. Every animation's
# frames come from Moves.bend, which runs the translations and the
# meanings themselves. The short deck (18 slides, 2026-12-22, ouro
# first): the 32-slide one of 2026-12-16 to 18 is this file at 19265c6.

import Base
import ./bend-deck/Doc.bend as D
import ./Moves.bend as M

# Where things come from
# ----------------------

def src.both() -> String:
  "newlang (github.com/sfultong/newlang) at e676e31: src/Core/Term.hs, src/Core/Value.hs, proofs/bend/Spec.bend (the same seven forms at 6f9d830, in src/Core/Syntax.hs; Spec.bend unchanged); telomare-laws (~/src/telomare-laws, a local repository) at 76ecb5b: Spec.bend, impl/Telomare.bend; read on 2026-12-16"

def src.law(+names: String) -> String:
  "bend-functor examples/newtel/LAWS.bend at 269e6b5: " ++ names ++ "; proved in its PROOF.bend (check.zsh: 33 of 33 files ALL PROOFS CHECK, Bend 2.0.39 and upstream 0e2f38f7, 2026-12-16)"

def src.moves(+name: String) -> String:
  "computed by this deck's Moves.bend, on bend-functor's copies of the two languages (examples/newtel at 269e6b5); this deck's law " ++ name ++ " ties its end to what the translation or the meaning answers"

def src.up(+what: String) -> String:
  "newlang (github.com/sfultong/newlang) at 6f9d830: " ++ what ++ "; read and run on olimpo, 2026-12-22"

def src.run(+what: String) -> String:
  "compare/ on this branch (its README.md): " ++ what ++ "; newlang at 6f9d830, telomare-laws at 76ecb5b, `nl` at de75af2, newtel at e699ac5; olimpo (8 cores, 16 threads), 2026-12-22, best of 3, every run reading its input afresh"

def src.meta(+what: String) -> String:
  "newtel-laws/ on the branch newtel-laws of hhefesto/newlang, at e699ac5: " ++ what ++ "; olimpo (AMD Ryzen 7 3700X, 8 cores, 16 threads), 2026-12-18"

def src.dep(+what: String) -> String:
  "dependent/ on this branch (its README.md): " ++ what ++ "; newlang at 6f9d830, Bend 2.0.39 with BendTT (newlang's proof-tools); olimpo, 2026-12-22"

def src.ouro(+what: String) -> String:
  "the branch ouro of hhefesto/newlang, newlang 6f9d830 and one commit (ebea286): " ++ what ++ "; run on olimpo, 2026-12-22"

def src.vs(+what: String) -> String:
  "compare/ on this branch: " ++ what ++ "; telomare-laws at 76ecb5b, newlang at e676e31 (bounds.tsv at 6760aef) and 6f9d830, newtel at e699ac5 (its impl/MEASURED.md), ouro at ebea286 (newlang 6f9d830 and one commit); olimpo, 2026-12-22"

# How far above the run a bound is, in powers of ten: a bar is ten of them.
def k.loose() -> List<&2, D.Mark>:
  [D.Mark{D.HLose{}, "how far above the run the bound is, in powers of ten"}, D.Mark{D.HEven{}, "the rest of ten powers of ten"}]

def sh.loose(+what: String, +tenths: U32) -> D.Share:
  D.Share{what, [D.Part{D.HLose{}, tenths}, D.Part{D.HEven{}, U32.sub(100, tenths)}]}

# The slides
# ----------

def s.title() -> D.Slide:
  D.Slide{"ouro", "ouro: newlang that certifies gcd and sumlist and proves what its compiler wrote, beside every version before it", [
    D.P{"ouro is newlang 6f9d830 and one commit (ebea286, the branch ouro of hhefesto/newlang). It is the fifth version of one idea, a total language over binary trees whose programs' time and space are bounded before they run: telomare-laws, newlang e676e31, newtel, newlang 6f9d830, and ouro. This deck sets ouro against all four, and says where it is worse."},
    D.P{"Eighteen slides. ouro first: against the four before it (2), the bound across all five (3), where ouro is worse (4), and its three changes, each before and after (5 to 8). Then the versions before it: the cores of newlang and telomare-laws and the translations between them (9 to 11), what newlang changed in five days (12), the three programs run (13) and bounded (14), newtel, built from its laws (15, 16), dependent types in newlang beside Bend and Agda (17), and what follows (18). The long deck of 2026-12-16 to 18 is `deck/` at 19265c6."},
    D.Cards{[
      D.Card{"5 of 6", "program-and-model pairs whose time ouro certifies before the run, in 7 microseconds to 0.33 ms; newlang 6f9d830 certified 1", D.KMeasured{}, src.ouro("test/certified.zsh, certified2.tsv; compare/ouro.tsv")},
      D.Card{"5 laws", "proved in Bend of the program ouro's compiler wrote for counter (`--emit bend`), and 6 broken versions refused", D.KProved{}, src.ouro("proofs/bend/artifact/, `--verdict`: ALL PROOFS CHECK")},
      D.Card{"2.5 to 2.7 billion", "times the run: how loose ouro's new certificates are, where the predictor they replace is 1.02 to 1.25 (slide 4)", D.KMeasured{}, src.ouro("certified2.tsv, ouro.tsv")},
      D.Card{"15 of 16", "of ouro's test suites pass in one run; build-test passes alone", D.KTested{}, src.ouro("`cabal test`, test3.log")},
      D.Card{"31", "laws about the translations between newlang and telomare-laws, level by level up to adjunction, each proved in Bend", D.KProved{}, src.law("all 31")},
      D.Card{"2.7 to 4.4 ms", "a whole session in newlang's native x86-64 executables (`newlang compile`), start included, on all 17 sessions measured: the fastest of the seven runners on 15", D.KMeasured{}, src.run("speed.tsv, newlang_native_s")},
      D.Card{"40 of 40", "runs in which `nl`, our Bend port of newlang's core, still prints what newlang 6f9d830 prints, bounds and exact costs included", D.KTested{}, src.run("bend/test/parity.sh")}]},
    D.Note{"In one line: ouro certifies more, sooner, and looser than any newlang before it, is the first newlang with a proof about its compiler's real output, and runs exactly as fast as 6f9d830."}]}

# ouro beside every version before it
# -----------------------------------

def s.vs() -> D.Slide:
  D.Slide{"ouro, against what came before", "Five versions of a bounded language, and where ouro stands among them", [
    D.P{"In the order they were made: telomare-laws (a formula for every input), newlang e676e31 (a second program, the predictor, run on the input), newtel (built from its laws, a bound from shapes), newlang 6f9d830 (a certificate proved at start, for counter) and ouro (6f9d830 and one commit: certificates for gcd and sumlist, Bend proofs of the compiler's own output, and the list laws). The cells marked WORSE are where ouro is worse than a version before it; slide 4 has each of them, measured."},
    D.Tbl{["", "telomare-laws 76ecb5b", "newlang e676e31", "newtel e699ac5", "newlang 6f9d830", "ouro ebea286"], [
      ["a bound for all inputs at once", "yes, the three programs: T.time, T.space of the text and the input's size", "no: the predictor needs the input", "no: a bound per session, from the datum's shapes", "counter, reference model", "counter, both models: digits is new, time <= 30+13D+4L"],
      ["a bound known before the run, for one input", "yes: the formula", "predicted: a cost program run on the input", "yes, and proved to hold: the laws `time`, `space`, `ahead`", "certified for 1 program-and-model pair of 6 (counter, reference); predicted for the rest", "certified for 5 of 6 (all but gcd under reference), on records of up to 20 000 trips; predicted for the rest"],
      ["how far above the run", "about 6 000 to 3 million times: 2.7 to 4.2 hours promised for runs of 3 ms to 1.8 s", "1.02 to 1.25 times (the predictor)", "exact or within 6%; 35 to 558 418 times on gcd with a remainder loop", "1.14 to 1.55 times (certificate); 1.02 to 1.25 (predictor)", "1.14 times (counter, reference) to 2.7 billion (sumlist, digits). WORSE where it replaces the predictor's 1.02 to 1.25"],
      ["what it costs to know it", "4 ms to 0.47 s", "up to 37 s; none in 60 s on the largest inputs", "3 to 21 ms, the run included", "13 to 21 microseconds (certificate); 18 ms to 28 s (predictor)", "7 microseconds to 0.33 ms for the new certificates, and the predictor skipped"],
      ["a run: counter, add 10 000 000", "1.78 s", "not timed again (slide 13's correction)", "3.0 ms", "2.8 ms native, 0.98 s interpreted", "the same: ouro builds the same .core and .cost.core, byte for byte, for the three programs under both models"],
      ["proofs about the implementation", "not compared here", "proofs/bend: laws about Spec.bend, a model", "18 laws proved of impl/ itself", "17 laws about Spec.bend, tied to the Haskell by a finite test", "the same 17, and 5 laws of the program the compiler wrote for counter, 6 changes refused"],
      ["map length, sum of an append, append's associativity", "not tried", "not tried", "not tried", "provable with a cited lemma; no file did it (slide 17 said it could not)", "ListLaws.surface: all three, and nine tests (three accepted, six wrong ones refused)"],
      ["its own tests", "not run here", "not run here", "8 of 9 measured laws (M6 fails)", "not run here", "15 of 16 suites in one run; build-test passes only alone (WORSE, or the same: not run at 6f9d830)"]],
      src.vs("speed.tsv, bounds.tsv, ahead.tsv, certified.tsv, ouro.tsv and ouro-build.tsv (ouro.zsh); proofs/bend and its artifact/ at both commits; `cabal test` at ebea286")},
    D.Shares{k.loose(), [
      sh.loose("telomare-laws, gcd of (10946, 6765): 4.2 hours promised, 7.4 ms run, 2.0 million times", 63),
      sh.loose("newlang e676e31 and 6f9d830, the predictor, the same, reference: 1.15 times", 1),
      sh.loose("newtel, gcd at 25 (its judge): 1.04 times", 0),
      sh.loose("newtel, gcd with a remainder loop at 20 (its judge): 4 450 times", 36),
      sh.loose("ouro, a certificate, digits (6f9d830: none): 4 240 times", 36),
      sh.loose("telomare-laws, sumlist of ten 1000s: 2.7 hours promised, 4.8 ms run, 2.0 million times", 63),
      sh.loose("newlang e676e31 and 6f9d830, the predictor, the same, reference: 1.20 times", 1),
      sh.loose("newtel, sumlist of 1 000 (its judge): exact", 0),
      sh.loose("ouro, a certificate, reference (6f9d830: none): 66 million times", 78),
      sh.loose("ouro, a certificate, digits (6f9d830: none): 2.7 billion times", 94)],
      src.vs("bound over run, each in its own units: ahead.tsv and speed.tsv (telomare-laws' promised seconds against its run), bounds.tsv (the predictor), impl/MEASURED.md (newtel), certified2.tsv of ouro's test/certified.zsh; each bar is ten powers of ten, cut at log10 of the ratio, to a tenth")},
    D.Facts{[
      D.Fact{D.KMeasured{}, "Where ouro is ahead of the newlangs before it: a bound certified before the run, in microseconds, for gcd and sumlist (5 of 6 pairs, against 1), where e676e31 and 6f9d830 ran the predictor; and Bend proofs about the program its compiler wrote, where theirs are about a model. newtel had both in its own kind, and its bounds are tighter; ouro's are in newlang's cost model, for newlang's compiler.", src.vs("certified2.tsv; proofs/bend/artifact/ at ebea286")},
      D.Fact{D.KMeasured{}, "Where it is behind: its new bounds are far looser than newtel's on its own versions of the same programs (within 6%) and than newlang's own predictor (1.02 to 1.25); and where a certificate now fits the budget, a session reports it instead of the predictor's tighter number (slide 4).", src.vs("ouro.tsv, bounds.tsv, impl/MEASURED.md")},
      D.Fact{D.KOpen{}, "What no version has yet: a bound that is tight, cheap and for all inputs at once on gcd.", src.vs("the rows above")}]}]}

def s.oregress() -> D.Slide:
  D.Slide{"ouro, against what came before", "Where ouro is worse, measured", [
    D.P{"Each row below is a thing a version before ouro did better, or a thing ouro changed that a reader could take for progress and is not. The first is the one a user meets: given a `--max-time`, a session that finds a certificate under it skips the predictor. At 6f9d830 counter under the digits model had no certificate, so the predictor ran and reported a bound 1.02 to 1.10 times the run; ouro certifies it, and reports a bound 2.5 to 199 000 times the run instead. gcd under digits is the same story, 1.11 to 1.13 against 67 to 332 000; and with a budget of 10^17, sumlist is too, 1.18 to 1.21 against 26 million to 2.7 billion."},
    D.Anim{"budget", 4n, 2n,
      [D.Band{0n, 1n, "6f9d830 and ouro", D.ZDev{}}, D.Band{1n, 1n, "proof at start", D.ZStage{}}, D.Band{2n, 2n, "what runs", D.ZGate{}}],
      [D.Stop{0n, 0n, "--max-time B", "the session's budget", D.ZDev{}},
       D.Stop{1n, 0n, "certify", "a bound C, before the run", D.ZStage{}},
       D.Stop{2n, 0n, "C <= B", "the predictor is skipped", D.ZGate{}},
       D.Stop{3n, 0n, "report C", "ouro: 4 000 206", D.ZGate{}},
       D.Stop{1n, 1n, "no C, or C > B", "fall back", D.ZStage{}},
       D.Stop{2n, 1n, "the predictor", "a cost program, on the input", D.ZGate{}},
       D.Stop{3n, 1n, "report its bound", "6f9d830: 173", D.ZGate{}}],
      [D.Hop{0n, 1n, "certify", "Both versions first try to prove a time bound C for this record, before the run. Counter under digits, adding a million: 6f9d830 finds none; ouro finds C = 4 000 206 in about 20 microseconds.", D.Lands{}},
       D.Hop{1n, 2n, "fits", "ouro's C is under the budget, so it stands: the run is admitted with no second program.", D.Lands{}},
       D.Hop{2n, 3n, "looser", "The session reports C, 23 670 times the measured 169. The predictor would have said 173. The session takes 11 ms against 20, and the bound it gives is worse.", D.Refused{}},
       D.Hop{1n, 4n, "none", "6f9d830 has no C for this record, so it falls back.", D.Lands{}},
       D.Hop{4n, 5n, "predict", "The predictor, a cost program built with the step, runs on the record: 39 microseconds of selection here.", D.Lands{}},
       D.Hop{5n, 6n, "tight", "It reports 173 for a run of 169.", D.Lands{}}],
      src.vs("ouro.tsv: counter, digits, add 1 000 000, both budgets; this diagram is written by hand from it")},
    D.Shares{k.loose(), [
      sh.loose("add 10: 6f9d830, predicted 45, 1.10 times", 0),
      sh.loose("add 10: ouro, certified 102, 2.5 times", 4),
      sh.loose("add 1 000: 6f9d830, predicted 93, 1.04 times", 0),
      sh.loose("add 1 000: ouro, certified 4 116, 46 times", 17),
      sh.loose("add 100 000: 6f9d830, predicted 149, 1.03 times", 0),
      sh.loose("add 100 000: ouro, certified 400 179, 2 760 times", 34),
      sh.loose("add 1 000 000: 6f9d830, predicted 173, 1.02 times", 0),
      sh.loose("add 1 000 000: ouro, certified 4 000 206, 23 670 times", 44),
      sh.loose("add 10 000 000: 6f9d830, predicted 205, 1.02 times", 0),
      sh.loose("add 10 000 000: ouro, certified 40 000 233, 199 006 times", 53)],
      src.vs("ouro.tsv: counter, digits model, either budget; bound over measured; each bar is ten powers of ten, cut at log10 of the ratio, to a tenth")},
    D.Tbl{["what is worse", "before", "ouro", "why"], [
      ["the bound a session reports, where a certificate fits the budget", "6f9d830: the predictor's, 1.02 to 1.10 times the run (counter, digits), 1.11 to 1.13 (gcd, digits), 1.18 to 1.21 (sumlist, budget 10^17)", "2.5 to 199 006 times (counter); 67 to 332 000 (gcd); 26 million to 2.7 billion (sumlist)", "a certificate under the budget skips the predictor; ouro has more certificates, all loose"],
      ["choosing, where ouro tries a certificate and finds none", "6f9d830: gcd, reference, 7.9 ms at fib 10 to 7.2 s at 25; sumlist, digits, 26 to 64 ms", "gcd 88 ms to 7.5 s: 11 times slower at fib 10, 1.04 at 25 (the session 1.47 s against 1.30 at 20); sumlist 29 to 119 ms, up to 2.5 times", "ouro tries its new loop rules on the record first and, when they fail, runs the same predictor, to the same bound; where inside the attempt the time goes was not measured"],
      ["a test of the first row", "cli-test: Length.core with a budget, under reference, has no certificate and predicts `time 89, space 14`", "the test now expects `certified time <= 199, skipped prediction`", "the same cause: ouro certifies the record, and ebea286 changed the test's expectation to match (its comment says why)"],
      ["how tight the new bounds are", "newtel: within 6% on its versions of gcd and sumlist; the predictor: 1.02 to 1.25", "16 to 2.7 billion times for gcd and sumlist", "the rules see a numeral's height, not its value, and charge a sum at its largest on every trip"],
      ["the test suites in one run", "6f9d830: not run for this deck", "15 of 16; build-test fails, and passes alone (16 min)", "not known: out-of-memory kills were counted on the machine that hour, and none is tied to build-test"],
      ["what the bound rests on", "6f9d830: the symbolic loop rule, in Haskell", "and two more rules: 333 lines added to Recurrence.hs", "tested on 50 records, not proved; neither version's rules are proved"]],
      src.vs("ouro.tsv; test/cli/Main.hs at both commits; certified2.tsv; `cabal test` at ebea286; `git diff --stat 6f9d830 ebea286`")},
    D.Facts{[
      D.Fact{D.KMeasured{}, "Not worse: ouro builds the same .core and .cost.core as 6f9d830, and `newlang compile` the same native executable, byte for byte, for the three programs under both models, so every run and every prediction is the same; a build takes the same 0.22 to 0.27 s.", src.vs("ouro-build.tsv")},
      D.Fact{D.KMeasured{}, "Not worse: where both certify (counter, reference), the bound is the same number and selection takes the same 12 to 30 microseconds.", src.vs("ouro.tsv")},
      D.Fact{D.KMeasured{}, "Better, and paid for above: where ouro's certificate replaces the predictor (counter, gcd under digits), choosing takes 6 to 25 microseconds against 0.04 to 1.2 ms, and the session 0.011 to 0.021 s against 0.019 to 0.049 s.", src.vs("ouro.tsv")},
      D.Fact{D.KOpen{}, "A way to have both: run the predictor when it is cheap and report the lesser bound, or report both. Not tried.", src.vs("the rows above")}]}]}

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


def s.upstream() -> D.Slide:
  D.Slide{"newlang, five days on", "What newlang changed, e676e31 to 6f9d830", [
    D.P{"91 commits from 2026-12-16 to 12-21, all by Sam Griffin: 919 files, 74,037 lines added and 36,212 removed. The core's seven forms and newlang's Bend model of them (proofs/bend/Spec.bend) did not change, so the comparison of the cores on slides 9 to 11 stands."},
    D.Tbl{["what", "new at 6f9d830"], [
      ["the compiler", "also written in newlang itself (`self-host/`): it rebuilds its own step and cost program and matches the Haskell compiler on the test files. The Haskell one stays the default; `--compiler` picks the other"],
      ["native code", "the self-hosted compiler emits x86-64 too (`compile --compiler`), and repeated loop bodies become shared functions"],
      ["running", "`newlang run` is for interactive terminal programs (a tic-tac-toe); raw values in and out are `newlang stream`; `Raw` became `Fix List`"],
      ["a bound from sizes alone", "`build --proof-opt --all-inputs` proves a formula in the boundary's size L and its digit count D, where it can (spec 14.7 had only reserved it)"],
      ["a bound proved at start", "`stream` with `--max-time` or `--budget` proves a time bound before the run and skips the predictor where it can (ec3c718): counter's, in microseconds"],
      ["termination", "proved through folds, callbacks and nested loops"],
      ["the prelude", "ordered maps, sets, queues, arrays, bytes and dependency graphs"]],
      src.up("README.md, docs/, the log e676e31..6f9d830")},
    D.Claim{D.KMeasured{}, "`--all-inputs` on the three programs: counter gets time <= 57 + 17D + 30L + 6LD and space <= H0 + 51 + 17D + 22L + 6LD, with L = 2(|state| + |input|) + 3; gcd and sumlist get none (`unbounded loop in cost program, loop body may grow magnitude multiplicatively`).", src.up("`newlang build examples/P.surface --all-inputs`")},
    D.Claim{D.KTested{}, "Our two ports still agree with it. `nl` prints what newlang 6f9d830 prints in 40 of 40 runs, bounds and exact costs included, and `tel-parity` finds 39 of 39 answers the same in telomare-laws, newlang and `nl`. In the two scripts only `run` became `stream`.", src.run("bend/test/parity.sh and parity.sh")},
    D.Claim{D.KMeasured{}, "The native executables hold 581, 1,736 and 2,700 bytes of machine code for counter, gcd and sumlist, every local in a register, in files of 56 KB.", src.up("`newlang compile examples/P.surface`")}]}

# The five, run
# -------------

def k.seven() -> List<&2, D.Mark>:
  [D.Mark{D.HOther{}, "telomare-laws (Bend, one core)"}, D.Mark{D.HThird{}, "newlang, interpreter"}, D.Mark{D.HEven{}, "newlang, arena (C runtime)"}, D.Mark{D.HWin{}, "newlang, native x86-64"}, D.Mark{D.HMine{}, "newtel (Bend)"}, D.Mark{D.HOpen{}, "nl (Bend)"}]

def r.seven(+task: String, +tel: U32, +int: U32, +arena: U32, +nat: U32, +nt: U32, +nl: U32) -> D.Race:
  D.Race{task, [D.Run{D.HOther{}, "telomare-laws", tel}, D.Run{D.HThird{}, "newlang, interpreter", int}, D.Run{D.HEven{}, "newlang, arena", arena}, D.Run{D.HWin{}, "newlang, native", nat}, D.Run{D.HMine{}, "newtel", nt}, D.Run{D.HOpen{}, "nl", nl}]}

def s.run() -> D.Slide:
  D.Slide{"the five, run", "Speed: the same three programs, five implementations", [
    D.P{"Three of newlang's example programs (counter, gcd, sumlist), the same programs written again in telomare-laws' language and in newtel's, and the same inputs, growing. One session of one input, the whole process with its start: wall seconds, the best of three. Shorter is faster."},
    D.Runs{k.seven(), [
      r.seven("counter: add 10 000 000", 1777200, 983700, 7400, 2800, 3000, 3600),
      r.seven("gcd of 1 346 269 and 832 040", 525300, 429600, 8300, 2800, 3100, 5000),
      r.seven("sumlist: 10 000 numbers of 1 000 (newlang's interpreter: none in 60 s)", 1765600, 0, 17800, 4400, 20200, 1209300)],
      src.run("bench.zsh, speed.tsv; `nl` with the library native (the digits model's step)")},
    D.Tbl{["session", "telomare-laws", "newlang, interpreter", "newlang, arena", "newlang, native", "newtel", "`nl`", "`nl`, nothing native"], [
      ["counter: add 10", "0.0040", "0.0058", "0.0079", "0.0034", "0.0039", "0.0046", "0.0037"],
      ["counter: add 10 000", "0.0048", "0.0078", "0.0075", "0.0028", "0.0030", "0.0036", "0.0063"],
      ["counter: add 1 000 000", "0.1905", "0.1085", "0.0076", "0.0030", "0.0029", "0.0035", "0.2973"],
      ["counter: add 10 000 000", "1.7772", "0.9837", "0.0074", "0.0028", "0.0030", "0.0036", "2.9160"],
      ["gcd of (89, 55)", "0.0032", "0.0055", "0.0083", "0.0028", "0.0038", "0.0051", "0.0056"],
      ["gcd of (10946, 6765)", "0.0074", "0.0126", "0.0094", "0.0034", "0.0039", "0.0054", "0.0143"],
      ["gcd of (1346269, 832040)", "0.5253", "0.4296", "0.0083", "0.0028", "0.0031", "0.0050", "1.0502"],
      ["sumlist: 10 numbers of 1000", "0.0048", "0.0101", "0.0082", "0.0036", "0.0035", "0.0038", "0.0102"],
      ["sumlist: 1 000 numbers", "0.1834", "24.7540", "0.0093", "0.0029", "0.0048", "0.0180", "none in 60 s"],
      ["sumlist: 10 000 numbers", "1.7656", "none in 60 s", "0.0178", "0.0044", "0.0202", "1.2093", "not tried"]],
      src.run("speed.tsv, 10 of its 17 rows; seconds. Every row's answers are the same in every runner that answered in time")},
    D.Claim{D.KMeasured{}, "newlang's native executables take 2.7 to 4.4 ms on all 17 sessions, their start included, and are the fastest on 15; newtel is on the other two, by 0.1 ms. newtel itself takes 2.9 to 4.8 ms, and 20 ms to read and sum 10 000 numbers.", src.run("speed.tsv")},
    D.Claim{D.KMeasured{}, "newlang's interpreter grows with its input: 0.98 s to add ten million, 25 s to sum 1 000 numbers, and over 60 s for 10 000. Its arena stays at 7 to 18 ms. telomare-laws grows with the numbers themselves, about 0.18 microseconds a unit: 1.78 s to add ten million.", src.run("speed.tsv")},
    D.Claim{D.KMeasured{}, "`nl` stays at 3.5 to 5.4 ms with the library native, except on long lists (18 ms for 1 000 numbers, 1.21 s for 10 000). With nothing native it is slower than telomare-laws: 2.9 s to add ten million.", src.run("speed.tsv: nl_s and nl_reference_s")},
    D.Claim{D.KDecided{}, "A correction. The tables of 2026-12-17 gave newlang's interpreter and arena an empty input in two of their three runs, so the best of three was their start: 4.6 ms to add ten million, where a run takes 1.0 s. What was said from those numbers (newlang's interpreter flat, telomare-laws crossing it between 10 000 and 100 000, an unexplained sumlist) is withdrawn. The bench now redirects each run's input itself.", src.run("bench.zsh, `best`: the old harness redirected the whole call; checked by timing both ways on 2026-12-22, 1.003 s for the first run, then 6.5 ms and 4.8 ms on an empty input")},
    D.Claim{D.KMeasured{}, "ouro is not a column of its own: it builds the same .core and .cost.core as 6f9d830, and the same native executable, byte for byte, for the three programs under both models, so its interpreter's and arena's runs are 6f9d830's. Its sessions with a budget differ only before the run (slide 4).", src.vs("ouro-build.tsv")},
    D.Note{"Measured with three other one-thread jobs running on the machine (load average 2 to 5 on 16 threads); nothing here ran beside itself. Each program is one loop, so nothing here can use more than one core."}]}

def k.know() -> List<&2, D.Mark>:
  [D.Mark{D.HOther{}, "telomare-laws: its formula (`tlb ahead`)"}, D.Mark{D.HEven{}, "newlang: its predictor, digits model"}, D.Mark{D.HMine{}, "newtel: the whole session with `--bound`"}]

def r.know(+task: String, +tel: U32, +hdig: U32, +nt: U32) -> D.Race:
  D.Race{task, [D.Run{D.HOther{}, "telomare-laws", tel}, D.Run{D.HEven{}, "newlang, digits", hdig}, D.Run{D.HMine{}, "newtel", nt}]}

def s.bound() -> D.Slide:
  D.Slide{"the five, run", "The bound: a formula, a second program, or a run on shapes", [
    D.P{"All of them know a step's cost before it runs, and mean different things by it. telomare-laws: `T.time` and `T.space`, formulas of the program's text and the input's size, with stated constants (100 ns a step, 32 bytes a cell). newlang: a second program, the predictor, run on the input itself in a cost model's units, and now, for some programs, a formula of the boundary's size L (`--all-inputs`). newtel: the step run on its datum's shapes, with no loop left in the result. The units differ, so the bounds are compared to their own runs, not to one another."},
    D.P{"What it costs to know the bound of one step: a whole process, seconds. newtel's includes the run itself."},
    D.Runs{k.know(), [
      r.know("counter: add 10 000 000", 474400, 18700, 3000),
      r.know("gcd of 1 346 269 and 832 040", 97900, 38800, 3600),
      r.know("sumlist: 10 000 numbers of 1 000", 425300, 496100, 20800)],
      src.run("ahead.tsv (`tlb ahead`), bounds.tsv (`newlang eval` of the built cost file on the step's boundary; `newtel FILE --bound` on the session)")},
    D.Tbl{["step", "telomare-laws: promised", "newlang, reference: bound / measured", "to know it, s", "newlang, digits: bound / measured", "to know it, s", "newtel: bound (steps, cells)"], [
      ["counter: add 10 000", "2.9 hours", "687 337 / 634 649", "0.30", "125 / 121", "0.018", "11, 8"],
      ["counter: add 10 000 000", "2.9 hours", "none in 60 s / 1 032 891 441", "none", "205 / 201", "0.019", "11, 8"],
      ["gcd of (10946, 6765)", "4.2 hours", "2 382 105 / 2 070 112", "0.89", "2 655 / 2 356", "0.040", "481, 39"],
      ["gcd of (1346269, 832040)", "4.2 hours", "none in 60 s / 372 954 937", "none", "6 886 / 6 226", "0.039", "677, 39"],
      ["sumlist: 10 numbers", "2.7 hours", "1 665 628 / 1 388 855", "0.65", "898 / 744", "0.037", "153, 55"],
      ["sumlist: 1 000 numbers", "2.7 hours", "none in 60 s", "none", "100 028 / 80 008", "0.082", "14 013, 4 015"]],
      src.run("bounds.tsv and ahead.tsv, 6 of 17 steps; measured is `nl measure` under the same model; promised is T.time * 100 ns + 5 ms")},
    D.Claim{D.KMeasured{}, "newlang's predictor is close: the measured time is 80% to 98% of its bound in all 28 rows where both were had. Under the digits model it takes 18 to 82 ms to compute, and 0.50 s for 10 000 numbers. Under the reference model, on the rows that took over a second at e676e31, it is now 3.4 to 4.1 times faster (counter at 10 000: 0.30 s, against 1.03; gcd of 121393 and 75025: 9.0 s, against 37; counter at a million answers in 28 s, where it gave none in 60), and still past 60 s on the largest inputs.", src.run("bounds.tsv; e676e31's from that file at 6760aef, whose bound times were measured correctly (the bound reads its boundary from its arguments)")},
    D.Claim{D.KMeasured{}, "newlang's new certificate gives a bound where its predictor gives none: given a `--max-time`, `stream` proves counter's time before the run, in 13 to 21 microseconds, and skips the predictor. It is 1 180 000 348 at ten million, 1.14 times the measured 1 032 891 441, and 780 218 at ten thousand, 1.23 times; 1.14 to 1.55 times on all seven. gcd and sumlist get none and fall back to the predictor.", src.run("certified.tsv (`certified.zsh`: `newlang stream --max-time 4000000000 --measure`, its `certified time` and `selection` lines)")},
    D.Claim{D.KDecided{}, "A correction. This slide said the `--all-inputs` formula, time <= 57 + 17D + 30L + 6LD, is 3.5 times the run at ten million. That put L = 2n + 3 into it by hand; L counts the boundary's logical nodes, not n. The numbers above are newlang's own certificate.", src.up("docs/optimization.md, Certifying all inputs and Skipping prediction with a time bound")},
    D.Claim{D.KMeasured{}, "telomare-laws' bound is cheap and loose: 4 ms to 0.47 s to know, the time to read the input, and 2.7 to 4.2 hours promised for runs of 3 ms to 1.8 s, since the loops are written `^ 32` and the bound counts every turn the text allows. Written `^ 13`, the counter's counted run goes through 33% to 73% of the bounded steps.", src.run("ahead.tsv, bounds.tsv, counted.tsv")},
    D.Claim{D.KMeasured{}, "newtel's bound comes with the session in 3 to 21 ms. Against the counted run (its judge, on its own versions of the programs) it is exact or within 6% in steps on counter, gcd and sumlist, and far only where a loop's turns come from what an inner loop computes: 35 to 558 418 times on gcd with a remainder loop.", src.meta("impl/MEASURED.md, M3; the bounds here are `impl/bin/newtel impl/examples/P.nt --bound`, run on 2026-12-22")},
    D.Note{"`nl` computes the same bounds as newlang in every row where both answered, and more slowly: 1.7 times at the smallest inputs, hundreds of times at the largest (gcd of 1346269 and 832040 under digits: 20 s against 0.039). It does not have the predictor's two native shortcuts."}]}

# The bound, iteration by iteration
# ----------------------------------

def k.used() -> List<&2, D.Mark>:
  [D.Mark{D.HWin{}, "what the run used"}, D.Mark{D.HOpen{}, "bounded, and not used"}]

def sh.used(+what: String, +used: U32, +bound: U32) -> D.Share:
  D.Share{what, [D.Part{D.HWin{}, used}, D.Part{D.HOpen{}, U32.sub(bound, used)}]}

def s.iter() -> D.Slide:
  D.Slide{"ouro, against what came before", "Five iterations of a bound: where each is stronger, where it lacks", [
    D.P{"In the order they were made: telomare-laws' formula (`T.time`, `T.space`); newlang's predictor at e676e31, a second program run on the input; newtel's bound on shapes, built from laws on 2026-12-18; newlang at 6f9d830 (2026-12-21), which kept the predictor and added a certificate proved at start; and ouro (2026-12-22), which certifies gcd and sumlist too. Each fixed something the one before lacked, and each still lacks something: ouro's lack is that its new certificates are loose."},
    D.Anim{"bounds", 5n, 2n,
      [D.Band{0n, 1n, "telomare-laws", D.ZDev{}}, D.Band{1n, 1n, "newlang e676e31", D.ZStage{}}, D.Band{2n, 1n, "newtel", D.ZProd{}}, D.Band{3n, 1n, "newlang 6f9d830", D.ZStage{}}, D.Band{4n, 1n, "ouro", D.ZProd{}}],
      [D.Stop{0n, 0n, "T.time, T.space", "the text and the input's size", D.ZDev{}},
       D.Stop{0n, 1n, "hours promised", "for runs of 3 ms to 1.8 s", D.ZGate{}},
       D.Stop{1n, 0n, "the predictor", "a cost program, run on the input", D.ZStage{}},
       D.Stop{1n, 1n, "1 to 37 s to know", "none in 60 s on the largest", D.ZGate{}},
       D.Stop{2n, 0n, "--bound", "the step run on shapes", D.ZProd{}},
       D.Stop{2n, 1n, "gcd-mod", "35 to 558 418 times", D.ZGate{}},
       D.Stop{3n, 0n, "the certificate", "proved at start, microseconds", D.ZStage{}},
       D.Stop{3n, 1n, "gcd, sumlist", "no certificate, no formula", D.ZGate{}},
       D.Stop{4n, 0n, "5 of 6 certified", "7 us to 0.33 ms", D.ZProd{}},
       D.Stop{4n, 1n, "loose", "16 to 2.7e9 times", D.ZGate{}}],
      [D.Hop{0n, 1n, "^ 32", "telomare-laws: the bound is a formula of the program's text and the input's size, with physical constants (100 ns a step, 32 bytes a cell). It holds for every input of a size and costs only reading the input, but it counts every turn the text allows: 2.7 to 4.2 hours promised for runs of 3 ms to 1.8 s.", D.Refused{}},
       D.Hop{0n, 2n, "tighter", "newlang e676e31 counts the turns the input asks for, not the ones the text allows: the predictor, a cost program, runs on the input itself, and the run uses 80% to 98% of its bound.", D.Lands{}},
       D.Hop{2n, 3n, "slow", "But under the reference model the predictor costs about what the run costs: 1.0 s to bound adding ten thousand, 37 s for gcd at 25, and none in 60 s for adding a million, gcd at 30, or lists of 100. Its units are a model's, with no constants stated.", D.Refused{}},
       D.Hop{2n, 4n, "shapes", "newtel runs the step on its datum's shapes, so no loop is left: the bound comes with the session in 3 to 21 ms, exact or within 6% of the counted run on counter, gcd and sumlist, and it is proved to hold (`time`, `space`) and to be ahead of the run (`ahead`).", D.Lands{}},
       D.Hop{4n, 5n, "nested", "Where a loop's turns come from what an inner loop computes, the shapes do not know them: gcd with a remainder loop is bounded 35 to 558 418 times too high. And 16 threads against one fall short of 8 times (M6).", D.Refused{}},
       D.Hop{4n, 6n, "certified", "Three days after newtel, newlang 6f9d830 keeps the predictor, 3.4 to 4.1 times faster on its slow rows, and adds a certificate: given a `--max-time`, it proves counter's bound before the run in 13 to 21 microseconds, 1.14 to 1.55 times the run, at every size up to ten million.", D.Lands{}},
       D.Hop{6n, 7n, "inconclusive", "For gcd and sumlist neither the certificate nor `--all-inputs` finds a bound (`unbounded loop in cost program`), so they fall back to the predictor, still past 60 s on the largest inputs. These are the two newtel bounds within 6%.", D.Refused{}},
       D.Hop{7n, 8n, "loop rules", "ouro counts a loop trip by trip when one record's numbers are known, and gives digit arithmetic rules of its own: gcd under digits and sumlist under both models get a certificate before the run, in 7 microseconds to 0.33 ms, sound on all 50 records tried; counter gets a formula under digits too.", D.Lands{}},
       D.Hop{8n, 9n, "loose", "The rules see a numeral's height, not its value, and charge a sum at its largest on every trip: 16 to 2.7 billion times the run, where newtel is within 6% and the predictor within 25%. gcd under reference still has none. And a certificate under the budget now stands in for the predictor's tighter number (slide 4).", D.Refused{}}],
      src.run("bounds.tsv, ahead.tsv, counted.tsv, certified.tsv, ouro.tsv; newtel's impl/MEASURED.md (M3, M6) at e699ac5; ouro's test/certified.zsh (certified2.tsv)")},
    D.Shares{k.used(), [
      sh.used("telomare-laws, counter `^ 32`, add 10 000: ms run against ms promised", 5, 10307930),
      sh.used("telomare-laws, counter `^ 13`, add 8 000: steps counted against bounded", 161555, 220712),
      sh.used("newlang e676e31 and 6f9d830, the predictor, add 10 000", 634649, 687337),
      sh.used("newlang 6f9d830, the certificate, add 10 000", 634649, 780218),
      sh.used("newlang 6f9d830, the certificate, add 10 000 000 (the predictor: none in 60 s)", 1032891441, 1180000348),
      sh.used("newtel, add 10 000 (its judge)", 5, 5),
      sh.used("newlang, the predictor, gcd of 10946 and 6765", 2070112, 2382105),
      sh.used("newtel, gcd at 25 (its judge)", 321, 333),
      sh.used("newlang, the predictor, sumlist of 10", 1388855, 1665628),
      sh.used("newtel, sumlist of 1 000 (its judge)", 14013, 14013),
      sh.used("newtel, gcd with a remainder loop at 20 (its judge)", 605, 2692561),
      sh.used("newlang 6f9d830, the predictor, digits, add 1 000 000", 169, 173),
      sh.used("ouro, the certificate, digits, add 1 000 000 (it stands in for the 173 above)", 169, 4000206),
      sh.used("ouro, the certificate, digits, gcd of 10946 and 6765 (6f9d830: none)", 2356, 9990498),
      sh.used("ouro, the certificate, digits, sumlist [1, 2, 3] (6f9d830: none)", 181, 2988)],
      src.run("how much of each bound a run used, in that bound's own units (ms, steps, model time): bounds.tsv, counted.tsv, certified.tsv, and newtel's impl/MEASURED.md, the rows table")},
    D.Ratios{"6f9d830 faster", "6f9d830 slower", [
      D.Ratio{"counter, add 1 000, reference", 231},
      D.Ratio{"counter, add 10 000, reference", 342},
      D.Ratio{"counter, add 100 000, reference", 366},
      D.Ratio{"gcd at 20, reference", 387},
      D.Ratio{"gcd at 25, reference", 412},
      D.Ratio{"sumlist of 10, reference", 349},
      D.Ratio{"sumlist of 1 000, digits", 312},
      D.Ratio{"sumlist of 10 000, digits", 460},
      D.Ratio{"gcd at 30, digits", 109},
      D.Ratio{"gcd at 10, digits", 93},
      D.Ratio{"counter, add 10, digits", 77},
      D.Ratio{"counter, add 10 000 000, digits", 74},
      D.Ratio{"counter, add 10 000: e676e31's predictor (1.03 s) against 6f9d830's whole session with its certificate (0.017 s)", 6076}],
      src.run("the time to know the bound, e676e31 over 6f9d830, from bounds.tsv at 6760aef and now (the same bounds, digit for digit); the last row against certified.zsh's session, timed three times")},
    D.Facts{[
      D.Fact{D.KMeasured{}, "Stronger at 6f9d830: counter's bound is proved before the run, at every size, in microseconds, and is 1.14 to 1.55 times the run; at e676e31 it took a second run of up to 10 s, and none came within 60 s past 100 000.", src.run("certified.tsv, bounds.tsv")},
      D.Fact{D.KMeasured{}, "Stronger at 6f9d830: the predictor's slow rows are 2.3 to 4.6 times faster, and adding a million now answers (28 s).", src.run("bounds.tsv, both iterations")},
      D.Fact{D.KMeasured{}, "Lacking at 6f9d830: the predictor's bounds are the same numbers as at e676e31, none tighter; its cheap rows (digits model, small inputs) are 1.07 to 1.35 times slower (counter's 14 ms became 18 ms); and gcd and sumlist have no certificate or formula, so for them nothing is known without a second run.", src.run("bounds.tsv, certified.tsv")},
      D.Fact{D.KMeasured{}, "Where newtel is still ahead: gcd and sumlist bounded within 6% in 3 to 21 ms, physical constants stated and held (M7). Where it lacks: nested loops (gcd-mod), and its bound counts steps of its own core, not newlang's model.", src.meta("impl/MEASURED.md, M3, M4, M7")},
      D.Fact{D.KMeasured{}, "Stronger at ouro: 5 of the 6 program-and-model pairs certified before the run, against 1, in 7 microseconds to 0.33 ms, and counter's formula for all inputs under digits as well (time <= 30+13D+4L). Sound on all 50 records tried.", src.ouro("certified2.tsv, ouro.tsv")},
      D.Fact{D.KMeasured{}, "Lacking at ouro: the new certificates are loose, and where one fits the budget it replaces the predictor's tighter number (counter under digits at a million: 4 000 206 where 6f9d830 said 173); gcd under reference has none; and its rules are tested, not proved.", src.ouro("ouro.tsv; slide 4")},
      D.Fact{D.KOpen{}, "What none has: a bound that is tight, cheap and for all inputs at once on gcd. telomare-laws' is for all inputs and loose; newlang's predictor is tight and needs the input; newtel's is tight on shapes and loose on nested loops; ouro's certificate is cheap and loose, and for one record.", src.run("the rows above")}]}]}

def s.meta() -> D.Slide:
  D.Slide{"from its laws", "A fourth: newtel, built from its laws alone", [
    D.P{"A fourth language was made from what comparing the three showed: newtel. First its laws were written, in Bend: its core and what a run costs (`Spec.bend`), eighteen laws to prove (`LAWS.bend`), and nine to measure (M1 to M9 in its README), with the numbers of telomare-laws, newlang and `nl` as the ones to beat. Then an implementer was given those seven files and Bend's own guide, and nothing else, and built the language: a core, its bounds, a surface language and a command."},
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
      D.Hop{4n, 6n, "M6", "Sixteen threads against one must be 8 times faster on the two programs that split; they are 6.05 and 6.13. Turned back, recorded, and not weakened: 8 cores with two threads each top out at 7.2 times on these loops.", D.Refused{}},
      D.Hop{5n, 7n, "push", "With the proofs checked and the seven files' hashes unchanged, the work was committed and pushed as the branch newtel-laws.", D.Lands{}}],
      src.meta("README.md, impl/MEASURED.md, the log of the branch (9489519, e699ac5)")},
    D.Claim{D.KProved{}, "All eighteen laws are proved of the implementation that was built: `bend PROOF.bend --verdict` prints ALL PROOFS CHECK, with no `@unsafe` in PROOF.bend or impl/.", src.meta("PROOF.bend (9843 lines) and LAWS.bend; Bend 2.0.39, as its flake.nix pins it")},
    D.Claim{D.KMeasured{}, "Eight of the nine measured laws pass. M6, sixteen threads against one, fails: 6.05 and 6.13 times, against 8.", src.meta("impl/MEASURED.md")},
    D.Claim{D.KTested{}, "The seven files of laws are as they were written: their sha256 sums were checked before each of the two commits.", src.meta("sha256sum -c of Spec.bend, LAWS.bend, Bench.bend, Judge.bend, README.md, flake.nix, flake.lock")},
    D.Note{"Its judge measured newtel on 2026-12-18; slides 13 and 14 run its own command again beside the others, on 2026-12-22. This diagram is written by hand from the branch's files; its stops and hops are not computed."}]}

def src.ast(+what: String) -> String:
  "newtel-laws/Spec.bend at e699ac5 (type T, type Op, mean.go, time.go); newlang's src/Core/Term.hs, Library.hs (Code, compile) and Eval.hs (runRepeat) at e676e31; `nl`'s bend/Core.bend and telomare-laws' Spec.bend at 76ecb5b: " ++ what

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


def src.three(+what: String) -> String:
  "dependent/ on this branch: probe/*.surface (`newlang check`, newlang 6f9d830), bend/ and bend/probe/ (Bend 2.0.39; the check `dependent-proofs`), agda/ and agda/probe/ (Agda 2.8.0.2; the check `dependent-agda`): " ++ what ++ "; olimpo, 2026-12-22"

def k.has() -> List<&2, D.Mark>:
  [D.Mark{D.HWin{}, "has it"}, D.Mark{D.HEven{}, "in part"}, D.Mark{D.HLose{}, "lacks it"}]

def sh.has(+who: String, +yes: U32, +part: U32, +no: U32) -> D.Share:
  D.Share{who, [D.Part{D.HWin{}, yes}, D.Part{D.HEven{}, part}, D.Part{D.HLose{}, no}]}

def s.dep() -> D.Slide:
  D.Slide{"dependent types", "Dependent types: newlang, Bend and Agda", [
    D.P{"The same things asked of all three: length-indexed lists (`probe/Vec.surface`, again in Bend and in Agda), the three laws of newlang's prelude its prover gives up on, and small probes of what each checker refuses. Every yes and no below that a file can show is a file, run by a check of the root flake; the rest is from each one's documentation."},
    D.Tbl{["", "newlang 6f9d830", "Bend 2.0.39", "Agda 2.8.0.2"], [
      ["a result that depends on an argument's value", "in part: in a contract, `rep n x ensures \\r -> length r == n`; the type says `Nat -> a -> List a`", "yes: `@x:A -> B`, and a type is a term", "yes: `(x : A) -> B x`"],
      ["the length in the type, `Vec n a`", "no: the length lives beside the type", "yes: `Vec(A, n)`, a type computed from n (its guide shows no inductive families)", "yes: an inductive family, `Vec A n`"],
      ["a wrong length refused before the run (`vhead (rep n x)`, unequal zips)", "yes: cannot prove the precondition", "yes: Sigma expected, Vec observed", "yes: `n != suc n`"],
      ["a law about any type: `append` is associative", "no: `===` needs one abstract interface parameter", "yes: `{a == b : T}`", "yes: an equality type (written in the file, 3 lines)"],
      ["a proof finished by hand, by induction", "yes: a lemma, a total function with an `ensures` contract, cited by the law (this slide said no until 2026-12-22: slide 7)", "yes: a def of the law's name; the recursive call is the hypothesis", "yes: the same, `cong suc (map-length f xs)`"],
      ["proving with no help", "yes: `Vec.surface`, `length (reverse xs)` and `length (take n xs)` need no proof", "in part: only what computes (`{==}`)", "in part: only what computes (`refl`)"],
      ["every function ends", "yes: a loop that never shrinks is refused (spec 11.2)", "yes: one decreasing self-call; mutual recursion refused; `@unsafe` opts out", "yes: mutual recursion accepted; `--safe` allows no way out"],
      ["a consistent theory of types", "no types as terms, so none needed", "in part: `Type : Type` and a non-positive type are accepted; sound by a wall between live and dead code, proved in Lean", "yes: `Set : Set` and a non-positive type are refused"],
      ["arguments erased before the run", "yes: every type and contract, before Core", "yes: `-x`, and using one at run time is refused", "yes: `@0` with `--erasure`, the same"],
      ["values used at most once", "no", "yes: the default; `(x, x)` of a plain x is refused, `+x` asks for copies", "no: `@1` is an unknown attribute, ignored"],
      ["a small kernel to trust", "no: the prover in the compiler", "yes: `--verdict` checks again with BendTT, whose kernel has a proof in Lean", "no: the whole checker"],
      ["a bound on cost before the run", "yes: every step predicted; counter's certified", "no", "no"]],
      src.three("probe/Loop, Twice; bend/Vec.bend and Bad, Bad2; bend/probe/TypeInType, Positivity, Affine, Erased, Mutual, NonTerm; agda/Laws.agda and bad, bad2, sumw; agda/probe/Linear, Mutual, TypeInType, Positivity, Erased, NonTerm. Bend's kernel: its guide; Agda's checker: its documentation")},
    D.Shares{k.has(), [
      sh.has("newlang 6f9d830", 6, 1, 5),
      sh.has("Bend 2.0.39", 9, 2, 1),
      sh.has("Agda 2.8.0.2", 8, 1, 3)],
      src.three("the twelve rows of the table above, counted; newlang's 'no types as terms' counted as lacking")},
    D.Pre{"-- newlang (probe/L_mapLen.surface): the law alone is refused (with a lemma cited it is proved: slide 7)\nlaw mapLen f xs = length (map f xs) == length xs\n--   cannot prove: the postcondition of @L_mapLen.@law.mapLen must hold\n\n# Bend (bend/LAWS.bend, PROOF.bend): the law is a type, the proof a def of it\nlaw map_length:\n  for ~f: Nat -> Nat\n  for xs: List<Nat>\n  {P.len(~Nat, P.map(~Nat, ~Nat, ~f, xs)) == P.len(~Nat, xs) : Nat}\n\ndef Laws.map_length(f, xs):\n  match xs:\n    case Nil{}:\n      {==}\n    case h <> t:\n      ih = Laws.map_length(~f, t)\n      Equal.cong(Nat, Nat, n => 1n+n, P.len(~Nat, P.map(~Nat, ~Nat, ~f, t)), P.len(~Nat, t), ih)\n\n-- Agda (agda/Laws.agda)\nmap-length : {A B : Set} (f : A -> B) (xs : List A) -> length (map f xs) == length xs\nmap-length f []        = refl\nmap-length f (x :: xs) = cong suc (map-length f xs)"},
    D.Morph{"proof", M.m.proof(), src.dep("bend/PROOF.bend, Laws.map_length; each goal as `bend --check-only` prints it with `?name` in that line's place")},
    D.Tbl{["law (true)", "newlang 6f9d830", "Bend 2.0.39", "Agda 2.8.0.2"], [
      ["`length (map f xs) == length xs`", "refused alone; proved citing a lemma (slide 7)", "`map_length`: 7 lines", "`map-length`: 3 lines"],
      ["`sum (append xs ys) == sum xs + sum ys`", "refused alone; proved citing two lemmas (slide 7)", "`sum_append`, with 4 lemmas", "`sum-append`, with 4 lemmas"],
      ["`append (append xs ys) zs === append xs (append ys zs)`", "cannot state for any type; for lists of numerals, proved citing a lemma (slide 7)", "`append_assoc`: 7 lines", "`append-assoc`: 4 lines"],
      ["a wrong version of each (`sum xs + sum xs`, and so on)", "", "refused, all three", "refused (`sum xs + sum xs`)"]],
      src.three("probe/L_mapLen, L_sumApp, L_appAssoc.surface; bend/PROOF.bend `--verdict`: ALL PROOFS CHECK; agda/Laws.agda: checked; Agda's wrong version in its check, Bend's three run by hand (dependent/README.md)")},
    D.Facts{[
      D.Fact{D.KTested{}, "Bend and Agda prove all three laws, about the same definitions (sum a left fold from 0, as newlang's prelude has it), and refuse the same wrong uses of `Vec` that newlang refuses. Agda's proofs are shorter: it infers the two sides of an equation that Bend's `Equal.cong` and `Equal.trans` take as arguments.", src.three("the checks `dependent-proofs` and `dependent-agda`")},
      D.Fact{D.KTested{}, "Where Bend is ahead of Agda: values are used at most once unless marked, and a second kernel, with a proof in Lean, checks every proof again. Where Agda is ahead: inductive families (Bend's guide shows none), a hierarchy of universes and a positivity check, and mutual recursion.", src.three("bend/probe and agda/probe")},
      D.Fact{D.KMeasured{}, "Where newlang is ahead of both: it proves the easy laws by itself, with no proof written, and it bounds every step's cost before the run, which neither Bend nor Agda states at all.", src.three("probe/Vec, L_revLen, L_takeLen.surface")}]},
    D.Ul{[
      "What newlang could take, smallest first (dependent/README.md): (A) proofs as total functions in the surface language, as Bend's are. newlang turned out to have this already: a lemma with a contract, cited by the law, is an induction its checker proves (slide 7). What is left of (A) is finding the induction for a bare law.",
      "(B) indices in signatures as sugar over contracts: `type Vec n a = { xs : List a | length xs == n }`, elaborated to the `ensures` newlang already proves. (C) full dependent types as Agda has them: types as terms, an equality type, universes, bidirectional checking in both of its compilers; not recommended now.",
      "Where it would pay most is cost: a bound in a function's type (`time <= 5 * length xs + 3`), checked by the certifier newlang already has, with a hand proof where it is inconclusive. Neither Bend nor Agda has that to copy. Not tried."]}]}

# ouro: what changed after slide 17
# ---------------------------------

def k.cert() -> List<&2, D.Mark>:
  [D.Mark{D.HWin{}, "certified for all inputs, and per record"}, D.Mark{D.HEven{}, "certified per record only"}, D.Mark{D.HLose{}, "no certificate: the predictor runs"}]

def s.ouro() -> D.Slide:
  D.Slide{"ouro: what changed", "Three changes to newlang 6f9d830, on the branch ouro", [
    D.P{"Slides 3, 14 and 17 left three things open in newlang 6f9d830: gcd and sumlist had no certified bound, newlang's own Bend proofs are about a model of Core rather than about what its compiler writes, and three true laws about lists were refused. The branch ouro (named for the self-hosted compiler) is 6f9d830 and one commit that takes on all three. Each of the next three slides shows one: what was there before, what is there now, and what is still open."},
    D.Anim{"ouro", 3n, 2n,
      [D.Band{0n, 1n, "6f9d830", D.ZDev{}}, D.Band{1n, 1n, "the change", D.ZStage{}}, D.Band{2n, 1n, "ouro", D.ZProd{}}],
      [D.Stop{0n, 0n, "bounds", "counter only", D.ZGate{}},
       D.Stop{1n, 0n, "Bounds 1", "loop rules, arithmetic", D.ZStage{}},
       D.Stop{2n, 0n, "5 of 6 certified", "gcd, reference: none", D.ZProd{}},
       D.Stop{0n, 1n, "proofs", "about a model", D.ZGate{}},
       D.Stop{1n, 1n, "Proofs 1 and 2", "--emit bend; lemmas", D.ZStage{}},
       D.Stop{2n, 1n, "proved", "counter; 3 list laws", D.ZProd{}}],
      [D.Hop{0n, 1n, "Bounds 1", "The certificate's loop rule needs a magnitude that grows at most one per trip. A sum grows by a field each trip, so gcd and sumlist were refused, under both models; and under digits even counter had no all-inputs formula, since digit addition had no rule.", D.Lands{}},
       D.Hop{1n, 2n, "certified", "ouro adds two numeric loop rules for one record, rules for addition, subtraction, comparison and division on two numerals under digits, and a kind for a pair of numerals. Five of the six program-and-model pairs now have a certificate before the run, sound on all 50 records tried, and loose.", D.Lands{}},
       D.Hop{3n, 4n, "Proofs 1, 2", "Proofs 1: `newlang compile --emit bend` writes the step a program compiles to as Bend over Spec.bend. Proofs 2: lemmas as total functions with contracts, cited by the laws.", D.Lands{}},
       D.Hop{4n, 5n, "proved", "Bend proves what the compiled counter computes, for all inputs, about the compiler's own output; and newlang's own checker proves map_length, sum_append and append_assoc, which slide 17 said it could not.", D.Lands{}}],
      src.ouro("src/Core/Recurrence.hs, app/Main.hs, src/Core/Text.hs, examples/surface/ListLaws.surface, proofs/bend/artifact/; this diagram is written by hand from them")},
    D.Tiles{k.cert(), [
      D.Tile{D.HWin{}, "6f9d830: counter, reference"}, D.Tile{D.HLose{}, "6f9d830: counter, digits"},
      D.Tile{D.HLose{}, "6f9d830: gcd, reference"}, D.Tile{D.HLose{}, "6f9d830: gcd, digits"},
      D.Tile{D.HLose{}, "6f9d830: sumlist, reference"}, D.Tile{D.HLose{}, "6f9d830: sumlist, digits"}],
      src.ouro("`newlang build P.surface --all-inputs` and `newlang stream --max-time` on examples/counter, gcd and sumlist, with 6f9d830's compiler")},
    D.Tiles{k.cert(), [
      D.Tile{D.HWin{}, "ouro: counter, reference"}, D.Tile{D.HWin{}, "ouro: counter, digits"},
      D.Tile{D.HLose{}, "ouro: gcd, reference"}, D.Tile{D.HEven{}, "ouro: gcd, digits"},
      D.Tile{D.HEven{}, "ouro: sumlist, reference"}, D.Tile{D.HEven{}, "ouro: sumlist, digits"}],
      src.ouro("`newlang build P.surface --all-inputs` and `newlang stream --max-time` on examples/counter, gcd and sumlist, with ouro's compiler")},
    D.Tbl{["", "6f9d830", "ouro"], [
      ["certified bounds (Bounds 1)", "counter, reference model: all inputs and per record. Nothing else.", "also counter, digits (all inputs: time <= 30+13D+4L), and per record gcd under digits and sumlist under both"],
      ["proofs about the compiler's output (Proofs 1)", "none: proofs/bend is about Spec.bend, a model, tied to the Haskell code by a finite test", "`--emit bend`; five laws proved of the compiled counter; a test fails if the compiler's output stops matching the proved file"],
      ["map_length, sum_append, append_assoc (Proofs 2)", "already provable with a cited lemma, though no file did it and slide 17 said it could not", "examples/surface/ListLaws.surface and nine tests: three accepted, six wrong variants refused"],
      ["tests", "", "15 of 16 suites pass in one run, among them newlang-test and cli-test with the changed and added cases, and report-test and coregen-test (over 50 min each); build-test failed when all 16 ran at once, why is not known, and passes alone (16 min)"]],
      src.ouro("`git diff 6f9d830` and `cabal test`")}]}

def s.obound() -> D.Slide:
  D.Slide{"ouro: what changed", "Bounds 1: certificates for gcd and sumlist, sound and loose", [
    D.P{"Given `--max-time`, `newlang stream` tries to prove a record's time before the run and skips the predictor if it can. At 6f9d830 its loop rule gave every leaf of the loop state one variable v and refused a body taking v to 2v, which is any sum into an accumulator. For one record the trip count and the seed's heights are numbers, so ouro iterates instead of solving the recurrence."},
    D.Anim{"numeric", 4n, 2n,
      [D.Band{0n, 1n, "the loop", D.ZDev{}}, D.Band{1n, 1n, "6f9d830's rule", D.ZStage{}}, D.Band{2n, 1n, "ouro's rules", D.ZStage{}}, D.Band{3n, 1n, "the record", D.ZProd{}}],
      [D.Stop{0n, 0n, "a loop", "sum, divmod, add", D.ZDev{}},
       D.Stop{1n, 0n, "symbolic", "one variable, slope <= 1", D.ZStage{}},
       D.Stop{1n, 1n, "v -> 2v", "refused", D.ZGate{}},
       D.Stop{2n, 0n, "grouped", "two heights, one magnitude", D.ZStage{}},
       D.Stop{2n, 1n, "invariant", "constant heights, widened", D.ZStage{}},
       D.Stop{3n, 0n, "certified", "time <= X, before the run", D.ZProd{}},
       D.Stop{3n, 1n, "the predictor", "past 20 000 trips", D.ZGate{}}],
      [D.Hop{0n, 1n, "all inputs", "First the symbolic rule, as at 6f9d830. counter passes it under both models now: under digits, digit addition on two numerals has a rule at ouro, and it gives time <= 30+13D+4L for all inputs.", D.Lands{}},
       D.Hop{1n, 2n, "v -> 2v", "sumlist adds each element into its accumulator: v -> 2v, `loop body may grow magnitude multiplicatively`. 6f9d830 stopped here for sumlist, and for gcd, whose remainder is a loop inside the loop.", D.Refused{}},
       D.Hop{2n, 3n, "numbers", "For one record the trips and the seed are numbers. The grouped rule gives the leaves two variables (all together, or one apart) and the magnitude a third, analyses the body once, and iterates the heights trip by trip, summing each trip's charges.", D.Lands{}},
       D.Hop{2n, 4n, "nested", "If the body cannot be analysed with symbolic heights, the invariant rule looks for constant heights that one body step keeps, widening them at most four times, and charges every trip at them.", D.Lands{}},
       D.Hop{3n, 5n, "certified", "sumlist of [1, 2, 3] under digits: certified <= 2 988 in 0.31 ms, measured 181. gcd under digits is certified by the symbolic rule, once a pair of two numerals is a kind of its own: <= 658 824 for (1071, 462) in 7 microseconds, measured 497.", D.Lands{}},
       D.Hop{3n, 6n, "too long", "Past 20 000 trips the rules give up. [100000, 100000, 100000] falls back to the predictor in 0.09 s. A first version allowed ten million trips and ran out of memory on that record; certified.zsh now fails on a run that dies.", D.Refused{}}],
      src.ouro("src/Core/Recurrence.hs: traversal, numericTraversal, upperUsageAt; proofs/symbolic-bounds.md, Loops with growing magnitudes. Written by hand from them")},
    D.Tbl{["program, model, record", "6f9d830", "ouro: certified", "measured", "to certify"], [
      ["counter, reference, add 10 000 000", "1 180 000 348", "1 180 000 348", "1 032 891 441", "48 us"],
      ["counter, digits, add 1 000", "none", "4 116", "89", "15 us"],
      ["counter, digits, add 10 000 000", "none", "40 000 233", "201", "16 us"],
      ["gcd, digits, (1071, 462)", "none", "658 824", "497", "7 us"],
      ["gcd, digits, (10946, 6765)", "none", "9 990 498", "2 356", "7 us"],
      ["gcd, reference, any", "none", "none", "132 051 at (1071, 462)", ""],
      ["sumlist, digits, [1, 2, 3]", "none", "2 988", "181", "0.31 ms"],
      ["sumlist, digits, ten of 1000", "none", "2 005 911 307 991", "744", ""],
      ["sumlist, reference, [1, 2, 3]", "none", "23 311", "283", "0.33 ms"],
      ["sumlist, reference, a hundred 7s", "none", "35 306 290 465", "793 346", ""],
      ["sumlist, both, [100000, 100000, 100000]", "none", "none: past 20 000 trips", "321 (digits)", ""]],
      src.ouro("test/certified.zsh: `newlang stream --max-time --measure` on 25 records a model, 50 in all, its rows certified2.tsv; 6f9d830's from its own compiler on the same records; to certify is the `selection` line")},
    D.Shares{k.loose(), [
      sh.loose("counter, reference, add 10 000 000: 1.14 times the run", 1),
      sh.loose("counter, reference, add 1 000: 1.32 times", 1),
      sh.loose("sumlist, digits, [1, 2, 3]: 16.5 times", 12),
      sh.loose("sumlist, digits, ten 1s: 38 times", 16),
      sh.loose("counter, digits, add 1 000: 46 times", 17),
      sh.loose("sumlist, reference, [1, 2, 3]: 82 times", 19),
      sh.loose("sumlist, reference, ten 1s: 273 times", 24),
      sh.loose("gcd, digits, (1071, 462): 1 326 times", 31),
      sh.loose("gcd, digits, (10946, 6765): 4 240 times", 36),
      sh.loose("sumlist, reference, a hundred 7s: 44 503 times", 46),
      sh.loose("counter, digits, add 10 000 000: 199 006 times", 53),
      sh.loose("sumlist, reference, ten 1000s: 66 million times", 78),
      sh.loose("sumlist, digits, ten 1000s: 2.7 billion times", 94)],
      src.ouro("certified over measured, from certified2.tsv; each bar is ten powers of ten, cut at log10 of the ratio, to a tenth")},
    D.Facts{[
      D.Fact{D.KTested{}, "Sound where tried: on all 50 records the certified time is at least the measured one, and every run finishes.", src.ouro("test/certified.zsh, exit 0")},
      D.Fact{D.KMeasured{}, "Loose: 1.1 to 1.3 times the run for counter under reference (unchanged), 16 to 199 000 times for the new ones, and 66 million (reference) to 2.7 billion (digits) times for ten 1000s. The rules see node counts, not values: a numeral of value v counts as v nodes high, and a sum's accumulator is charged at its largest height on every trip.", src.ouro("certified2.tsv")},
      D.Fact{D.KOpen{}, "gcd under reference: its loop state joins a stopped answer with a running pair, and neither rule keeps the two apart. That needs shapes with alternatives.", src.ouro("`newlang stream --max-time` on gcd, reference: no certificate")},
      D.Fact{D.KOpen{}, "gcd for all inputs under digits: its division is charged in B squared, which the a+bD+cL+dLD formula cannot hold (`a charge in the square of the digits has no a+bD+cL+dLD form`).", src.ouro("`newlang build examples/gcd.surface --model digits --all-inputs`")},
      D.Fact{D.KOpen{}, "Tighter bounds for sumlist need a potential that relates the sum's value to the list's, not a height per field.", src.ouro("proofs/symbolic-bounds.md")}]}]}

def s.olemma() -> D.Slide:
  D.Slide{"ouro: what changed", "Proofs 2: the three list laws, proved by newlang itself", [
    D.P{"Slide 17 said newlang 6f9d830 cannot prove `length (map f xs) == length xs`, the sum of an append, or append's associativity, and has no way past its prover. That was wrong. A law as written is refused, but a lemma written as a total function with a contract, and cited by the law, is proved by the checker newlang already has: its recursion is the induction. This is Bend's way, and newlang had it."},
    D.Morph{"lemma", M.m.lemma(), src.ouro("examples/surface/ListLaws.surface, mapLength, and test/cli/Typed.hs, CitedMapLength; what each step says is written by hand from newlang's spec, 12.2")},
    D.Pre{"-- examples/surface/ListLaws.surface (ouro)\nsumShift a xs ensures \\_ -> foldl (+) a xs == a + foldl (+) 0 xs\nsumShift _ [] = True\nsumShift a (x:xs) = let p = sumShift (a + x) xs in let q = sumShift (0 + x) xs in p && q\n\nsumAppend a xs ys ensures \\_ -> foldl (+) a (append xs ys) == foldl (+) (foldl (+) a xs) ys\nsumAppend _ [] _ = True\nsumAppend a (x:xs) ys = sumAppend (a + x) xs ys\n\nappendAssoc xs ys zs ensures \\_ -> sameNats (append (append xs ys) zs) (append xs (append ys zs))\nappendAssoc [] ys zs = sameRefl (append ys zs)\nappendAssoc (_:xs) ys zs = appendAssoc xs ys zs\n\n-- the laws, citing them (test/cli/Typed.hs)\nlaw sumApp xs ys = let p = sumAppend 0 xs ys in let q = sumShift (sum xs) ys in sum (append xs ys) == sum xs + sum ys\nlaw appAssoc xs ys zs = let _ = appendAssoc xs ys zs in sameNats (append (append xs ys) zs) (append xs (append ys zs))"},
    D.Tbl{["test (test/cli/Typed.hs)", "what it is", "6f9d830", "ouro"], [
      ["BareMapLength", "the law alone, no lemma", "refused", "refused"],
      ["CitedMapLength", "the law, citing mapLength", "ok", "ok"],
      ["CitedSumAppend", "sum (append xs ys) == sum xs + sum ys, citing sumAppend and sumShift", "ok", "ok"],
      ["CitedAppendAssoc", "associativity for lists of numerals, citing appendAssoc", "ok", "ok"],
      ["HalfSumAppend", "citing sumAppend but not sumShift", "", "refused"],
      ["WrongCitedLaw", "a lemma cited for a false law (+ 1)", "refused", "refused"],
      ["WrongLemma", "a false lemma (+ 1)", "", "refused"],
      ["NoInduction", "a lemma that does not recurse", "", "refused"],
      ["OneShift", "sumShift with one recursive call, not two", "", "refused"]],
      src.ouro("`newlang check` on each case, with both commits' compilers; 6f9d830 was run on the first four and the false law; the tests are in Typed.hs at ouro")},
    D.Claim{D.KDecided{}, "A correction to slide 17: newlang 6f9d830 can prove all three laws, with a lemma cited, and its rows \"cannot prove\" and \"no way past it\" are withdrawn; slide 17 now says so. Two limits stand: the checker does not find an induction for a bare law, and `===` compares only through an interface, so associativity is stated for lists of numerals, with sameNats, not for any type.", src.ouro("the table above")},
    D.Note{"sumShift makes two recursive calls because unfolding a sum from 0 gives 0 + x, which is x only when x is a numeral, and the elements of a list need not be. With one call (OneShift) it is refused."}]}

def s.oartifact() -> D.Slide:
  D.Slide{"ouro: what changed", "Proofs 1: Bend proves the program the compiler wrote", [
    D.P{"newlang's proofs/bend proves 17 laws about Spec.bend, a model of Core; that the compiler agrees with it is a finite test. ouro adds `newlang compile FILE --emit bend`, which writes the step a program compiles to as a Bend module over Spec.bend, term for term as `--emit core` prints it. Laws about that module are about the compiler's own output."},
    D.Anim{"artifact", 4n, 2n,
      [D.Band{0n, 1n, "the program", D.ZDev{}}, D.Band{1n, 1n, "the compiler", D.ZStage{}}, D.Band{2n, 1n, "Bend", D.ZGate{}}, D.Band{3n, 1n, "kept honest", D.ZProd{}}],
      [D.Stop{0n, 0n, "counter.surface", "step (_, (s, i)) = (s+i, s+i)", D.ZDev{}},
       D.Stop{1n, 0n, "--emit bend", "Counter.bend, 15 defs", D.ZStage{}},
       D.Stop{2n, 0n, "LAWS.bend", "5 laws about those terms", D.ZGate{}},
       D.Stop{2n, 1n, "--verdict", "ALL PROOFS CHECK", D.ZGate{}},
       D.Stop{3n, 0n, "cli-test", "the output still matches", D.ZProd{}},
       D.Stop{3n, 1n, "6 changes", "all refused", D.ZProd{}}],
      [D.Hop{0n, 1n, "compile", "`newlang compile examples/counter.surface --emit bend` writes add, its loop body t20 and the step, with Spec.bend's Id, Drop, Fst, Snd, Both, Then and Iter.", D.Lands{}},
       D.Hop{1n, 2n, "laws", "add_trip, add_loop, add_trees, add_numerals, counter_step: what add does on any trees, that it adds on numerals, and that the step maps (u, (s, i)) to (s+i, s+i).", D.Lands{}},
       D.Hop{2n, 3n, "proofs", "PROOF.bend proves them by induction on the fuel and on the numbers; Bend's checker runs the compiled terms itself.", D.Lands{}},
       D.Hop{1n, 4n, "drift", "The cli test compiles counter again and fails if the output differs from the proved Counter.bend.", D.Lands{}},
       D.Hop{3n, 5n, "mutants", "artifact/check.sh changes the compiled program four ways, a law once and a proof once, all at once: each is refused.", D.Lands{}}],
      src.ouro("proofs/bend/artifact/README.md and check.sh; this diagram is written by hand from them")},
    D.Pre{"# proofs/bend/artifact/Counter.bend: written by the compiler\ndef add() -> S.Term:\n  S.Then{S.Both{S.Snd{}, S.Fst{}}, t23()}\n\ndef t112() -> S.Term:\n  S.Then{t111(), add()}\n\ndef step() -> S.Term:\n  S.Both{t112(), t112()}\n\n# LAWS.bend\nlaw add_trees:\n  for +a: S.Tree\n  for +b: S.Tree\n  {S.eval(C.add(), S.Pair{a, b}) == N.shift(b, a) : S.Tree}\n\nlaw counter_step:\n  for +u: S.Tree\n  for +s: N.Nat\n  for +i: N.Nat\n  {S.eval(C.step(), S.Pair{u, S.Pair{N.nat(s), N.nat(i)}})\n    == S.Pair{N.nat(N.plus(s, i)), N.nat(N.plus(s, i))} : S.Tree}"},
    D.Morph{"addloop", M.m.artifact(), src.ouro("proofs/bend/artifact/PROOF.bend, L.add_loop; each goal as `bend --check-only` prints it with `?name` in that line's place")},
    D.Tbl{["change (artifact/check.sh)", "what", "refused at"], [
      ["swapped", "add takes its arguments the other way round", "L.add_trees"],
      ["payload", "the loop body drops its state", "L.add_trip"],
      ["flag", "the loop's flag starts at zero, not one", "L.add_loop"],
      ["output", "the step outputs (s, i), not s+i", "L.counter_step"],
      ["law", "add_trees states shift(a, b)", "L.add_trees"],
      ["induction", "add_loop recurses on the wrong state", "L.add_loop"]],
      src.ouro("`bash proofs/bend/artifact/check.sh`, the six run at once, 0.5 s; proofs/bend/check.sh runs it after newlang's own ten")},
    D.Facts{[
      D.Fact{D.KProved{}, "For all trees a and b, the compiled add puts one zero on a for each node of b's spine; on numerals it is addition; the compiled step maps (u, (s, i)) to (s+i, s+i). About the terms the compiler wrote, under Spec.bend's semantics.", src.ouro("proofs/bend/artifact/PROOF.bend `--verdict`: ALL PROOFS CHECK, Bend 2.0.39 with BendTT")},
      D.Fact{D.KTested{}, "Swapping add's arguments is refused though addition commutes: add_trees is stated on all trees, where the two orders differ.", src.ouro("artifact/check.sh, the change swapped")},
      D.Fact{D.KOpen{}, "This is one program, and the proofs are written by hand. The compiler is not proved correct for other programs, the native code is not covered, and no bound is proved of the artifact.", src.ouro("proofs/bend/artifact/README.md, Scope")}]}]}

def s.take() -> D.Slide:
  D.Slide{"what follows", "What newlang could take from this work", [
    D.Ul{[
      "Bounds from shapes, where its certificate and `--all-inputs` give up: newtel bounds a step without running it, by running it on its datum's shapes. That is proved to hold (`time`, `space`), to cost no more steps than the bound's text is long (`ahead`), and to be exact on terms with no loop. On gcd and sumlist its bound is the counted run to within 6% in steps (its judge, 2026-12-18); newlang 6f9d830 finds no size formula for either.",
      "A second implementation, checked against the first: `nl`, newlang's core and cost machine in Bend, still agrees with 6f9d830 on all 40 runs, and 18 laws about it are proved. newlang's own Bend proofs are about a model, and its README says the link to the Haskell code is a finite test; `nl` is executable Bend that could be proved equal to that model.",
      "Physical constants: telomare-laws states them (100 ns a step, 32 bytes a cell), and newtel's judge held every run to them (M7). newlang's spec asks a backend that claims physical conformance to publish such constants (15.1); its notes say none does yet.",
      "The translations: in bend-squares, a newlang program with its fuel stated and telomare-laws' floor are an adjoint equivalence, proved (31 laws). That is a ready theorem for newlang's proofs/bend, which already uses telomare-laws' names `Drop`, `Both` and `Then` and its pinned Bend 2.0.39.",
      "Proofs by hand when its prover gives up: Bend's way, a law proved by a total function, is newlang's way too (slide 7). Bend proofs about what its compiler writes, as slide 8 does for counter, for more programs.",
      "A bench lesson: give each timed run its own input. Ours did not, and two of its columns were wrong for five days (slide 13)."]},
    D.Facts{[
      D.Fact{D.KProved{}, "The floor embeds in newlang exactly, and is newlang with its fuel said: an adjoint equivalence. newlang itself has no translation back that is G's adjoint on either side.", src.law("sq.G, adj.FG.l, adj.FG.r, adj.GF.l, adj.GF.r, unit.inv, counit.inv, no.unit, no.counit")},
      D.Fact{D.KOpen{}, "All of that is about meaning. Neither side's cost laws are in it: nothing proved says what G or F(w) do to a program's bound.", "bend-functor examples/newtel/LAWS.bend at 269e6b5 states no cost law"}]},
    D.Links{[
      D.Link{"newlang", "https://github.com/sfultong/newlang"},
      D.Link{"this branch: deck/, bend/ (nl), compare/, dependent/", "https://github.com/hhefesto/newlang/tree/telomare-laws-deck"},
      D.Link{"ouro: newlang 6f9d830 and one commit (slides 2 to 8)", "https://github.com/hhefesto/newlang/tree/ouro"},
      D.Link{"newtel, from its laws (the branch newtel-laws)", "https://github.com/hhefesto/newlang/tree/newtel-laws/newtel-laws"},
      D.Link{"bend-squares, with examples/newtel", "https://github.com/hhefesto/bend-squares"},
      D.Link{"Telomare from its laws", "https://telomare-laws.hhefesto.dev"},
      D.Link{"bend-deck", "https://github.com/hhefesto/bend-deck"}]}]}

def deck() -> List<&2, D.Slide>:
  [s.title(), s.vs(), s.iter(), s.oregress(), s.ouro(), s.obound(), s.olemma(), s.oartifact(), s.cores(), s.turns(), s.ladder(), s.upstream(), s.run(), s.bound(), s.meta(), s.mast(), s.dep(), s.take()]
