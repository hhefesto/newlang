# newlang and telomare-laws, compared: the slides. What a slide says is
# this value; how it looks is bend-deck's view of it. Every animation's
# frames come from Moves.bend, which runs the translations and the
# meanings themselves. The short deck (10 slides, 2026-12-22): the
# 32-slide one of 2026-12-16 to 18 is this file at 19265c6.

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

# The slides
# ----------

def s.title() -> D.Slide:
  D.Slide{"compare and contrast", "newlang and telomare-laws: two total languages over the same trees", [
    D.P{"Both are point-free languages over binary trees with one leaf, made so that a program's time and space are bounded before it runs. Their cores share six forms and differ in two things: how a program branches, and how it repeats."},
    D.P{"This is the short deck: ten slides. The cores and the one real difference between them, with the two translations that carry programs across (G and F(w)), then what newlang changed in five days (it is at 6f9d830 now), the same three programs run in all five implementations, their bounds, newtel (a language built from laws alone), and what follows. The long deck of 2026-12-16 to 18 is `deck/` at 19265c6."},
    D.Cards{[
      D.Card{"6", "forms the two cores share: identity, the leaf, pairing, two projections, composition", D.KMeasured{}, src.both()},
      D.Card{"31", "laws about the two translations, level by level up to adjunction, each proved in Bend", D.KProved{}, src.law("all 31")},
      D.Card{"2.7 to 4.4 ms", "a whole session in newlang's native x86-64 executables (`newlang compile`), start included, on all 17 sessions measured: the fastest of the seven runners on 15", D.KMeasured{}, src.run("speed.tsv, newlang_native_s")},
      D.Card{"40 of 40", "runs in which `nl`, our Bend port of newlang's core, still prints what newlang 6f9d830 prints, bounds and exact costs included", D.KTested{}, src.run("bend/test/parity.sh")}]},
    D.Note{"In one line: the floor fits inside newlang exactly, the floor is newlang with its fuel said, and newlang itself says more than any floor program can."}]}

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
    D.P{"91 commits from 2026-12-16 to 12-21, all by Sam Griffin: 919 files, 74,037 lines added and 36,212 removed. The core's seven forms and newlang's Bend model of them (proofs/bend/Spec.bend) did not change, so the comparison of the cores on slides 2 to 4 stands."},
    D.Tbl{["what", "new at 6f9d830"], [
      ["the compiler", "also written in newlang itself (`self-host/`): it rebuilds its own step and cost program and matches the Haskell compiler on the test files. The Haskell one stays the default; `--compiler` picks the other"],
      ["native code", "the self-hosted compiler emits x86-64 too (`compile --compiler`), and repeated loop bodies become shared functions"],
      ["running", "`newlang run` is for interactive terminal programs (a tic-tac-toe); raw values in and out are `newlang stream`; `Raw` became `Fix List`"],
      ["a bound from sizes alone", "`build --proof-opt --all-inputs` proves a formula in the boundary's size L and its digit count D, where it can (spec 14.7 had only reserved it)"],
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
    D.Claim{D.KMeasured{}, "newlang's new size formula gives a bound where its predictor gives none: counter's time <= 57 + 17D + 30L + 6LD is 3 600 001 022 at ten million (L = 20 000 003, D = 25), 3.5 times the measured 1 032 891 441, and 2 400 672 at ten thousand, 3.8 times. It costs nothing to evaluate. gcd and sumlist get no formula.", src.up("`newlang build --proof-opt --all-inputs`, the formula as printed; its values worked out by hand from L = 2(|state| + |input|) + 3 and D its binary digits")},
    D.Claim{D.KMeasured{}, "telomare-laws' bound is cheap and loose: 4 ms to 0.47 s to know, the time to read the input, and 2.7 to 4.2 hours promised for runs of 3 ms to 1.8 s, since the loops are written `^ 32` and the bound counts every turn the text allows. Written `^ 13`, the counter's counted run goes through 33% to 73% of the bounded steps.", src.run("ahead.tsv, bounds.tsv, counted.tsv")},
    D.Claim{D.KMeasured{}, "newtel's bound comes with the session in 3 to 21 ms. Against the counted run (its judge, on its own versions of the programs) it is exact or within 6% in steps on counter, gcd and sumlist, and far only where a loop's turns come from what an inner loop computes: 35 to 558 418 times on gcd with a remainder loop.", src.meta("impl/MEASURED.md, M3; the bounds here are `impl/bin/newtel impl/examples/P.nt --bound`, run on 2026-12-22")},
    D.Note{"`nl` computes the same bounds as newlang in every row where both answered, and more slowly: 1.7 times at the smallest inputs, hundreds of times at the largest (gcd of 1346269 and 832040 under digits: 20 s against 0.039). It does not have the predictor's two native shortcuts."}]}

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
    D.Note{"Its judge measured newtel on 2026-12-18; slides 6 and 7 run its own command again beside the others, on 2026-12-22. This diagram is written by hand from the branch's files; its stops and hops are not computed."}]}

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


def s.take() -> D.Slide:
  D.Slide{"what follows", "What newlang could take from this work, and dependent types", [
    D.Ul{[
      "Bounds from shapes, where `--all-inputs` gives up: newtel bounds a step without running it, by running it on its datum's shapes. That is proved to hold (`time`, `space`), to cost no more steps than the bound's text is long (`ahead`), and to be exact on terms with no loop. On gcd and sumlist its bound is the counted run to within 6% in steps (its judge, 2026-12-18); newlang 6f9d830 finds no size formula for either.",
      "A second implementation, checked against the first: `nl`, newlang's core and cost machine in Bend, still agrees with 6f9d830 on all 40 runs, and 18 laws about it are proved. newlang's own Bend proofs are about a model, and its README says the link to the Haskell code is a finite test; `nl` is executable Bend that could be proved equal to that model.",
      "Physical constants: telomare-laws states them (100 ns a step, 32 bytes a cell), and newtel's judge held every run to them (M7). newlang's spec asks a backend that claims physical conformance to publish such constants (15.1); its notes say none does yet.",
      "The translations: in bend-squares, a newlang program with its fuel stated and telomare-laws' floor are an adjoint equivalence, proved (31 laws). That is a ready theorem for newlang's proofs/bend, which already uses telomare-laws' names `Drop`, `Both` and `Then` and its pinned Bend 2.0.39.",
      "A bench lesson: give each timed run its own input. Ours did not, and two of its columns were wrong for five days (slide 6)."]},
    D.P{"Dependent types. newlang already has the refinement half: `requires` and `ensures` carry a value index from call to call, so length-indexed lists work today with the index in contracts (`dependent/probe/Vec.surface` is accepted, and both wrong uses are refused). What it lacks is a way to finish a proof by hand when its bounded prover stops. Three true laws of its own prelude show where that happens; they are proved by induction in Bend:"},
    D.Tbl{["law (true)", "newlang 6f9d830", "proved by hand in Bend"], [
      ["`length (map f xs) == length xs`", "cannot prove", "`map_length`: 6 lines"],
      ["`sum (append xs ys) == sum xs + sum ys`", "cannot prove", "`sum_append`, with 4 lemmas"],
      ["`append (append xs ys) zs === append xs (append ys zs)`", "cannot state: `===` needs an interface parameter", "`append_assoc`: 7 lines"]],
      src.dep("probe/L_mapLen, L_sumApp, L_appAssoc.surface (`newlang check`); bend/PROOF.bend, `--verdict`: ALL PROOFS CHECK, and SOME PROOFS FAIL on each of three wrong laws; the check `dependent-proofs` of the root flake")},
    D.Facts{[
      D.Fact{D.KDecided{}, "Recommended first: proofs as total functions in the surface language (refinement reflection). A law gets a recursive body whose recursion the termination checker already validates as an induction, and whose cases the existing prover checks. Proofs are erased before Core, so no cost program changes.", src.dep("Four ways to go further, A")},
      D.Fact{D.KDecided{}, "Then indices in signatures as sugar over contracts: `type Vec n a = { xs : List a | length xs == n }` and `rep :: (n : Nat) -> a -> Vec n a`, elaborated to the `ensures` that newlang already proves. Full dependent types (types as terms, Π and Σ, an equality type) would replace its inferred types with bidirectional checking, in the Haskell compiler and the self-hosted one; not recommended now.", src.dep("B and C")},
      D.Fact{D.KOpen{}, "Where it would pay most is cost: a bound in a function's type (`time <= 5 * length xs + 3`), checked by the certifier `--all-inputs` already has, with a hand proof where it is inconclusive. Not tried.", src.dep("Where cost comes in")},
      D.Fact{D.KProved{}, "The floor embeds in newlang exactly, and is newlang with its fuel said: an adjoint equivalence. newlang itself has no translation back that is G's adjoint on either side.", src.law("sq.G, adj.FG.l, adj.FG.r, adj.GF.l, adj.GF.r, unit.inv, counit.inv, no.unit, no.counit")},
      D.Fact{D.KOpen{}, "All of that is about meaning. Neither side's cost laws are in it: nothing proved says what G or F(w) do to a program's bound.", "bend-functor examples/newtel/LAWS.bend at 269e6b5 states no cost law"}]},
    D.Links{[
      D.Link{"newlang", "https://github.com/sfultong/newlang"},
      D.Link{"this branch: deck/, bend/ (nl), compare/, dependent/", "https://github.com/hhefesto/newlang/tree/telomare-laws-deck"},
      D.Link{"newtel, from its laws (the branch newtel-laws)", "https://github.com/hhefesto/newlang/tree/newtel-laws/newtel-laws"},
      D.Link{"bend-squares, with examples/newtel", "https://github.com/hhefesto/bend-squares"},
      D.Link{"Telomare from its laws", "https://telomare-laws.hhefesto.dev"},
      D.Link{"bend-deck", "https://github.com/hhefesto/bend-deck"}]}]}

def deck() -> List<&2, D.Slide>:
  [s.title(), s.cores(), s.turns(), s.ladder(), s.upstream(), s.run(), s.bound(), s.meta(), s.mast(), s.take()]
