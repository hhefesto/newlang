# newtel, from its laws

newtel is a language whose every program ends, within a time and a space
known before it runs, and answers the same on one core and on many. This
directory holds the laws that say so, in Bend 2. An implementation is
built from them and from nothing else.

- `Spec.bend`: the words. Data (one atom, one pair; a number is a spine
  of atoms). The core: ten forms, of which `Iter` is the only repetition
  and takes its turns from its fuel. What a term answers (`mean`), what a
  run of it costs (`time` in steps, `space` in cells), and a session.
- `LAWS.bend`: the laws, over the names the implementation gives.
- `Bench.bend`: the benchmark programs, as terms of the core, and their
  inputs. `Judge.bend`: the command a judge runs them with.
- `flake.nix`, `flake.lock`: the Bend the laws are checked with
  (2.0.39), and the C compiler its `-o` needs.

These files and this README are the human's. Nothing else may change
them.

## The laws

Proved in Bend. `bend PROOF.bend --verdict` is the gate; a check without
`--verdict` is not a proof.

| Law | What it says |
|---|---|
| `whole` | Every datum can be kept as the implementation keeps data, and nothing is lost. |
| `number` | The number made at once is the number. |
| `pair` | The pair of two values is the pair of their data. |
| `length` | A value read as a number is its datum's right spine, counted. |
| `total` | Every term answers every datum. |
| `one` | On one core a term answers what it means. |
| `many` | On every core the same. |
| `steps` | The steps the implementation counts are the run's steps: none added, none left out. |
| `cells` | Nor cells. |
| `closed` | A bound is a term with no loop: it is computed without running the program, or anything that repeats. |
| `ahead` | Computing a bound takes no more steps than the bound's text is long, whatever the datum: its cost does not grow with the run it bounds. |
| `time` | No run takes more steps than its bound says. |
| `space` | Nor holds more cells. |
| `flat` | A term with no loop always has a bound. |
| `exact_time` | And that bound is exact: it says the very steps the run takes. |
| `exact_space` | And the very cells. |
| `lawful` | A law stated in an accepted text of the surface language is true of every datum. |
| `bounded` | The step of an accepted text has a bound. |

A term with loops may have no bound (`I.bound` answers `None{}`): it is
then refused, and is not a program. Not every term can have one: a bound
has no loop, and some terms' costs grow faster than any term without a
loop can count. The measured laws say which programs must have one.

A flat term's exact bound exists: its steps and cells depend on the datum
only through the tests of its `If`s, and through `Cells` of the datum.

## What Bend cannot state: the measured laws

Speed, memory, effects and the world outside are measured. The judge runs
`impl/build.sh`, then the commands below, on this machine or its like (16
threads on 8 cores, 31 GB, Linux; one timed run at a time, nothing else
timed beside it). A wall time is of the whole process, its start
included, and is the best of ten. `+RTS --threads N` at the end of a
command sets the threads. The judge may change the sizes and the
constants inside `Bench.bend`'s terms; an implementation that knows the
benchmark terms by sight fails all of these.

The numbers to beat were measured here on 2026-12-17 (best of three), on
the three implementations that came before, each running the same three
programs written in its own language:

- **newlang**: a typed surface language, a core, an interpreter and a
  compiled runtime. Its bound is a second program, run on the input.
  Under its `digits` cost model arithmetic is priced by the digits of
  the numbers, under its `reference` model by their value.
- **nl**: newlang's core, written again in Bend. Same bounds.
- **telomare-laws**: built from laws, as this is. Its bound is a
  function of the program's text and the input's size, and its loops'
  turns are written in the text.

The programs (`Bench.bend` has each as a term, with its input):

| Program | What it does | Sizes |
|---|---|---|
| `counter N` | adds N to a total of 0; no loop | N = 10, 100, 1000, 10000, 100000, 1000000, 10000000 |
| `gcd K` | Euclid's algorithm with division on the Fibonacci numbers K + 1 and K: (89, 55) at 10, (1346269, 832040) at 30 | K = 10, 15, 20, 25, 30 |
| `gcdmod K` | the same with the remainder by a loop inside Euclid's loop | as `gcd` |
| `sumlist N` | sums a list of N numbers, 1000 each | N = 3, 10, 100, 1000, 10000 |
| `loop N` | N turns that each add 2, without arithmetic | N = 20000000 |
| `maptree K M` | work that splits: see M6 | K = 12, M = 10000 |
| `sumrange K N` | work that splits: see M6 | K = 12, N = 10000 |

`judge one P SIZES` prints the answer, `judge bound P SIZES` the bound
without running the program, `judge cost P SIZES` the steps and cells of
the counted run. Each then prints `ms E`, the milliseconds it took inside
the process.

### M1. The same answers

`impl/bin/judge one P SIZES +RTS --threads 1` and
`impl/bin/judge many P SIZES +RTS --threads 16` print the same `answer`
line, on every row of the table above, and it is this one:

| Program | Answer |
|---|---|
| `counter N` | N |
| `gcd K`, `gcdmod K` | 1 |
| `sumlist N` | 1000 * N |
| `loop 20000000` | 40000000 |
| `maptree 12 10000` | 204820484095 |
| `sumrange 12 10000` | 300139325440 |

### M2. Every row has a bound

`impl/bin/judge bound P SIZES` never prints `no bound`, on any row,
`gcdmod` included.

Today: telomare-laws has no bound for its Euclid with a loop inside a
loop (computing it stops past 2^48). newlang's reference bound has none
within a minute from `counter 1000000`, at `gcd 30` and from
`sumlist 100`; nl's digits bound none at `counter 10000000` and from
`sumlist 1000`.

### M3. The bound is close

For each row, the ratio of `judge bound`'s two numbers to `judge cost`'s
two numbers (bound steps / counted steps, bound cells / counted cells).
Both ratios are at least 1 by the laws `time` and `space`. They pass
when they are no more than the ratio newlang gives today on that row
under its digits model, the closest bound of the three:

| Row | newlang's bound | its measured cost | steps ratio to beat | cells ratio to beat |
|---|---|---|---|---|
| `counter 10` | (45, 19) | (41, 13) | 1.098 | 1.462 |
| `counter 100` | (69, 31) | (65, 22) | 1.062 | 1.409 |
| `counter 1000` | (93, 43) | (89, 31) | 1.045 | 1.387 |
| `counter 10000` | (125, 59) | (121, 43) | 1.033 | 1.372 |
| `counter 100000` | (149, 71) | (145, 52) | 1.028 | 1.365 |
| `counter 1000000` | (173, 83) | (169, 61) | 1.024 | 1.361 |
| `counter 10000000` | (205, 99) | (201, 73) | 1.020 | 1.356 |
| `gcd 10` | (687, 59) | (609, 44) | 1.128 | 1.341 |
| `gcd 15` | (1441, 87) | (1280, 65) | 1.126 | 1.338 |
| `gcd 20` | (2655, 115) | (2356, 86) | 1.127 | 1.337 |
| `gcd 25` | (4438, 143) | (3991, 107) | 1.112 | 1.336 |
| `gcd 30` | (6886, 170) | (6226, 128) | 1.106 | 1.328 |
| `sumlist 3` | (306, 64) | (258, 48) | 1.186 | 1.333 |
| `sumlist 10` | (898, 162) | (744, 127) | 1.207 | 1.276 |
| `sumlist 100` | (9147, 1341) | (7430, 1120) | 1.231 | 1.197 |
| `sumlist 1000` | (100028, 13044) | (80008, 11023) | 1.250 | 1.183 |
| `sumlist 10000` | (1106594, 130048) | none | 1.250 | 1.183 |

(`sumlist 10000` has no measured cost today; it is held to the row
above.) Over all the rows where newlang had both, under either model,
its measured steps were 80% to 98% of its bound. telomare-laws' bound for
these programs is about 10^11 steps whatever the input (2.7 to 4.2 hours
promised for runs of 3 ms to 1.7 s); with the counter's loop written for
numbers under 8192, its counted run went through 33% to 73% of the
bounded steps (a ratio of 1.37 to 3.0).

`loop 20000000`, `maptree 12 10000` and `sumrange 12 10000` pass at 1.25
for both ratios (the worst of the table).

`gcdmod` is not held to a ratio: its inner loop's fuel is the dividend
and its turns are the quotient, which nothing that does not run the loop
can know. Its ratios are reported.

### M4. The bound is cheap, and ahead of the run

- On every row of `counter`, `gcd`, `gcdmod`, `sumlist` and `loop`,
  `impl/bin/judge bound P SIZES +RTS --threads 1` prints `ms 2` or less,
  and its wall time is no more than 5 ms.
- Within each program its wall time at the largest size is no more than
  2 ms over its wall time at the smallest.
- On `maptree 12 10000` and `sumrange 12 10000` it prints an `ms` no more
  than a tenth of what `judge one` prints on the same row and threads.

Today, to know a bound takes (whole process, ms):

| Row | telomare-laws | newlang, digits | nl, digits | the run itself, today's best |
|---|---|---|---|---|
| `counter 10` | 3.8 | 14.1 | 30.3 | 3.3 |
| `counter 100` | 3.9 | 22.5 | 31.6 | 2.8 |
| `counter 1000` | 4.0 | 13.7 | 35.8 | 3.0 |
| `counter 10000` | 4.3 | 14.2 | 89.2 | 3.7 |
| `counter 100000` | 8.7 | 16.1 | 621 | 4.1 |
| `counter 1000000` | 51.7 | 14.0 | 6003 | 4.3 |
| `counter 10000000` | 484 | 13.9 | none | 3.4 |
| `gcd 10` | 4.6 | 38.3 | 64.5 | 3.2 |
| `gcd 15` | 3.7 | 36.9 | 81.2 | 3.3 |
| `gcd 20` | 4.8 | 37.7 | 233 | 4.5 |
| `gcd 25` | 13.0 | 40.5 | 1794 | 5.2 |
| `gcd 30` | 105 | 42.3 | 19322 | 4.9 |
| `sumlist 3` | 3.8 | 33.3 | 75.5 | 4.1 |
| `sumlist 10` | 3.9 | 33.0 | 174 | 4.0 |
| `sumlist 100` | 7.8 | 52.2 | 7863 | 4.1 |
| `sumlist 1000` | 45.9 | 258 | none | 4.5 |
| `sumlist 10000` | 433 | 2281 | none | 6.8 |

telomare-laws' grows with the input it has to read (a number there is as
many cells as its value): 0 to 141 ms inside the process. newlang's is a
second run on the input and grows with the run: under its reference
model, 1.03 s at `counter 10000`, 10.2 s at `counter 100000`, 37 s at
`gcd 25`. A bound here must not grow with either.

### M5. One core is fast

`impl/bin/judge one P SIZES +RTS --threads 1`: its wall time is no more
than today's best of the three on the row, or than 5 ms where today's
best is less (a Bend process that does nothing takes 3.4 to 3.9 ms to
start and end here, and the rows under 5 ms differ by less than that).

| Row | Today's best, ms | Whose |
|---|---|---|
| `counter 10` | 3.3 | nl |
| `counter 100` | 2.8 | telomare-laws |
| `counter 1000` | 3.0 | telomare-laws |
| `counter 10000` | 3.7 | nl |
| `counter 100000` | 4.1 | nl |
| `counter 1000000` | 4.3 | nl |
| `counter 10000000` | 3.4 | nl |
| `gcd 10` | 3.2 | telomare-laws |
| `gcd 15` | 3.3 | telomare-laws |
| `gcd 20` | 4.5 | newlang's interpreter |
| `gcd 25` | 5.2 | newlang's interpreter, nl |
| `gcd 30` | 4.9 | newlang's interpreter |
| `sumlist 3` | 4.1 | nl |
| `sumlist 10` | 4.0 | nl |
| `sumlist 100` | 4.1 | nl |
| `sumlist 1000` | 4.5 | newlang's interpreter |
| `sumlist 10000` | 6.8 | newlang's compiled runtime |
| `loop 20000000` | 1170 | newlang (nl: 3200) |

Most of these are a process's start: that is today's number. Where the
numbers are large the three differ by far more: telomare-laws takes
1.67 s on `counter 10000000`, 0.47 s on `gcd 30` and 1.62 s on
`sumlist 10000`, since its numbers are as many cells as their value; nl
takes 1.15 s on `sumlist 10000`. Today's runs also read their input as
text, which `judge` does not; the implementation's own command does (M8).

`maptree 12 10000` and `sumrange 12 10000` were never run by the three.
On one thread they are held to the rate of today's best loop:
`loop 20000000` is 160 million steps of `Spec.bend`'s `time` in 1.17 s,
7.3 ns a step. So no more than 3.0 s for `maptree 12 10000` (410 million
steps) and 3.6 s for `sumrange 12 10000` (494 million).

### M6. Many cores are faster, on work that splits

Work splits where a `Both`'s two halves are each heavy: the halves need
nothing of each other, so they can run side by side. A program that
splits is a tree of such `Both`s. Two are in `Bench.bend`:

- `maptree K M`: a full tree of `Both`s K deep; each `Both` hands its
  left half the left of its datum and its right half the right; each of
  the 2^K leaves sums 1 to M by a loop of M turns. Its input is a full
  tree of data K deep with M at each leaf. Nothing is shared between the
  halves.
- `sumrange K N`: a full tree of `Both`s K deep whose halves both read
  the same number, the right half first adding 2^l to it at level l;
  each leaf sums 1 to its number by a loop, and each `Both`'s two answers
  are added. The leaves get N, N + 1, ..., N + 2^K - 1.

For each of `maptree 12 10000` and `sumrange 12 10000`:

- the wall time of `impl/bin/judge one P SIZES +RTS --threads 1` divided
  by the wall time of `impl/bin/judge many P SIZES +RTS --threads 16` is
  at least **8**;
- `impl/bin/judge many P SIZES +RTS --threads 1` takes no more than 1.1
  times `impl/bin/judge one P SIZES +RTS --threads 1`.

And on every other row (the chain programs, where each step needs the
one before and nothing can split), `judge many ... +RTS --threads 16`
takes no more than 1.1 times `judge one ... +RTS --threads 1`, plus 2 ms.

Today: the three use one core. With 16 threads against 1 they take the
same time (nl: 3.4 against 3.8 ms on `counter 10000000`, 1.165 against
1.171 s on `sumlist 10000`; telomare-laws: 1.693 against 1.697 s on
`counter 10000000`, 0.509 against 0.528 s on `gcd 30`), and counter, gcd
and sumlist are chains that no runtime can split. On its own splitting
programs telomare-laws reports 8.5 times (4096 loops of 65536 turns:
13.8 s on one thread, 1.63 s on 16; its own earlier measurement, not
repeated on 2026-12-17). The ceiling on this machine: a
balanced tree of 1024 leaves joined by Bend's own parallel call takes
0.49 s on 1 thread, 0.25 on 2, 0.12 on 4, 0.07 on 8 and 0.04 on 16:
about 12 times.

### M7. Bounds are real

On every row, with (STEPS, CELLS) what `judge bound` prints:

- the wall time of `impl/bin/judge one P SIZES +RTS --threads 1` is no
  more than 5 ms + 100 ns * STEPS;
- its peak resident memory (as GNU `time -f %M` reports it), and that of
  `judge many ... +RTS --threads 16`, is no more than
  8 MB + 64 bytes * CELLS.

These are telomare-laws' stated constants for time (100 ns a step and
5 ms) and twice its 32 bytes a cell (with 8 MB): a cell here may carry
its sizes.

### M8. A program in the world

The only effect is the session of `Spec.bend`: lines in, lines out. The
implementation's own command, `impl/bin/newtel`, runs a text of its
surface language as one: it reads a datum from each line of its input,
calls the step on (state, input), prints the output on a line and keeps
the state, from the atom. A datum is written `12`, `(a, b)` or
`[a, b, c]` (the list `(a, (b, (c, 0)))`), and shown as a number where
it is one, else as `(a, b)`.

The judge runs `counter`, `gcd` and `sumlist` as the implementer wrote
them in the surface language (`impl/examples/`), one file each, on these
lines, and sees these:

| Program | Lines in | Lines out |
|---|---|---|
| counter | `5` `7` `0` `300` `4000` `12` `1000000` | `5` `12` `12` `312` `4312` `4324` `1004324` |
| gcd | `(1071, 462)` `(17, 5)` `(0, 5)` `(5, 0)` `(12, 12)` `(0, 0)` `(1, 1000)` `(2000, 1999)` `(987, 610)` `(10946, 6765)` | `21` `1` `5` `5` `12` `0` `1` `1` `1` `1` |
| sumlist | `[1, 2, 3]` `[]` `[10, 20, 30, 40, 50, 60]` `[0, 0, 7]` `[1000, 1000, 1000]` `[5]` | `6` `0` `210` `7` `3000` `5` |

With `+RTS --threads 16` the lines out are the same. The command also
prints, when asked, each step's bound before the step runs, and for
these three texts the bound must exist (`bounded`).

### M9. Laws are checked, not tried

A text may state laws. The command accepts a text only when it has
proved each for every argument; trying examples proves nothing. The
judge writes these in the surface language (from the implementer's
guide) and sees them accepted:

- for every number n: (n + 1) - 1 = n;
- the sum of the empty list is 0;
- for every number n: the sum of the list [n] is n;
- for every list xs: the length of xs with 1 added to each of its
  numbers is the length of xs;

and these refused, each with a line that says which law:

- for every number n: (n - 1) + 1 = n (false at 0);
- for every a and b: a - b = b - a;
- for every list xs: the sum of xs is 0.

### Numbers past a machine word

Bend's `Nat` is held in 48 bits when a program runs, and a run that
passes 2^48 - 1 stops. The laws are about numbers without end, and a
proof says nothing of that stop. So: every number in the benchmarks is
under 2^48; and a command that meets a number it cannot hold stops with
a message and a failing status. It never prints a wrong answer.

## What the laws leave open

For the implementer to design:

- The surface language: its syntax, its types, its data declarations and
  pattern matching, how a recursion becomes an `Iter` and where its fuel
  comes from, what it refuses and what it says then. The laws hold it to
  this: an accepted text is a term with a bound, and its laws are true.
  How laws are proved, and which true laws beyond M9's are found, is
  open.
- How data is kept (`I.Val`): how a number is one cell, whether a pair
  carries its sizes (`Nodes`, `Cells` and reading a list as a number are
  one step each in the model, so M7 wants them fast), what is done past a
  machine word.
- How a bound is found. `closed` says what it is, `time` and `space`
  that it holds, `exact_time` and `exact_space` what it is on flat terms;
  for terms with loops its closeness is M3's and which terms get one is
  M2's. Finding it may use every core.
- How `I.many` splits: which `Both`s run side by side, and when a `Both`
  is too small to be worth it.
- What a host does with a bound: budgets, and refusing a step whose
  bound is over one.
- A GPU. None of the laws asks for one.

## For the implementer

You are given the laws and Bend, and you design and build the language.

Deliver, all under `impl/` except the proofs:

1. `impl/Newtel.bend`, with the names `LAWS.bend` asks for: the types
   `Val` (which is `Data`) and `Code`, and `val`, `data`, `num`, `nat`,
   `pair`, `compile`, `one`, `many`, `steps`, `cells`, `bound`, `build`.
   Other modules of yours sit beside it.
2. `PROOF.bend` at the root. It imports `./LAWS.bend` and proves each law
   with a def of the law's name. `bend PROOF.bend --verdict` is the gate.
   A law you could not prove stays open: say which, and what you tested
   instead.
3. `impl/build.sh`. It builds `impl/bin/judge` from `Judge.bend`
   (`bend Judge.bend -o impl/bin/judge`, run at the root) and your own
   command `impl/bin/newtel` (M8, M9). Shell is a thin shim; the logic is
   in Bend.
4. Your surface language: a guide to it (`impl/GUIDE.md`) that is all a
   stranger needs to write a program and a law in it, and
   `impl/examples/` with `counter`, `gcd` and `sumlist` written in it.
5. `impl/MEASURED.md`: each measured law, the command you ran, the
   number you saw, pass or fail.

How it is built and run: `nix build .#bend` gives `result/bin/bend`, the
Bend these laws are checked with; `nix build .#clang` gives the C
compiler that `bend FILE -o OUT` needs on the `PATH`. Set
`BEND_NO_TELEMETRY=1` and `LC_ALL=C.UTF-8`. `bend guide` and `bend base`
are the guide and the library. A built binary takes `+RTS --threads N`.

Rules:

- Work only in `impl/` and `PROOF.bend`.
- Read nothing outside this directory but Bend's own guide and library
  (`bend guide`, `bend base`).
- `Spec.bend`, `LAWS.bend`, `Bench.bend`, `Judge.bend`, `README.md`,
  `flake.nix` and `flake.lock` are the human's and stay as they are. A
  law found false is reported, not reworded.
- No `@unsafe` and no foreign code behind anything a law names.
- Shell only as a thin shim; the logic in Bend.
- No network, no push, no rented machines, nothing deleted outside
  `impl/`.
- Report what is proved, what is only tested and what failed, as it is.
