# newtel: the surface language

A newtel text is one **step** and any number of **laws**. The command
runs the step as a session: a datum comes in on each line, the step is
called on (state, input), its output goes out on a line, and its state is
kept for the next line. Before any line is read the text is built, and it
is built only if

- the step has a **bound**: a formula, found without running the step,
  for the most steps and cells a call can take on a given (state, input);
- each law is **proved**, for every argument, not tried on examples.

A text that fails either is refused, with a line that says why.

## Build and run

    impl/build.sh                        # builds impl/bin/newtel (and impl/bin/judge)
    impl/bin/newtel FILE < LINES         # run FILE as a session
    impl/bin/newtel FILE --bound         # print each step's bound before the step
    impl/bin/newtel FILE --budget S C    # refuse a step whose bound is over S steps or C cells
    impl/bin/newtel FILE --check         # build only: print `accepted`, read no input
    impl/bin/newtel FILE +RTS --threads 16   # the same lines, on 16 threads

A session of `impl/examples/counter.nt`:

    $ printf '5\n7\n300\n' | impl/bin/newtel impl/examples/counter.nt --bound
    bound 11 8
    5
    bound 11 10
    12
    bound 11 10
    312

`bound STEPS CELLS` is said before the step runs: the step takes no more
than STEPS steps and holds no more than CELLS cells, its input included
(the laws `time` and `space`: both are proved, for every text and every
input). With `--budget`, a step over the budget is not run: the line out
is `refused STEPS CELLS` and the state stays as it was.

Exit status: 0; 1 when the text is refused, when a line is not a datum,
or when a number passes 2^48 - 1; 2 for a bad command line. Messages go
to the error stream.

## Data

There is one kind of datum: the atom, or a pair of two data.

- A **number** n is the atom under n pairs: 0 is the atom, n + 1 is the
  pair (0, n).
- A **list** is the atom, or the pair (first, rest). `[a, b, c]` is
  `(a, (b, (c, 0)))`, and `[]` is 0.

So the pair (0, 7) *is* the number 8, the list `[0, 0]` is the number 2,
and any datum read as a number is the length of its right spine: of a
list, how many it holds.

On a line of input a datum is written `12`, `(a, b)` or `[a, b, c]`
(commas may be left out). On a line of output it is shown as a number
where it is one, else as `(a, b)`. An empty line is skipped.

A datum has two sizes. Its **nodes** are all its pairs: the number n has
n. Its **cells** are what it takes to hold: the atom none, a number one
whatever its value, any other pair one and the cells of its halves.

## A text

    ; a comment runs to the end of the line
    (step PATTERN BODY)
    (law NAME (NAMES...) (= LEFT RIGHT))

Forms are in round brackets, the name of the form first. A comma is a
space. A text has at most one step; with none, its step answers its input
and keeps its state.

## The step

`(step PATTERN BODY)`: PATTERN names the parts of (state, input), and
BODY answers `(pair NEW-STATE OUTPUT)`. The first state is 0.

    (step (total n)
      (pair (+ total n) (+ total n)))

A **pattern** is a name, or `(p q)` for the two halves of a pair;
`(p q r)` is `(p (q r))`, and so on. `(state (a b))` names the state and
the two halves of the input. A name that is not used costs nothing.

### Expressions

| Form | Answers |
|---|---|
| `12` | the number |
| `name` | what the pattern, a `let` or a `loop` named |
| `()` or `[]` | the atom, 0 |
| `[a b c]` | the list of a, b and c |
| `(pair a b)` | the pair |
| `(left a)`, `(right a)` | the half of a pair (of a number n + 1: 0 and n; of 0: 0) |
| `(+ a b)`, `(* a b)` | the sum, the product |
| `(- a b)` | the difference, and 0 where b is the larger |
| `(/ a b)`, `(% a b)` | the quotient and the remainder; where b is 0, 0 and a |
| `(< a b)`, `(= a b)` | 1 or 0 (`=` compares the two as numbers) |
| `(bits a)` | the binary digits of a: 0 has none, 5 has three |
| `(nodes a)`, `(cells a)` | the two sizes of a |
| `(length a)` | a read as a number: the length of a list |
| `(sum a)` | the sum of a list of numbers |
| `(if c a b)` | a where c is not 0 (not the atom), else b |
| `(let PATTERN e body)` | body, with PATTERN naming the parts of e |
| `(loop fuel start PATTERN body)` | a loop: see below |
| `(map list x body)` | the list of body for each x of the list (in laws: see Limits) |

Arithmetic reads its arguments as numbers, so `(+ xs 1)` on a list is its
length and one.

### Loops

There is no recursion. A repetition is a loop with **fuel**, a number
that says how many turns it may take at most:

    (loop FUEL START PATTERN BODY)

The loop has a state, first START. PATTERN names the parts of the state
and BODY answers `(pair GO NEXT)`: where GO is not 0 and fuel is left,
the loop takes another turn from NEXT; else it ends. The loop answers its
last state. Fuel is a number you can compute from what you have: the
length of a list, a number of the input, an arithmetic of them. It is
where the bound comes from: turns are never more than fuel.

    ; the largest number of a list (impl/examples/max.nt)
    (step (state xs)
      (pair state
        (right
          (loop (length xs) (pair xs 0) (rest best)
            (if rest
              (let (x more) rest
                (pair 1 (pair more (if (< best x) x best))))
              (pair 0 (pair rest best)))))))

BODY may name what is outside the loop (`impl/examples/power.nt`). A loop
whose body names only its own state is the faster one: where that state
is one number or a pair of two and the body is arithmetic, its turns run
in registers, a few nanoseconds each. `(map list x body)`'s body names
only x.

Choose the least fuel you can argue for: the bound is the fuel times the
cost of a turn. `impl/examples/gcd.nt` gives Euclid's loop
`2 * bits(a + b) + 2` turns, and its bound is a few hundred steps on
numbers of any size; with `a + b + 1` for fuel the answers are the same
and the bound is in the millions.

### The bound, and what has none

The bound is found from the text alone, and is itself a small formula
over the sizes of (state, input): to know it takes microseconds, however
long the step would run. A step with no loop has an exact one. For a step
with loops it is found when:

- the fuel of the first loop a step enters may be anything;
- the fuel of a loop inside a loop, or after one, is no more than a size
  of what the step was given: a number of the input or one counted down
  from it, a length, a product of such. A number that a loop counts *up*,
  or adds up, is not known to be small, and may not be fuel;
- a loop's state does not grow in cells from turn to turn. Numbers in it
  may grow as they like (a number is one cell). A list in it may shrink
  or stay, and may not grow: a loop that builds a list has no bound.

A step with no bound is refused: `newtel: refused: step: no bound`.

## Laws

    (law NAME (NAMES...) (= LEFT RIGHT))

says: for every value of the names, LEFT and RIGHT answer the same
number. The two sides are written with

    12   name   []   [a b c]   (+ a b)   (- a b)
    (sum l)   (length l)   (map l x body)

where `body` is any expression of the step's language over x. A text is
accepted only when each law is proved; a law that is not is named:

    newtel: refused: law sub-add: not proved

Laws are proved by rewriting both sides, then comparing them. The rules,
each proved sound in `PROOF.bend`:

- `x + 0` is `x`;
- `(x + y) - y` is `x`;
- `(sum [])` is 0, and `(sum [a b ...])` is `a + (sum [b ...])`;
- `(length [])` is 0, and `(length (map l x body))` is `(length l)`.

These are accepted (`impl/examples/laws.nt`):

    (law add-sub (n) (= (- (+ n 1) 1) n))
    (law sum-nil () (= (sum []) 0))
    (law sum-one (n) (= (sum [n]) n))
    (law map-length (xs) (= (length (map xs x (+ x 1))) (length xs)))

and so are `(= (sum [a b]) (+ a b))` and `(= (- (+ a b) b) a)`. These are
refused, as they are false (`impl/examples/refused/`):

    (law sub-add (n) (= (+ (- n 1) 1) n))      ; false at 0
    (law sub-swap (a b) (= (- a b) (- b a)))
    (law sum-zero (xs) (= (sum xs) 0))

A law that is true and needs more than the rules above is refused too:
`(= (+ a b) (+ b a))`, `(= (+ 0 a) a)` and `(= (+ 1 2) 3)` are not
proved. A refusal says the law was not proved, never that it is false.

## What a refusal says

    newtel: refused: step: no bound
    newtel: refused: step: pair: +: unknown name j      (where: in the + in the pair)
    newtel: refused: step: if: no such form of two parts
    newtel: refused: step: a text has one step
    newtel: refused: step: pair: the number 281474976710656 is past 2^48 - 1
    newtel: refused: a ( or [ is not closed
    newtel: refused: law NAME: not proved
    newtel: refused: law NAME: *: not a form a law may use
    newtel: not a datum: write 12, (a, b) or [a, b, c], each number under 2^48

## Limits

- Numbers are held in 48 bits, and so are a datum's nodes: the pair of
  two numbers near 2^47 has more nodes than that. A run that passes
  2^48 - 1 stops with `bend: a Nat past the largest immediate 2^48-1` and
  status 1. It never prints a wrong answer.
- A loop that builds a list has no bound, so `map` in a step is refused
  today (`step: no bound`); in a law it needs none.
- There are no functions and no types to declare: a step is one
  expression, and data is the atom and pairs.
- The laws that are proved are those the rules above reach.

## The three examples

`impl/examples/counter.nt`: the state is the total.

    (step (total n)
      (pair (+ total n) (+ total n)))

`impl/examples/gcd.nt`: the input is a pair, the answer its greatest
common divisor.

    (step (state (a b))
      (pair state
        (left
          (loop (+ (* 2 (bits (+ a b))) 2) (pair a b) (x y)
            (if y
              (pair 1 (pair y (% x y)))
              (pair 0 (pair x y)))))))

`impl/examples/sumlist.nt`: the input is a list, the answer its sum.

    (step (state xs)
      (pair state (sum xs)))

    $ printf '[1, 2, 3]\n[]\n[5]\n' | impl/bin/newtel impl/examples/sumlist.nt
    6
    0
    5
