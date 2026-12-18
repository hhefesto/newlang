# newtel's laws.
#
# newtel is a language whose every program ends, within a time and a space
# known before it runs, and answers the same on one core and on many.
# Spec.bend has the words: the data, the core every program is a term of
# (S.T), what a term answers (S.mean) and what a run of it costs (S.time,
# S.space). These laws hold one implementation to them.
#
# The implementation, impl/Newtel.bend, gives:
#   I.Val            its own data: how it keeps a datum to be fast. It is
#                    Data (it may be copied).
#   I.val(d)         the datum d, as the implementation keeps it.
#   I.data(v)        the datum a value is.
#   I.num(n)         the number n, made without counting to n.
#   I.nat(v)         a value read as a number (S.num of it).
#   I.pair(a, b)     the pair of two values.
#   I.Code           a term made ready to run.
#   I.compile(t)     the term t, ready.
#   I.one(c, v)      the answer of c on v, on one core.
#   I.many(c, v)     the same on every core.
#   I.steps(t, v)    the steps of the run of t on v, counted.
#   I.cells(t, v)    its cells, counted.
#   I.bound(t)       the bound of t: Some{b}, where b is a term that takes
#                    the datum t is about to run on to (steps, cells); or
#                    None{}, and then t is refused: a term with no bound
#                    is not a program.
#   I.build(text)    a text of the surface language: Done{b}, the step it
#                    defines and the laws it states (S.Built), or Fail{why}.
#
# The human owns this file, Spec.bend, Bench.bend and Judge.bend.
# PROOF.bend proves the laws; a law that turns out false is reported, not
# reworded.

import Base
import ./Spec.bend as S
import ./impl/Newtel.bend as I

# Values
# ------

# LAW (whole): every datum can be kept, and keeping it loses nothing.
law whole:
  for d: S.D
  {I.data(I.val(d)) == d : S.D}

# LAW (number): the number made at once is the number n.
law number:
  for n: Nat
  {I.num(n) == I.val(S.nat(n)) : I.Val}

# LAW (pair): the pair of two values is the pair of their data.
law pair:
  for x: S.D
  for y: S.D
  {I.pair(I.val(x), I.val(y)) == I.val(S.Pair{x, y}) : I.Val}

# LAW (length): a value read as a number is its datum's right spine,
# counted.
law length:
  for d: S.D
  {I.nat(I.val(d)) == S.num(d) : Nat}

# Answers
# -------

# LAW (total): every term answers every datum. Bend proves this of nothing
# that might not end, and `--verdict` of nothing that leans on @unsafe or
# foreign code: what the proof settles is that I.one is such a function.
law total:
  for t: S.T
  for d: S.D
  exs r: I.Val
  {I.one(I.compile(t), I.val(d)) == r : I.Val}

# LAW (one): on one core, a term answers what it means.
law one:
  for t: S.T
  for d: S.D
  {I.one(I.compile(t), I.val(d)) == I.val(S.mean(t, d)) : I.Val}

# LAW (many): and on every core the same.
law many:
  for t: S.T
  for d: S.D
  {I.many(I.compile(t), I.val(d)) == I.val(S.mean(t, d)) : I.Val}

# The counted run
# ---------------

# LAW (steps): the steps the implementation counts are the run's steps:
# none added, none left out.
law steps:
  for t: S.T
  for d: S.D
  {I.steps(t, I.val(d)) == S.time(t, d) : Nat}

# LAW (cells): nor cells.
law cells:
  for t: S.T
  for d: S.D
  {I.cells(t, I.val(d)) == S.space(t, d) : Nat}

# The bound
# ---------

# LAW (closed): a bound has no loop. So it is computed without running the
# program, or anything else: there is nothing in it that repeats.
law closed:
  for t: S.T
  for b: S.T
  for e: {I.bound(t) == Some{b} : Maybe<&2, S.T>}
  {S.loops(b) == 0n : Nat}

# LAW (ahead): computing a bound takes no more steps than the bound's own
# text is long, whatever the datum: its cost does not grow with the run it
# bounds, nor with the input.
law ahead:
  for t: S.T
  for b: S.T
  for d: S.D
  for e: {I.bound(t) == Some{b} : Maybe<&2, S.T>}
  {Nat.is_le(S.time(b, d), S.forms(b)) == True{} : Bool}

# LAW (time): no run takes more steps than its bound says.
law time:
  for t: S.T
  for b: S.T
  for d: S.D
  for e: {I.bound(t) == Some{b} : Maybe<&2, S.T>}
  {Nat.is_le(S.time(t, d), S.said_time(b, d)) == True{} : Bool}

# LAW (space): nor holds more cells.
law space:
  for t: S.T
  for b: S.T
  for d: S.D
  for e: {I.bound(t) == Some{b} : Maybe<&2, S.T>}
  {Nat.is_le(S.space(t, d), S.said_space(b, d)) == True{} : Bool}

# LAW (flat): a term with no loop always has a bound.
law flat:
  for t: S.T
  for e: {S.loops(t) == 0n : Nat}
  exs b: S.T
  {I.bound(t) == Some{b} : Maybe<&2, S.T>}

# LAW (exact time): and that bound is exact: where a program has no loop,
# its bound says the very steps its run takes, on every datum.
law exact_time:
  for t: S.T
  for b: S.T
  for d: S.D
  for e: {S.loops(t) == 0n : Nat}
  for f: {I.bound(t) == Some{b} : Maybe<&2, S.T>}
  {S.said_time(b, d) == S.time(t, d) : Nat}

# LAW (exact space): and the very cells.
law exact_space:
  for t: S.T
  for b: S.T
  for d: S.D
  for e: {S.loops(t) == 0n : Nat}
  for f: {I.bound(t) == Some{b} : Maybe<&2, S.T>}
  {S.said_space(b, d) == S.space(t, d) : Nat}

# The surface
# -----------

# LAW (lawful): a law of an accepted text is true: its term answers true
# on every datum. A text with a law the checker cannot prove is refused,
# and nothing is checked while a program runs. (A law about arguments of
# some kind answers true on a datum that is not of that kind.)
law lawful:
  for text: String
  for b: S.Built
  for k: Nat
  for d: S.D
  for e: {I.build(text) == Done{b} : Result<&2, &2, String, S.Built>}
  {S.yes(S.mean(S.claim(S.laws(b), k), d)) == True{} : Bool}

# LAW (bounded): the step of an accepted text has a bound. A text whose
# step has none is refused.
law bounded:
  for text: String
  for b: S.Built
  for e: {I.build(text) == Done{b} : Result<&2, &2, String, S.Built>}
  exs c: S.T
  {I.bound(S.step(b)) == Some{c} : Maybe<&2, S.T>}
