# What is claimed of newlang's core in Bend, beyond its agreement with
# newlang itself (test/parity.sh, which compares the two line by line).
# PROOF.bend proves each law; a law that turns out false is reported,
# not reworded.

import Base
import ./Core.bend as C

# Values (Value.hs, spec 2.5)
# ---------------------------

# pairV is a pair: its parts come back, though a zero-spine is stored
# as a number.
law fst_pair:
  for a: C.Val
  for b: C.Val
  {C.fstV(C.pairV(a, b)) == a : C.Val}

law snd_pair:
  for a: C.Val
  for b: C.Val
  {C.sndV(C.pairV(a, b)) == b : C.Val}

# the node count of a pair (8.2), whichever way it is stored
law nodes_pair:
  for a: C.Val
  for b: C.Val
  {C.nodes(C.pairV(a, b)) == 1n+Nat.add(C.nodes(a), C.nodes(b)) : Nat}

# Terms
# -----

# A term is the list of its factors, so composition is associative and
# id is its unit by construction: Term.hs's canon has nothing left to do.
law cat_id:
  for f: C.Ch
  {C.cat(f, C.Id{}) == f : C.Ch}

law cat_assoc:
  for f: C.Ch
  for g: C.Ch
  for h: C.Ch
  {C.cat(C.cat(f, g), h) == C.cat(f, C.cat(g, h)) : C.Ch}

# Code
# ----

# KThen is composition and KId the identity: the two stand for
# Library.hs's KSeq.
law run_then:
  for f: C.Code
  for g: C.Code
  for x: C.Val
  {C.run(C.KThen{f, g}, x) == C.run(g, C.run(f, x)) : C.Val}

law run_id:
  for x: C.Val
  {C.run(C.KId{}, x) == x : C.Val}

# a pair of codes is the pair of their answers
law run_pair:
  for f: C.Code
  for g: C.Code
  for x: C.Val
  {C.run(C.KPair{f, g}, x) == C.pairV(C.run(f, x), C.run(g, x)) : C.Val}

# A loop whose fuel is zero answers its payload, and runs nothing.
law repeat_zero:
  for h: C.Code
  for s: C.Val
  {C.run(C.KRepeat{h}, C.P{C.N{0n}, C.P{s, s}}) == C.P{s, s} : C.Val}

# The library's defining terms and their native meaning agree on these
# numerals (7.4a), by running both: the defining term as code with no
# intrinsics, and the intrinsic.
law add_2_3:
  {C.eval(False{}, C.addT(), C.P{C.N{2n}, C.N{3n}}) == C.prim(C.PAdd{}, C.P{C.N{2n}, C.N{3n}}) : C.Val}

law monus_5_3:
  {C.eval(False{}, C.monusT(), C.P{C.N{5n}, C.N{3n}}) == C.prim(C.PMonus{}, C.P{C.N{5n}, C.N{3n}}) : C.Val}

law mul_3_4:
  {C.eval(False{}, C.mulT(), C.P{C.N{3n}, C.N{4n}}) == C.prim(C.PMul{}, C.P{C.N{3n}, C.N{4n}}) : C.Val}

law lt_2_3:
  {C.eval(False{}, C.ltT(), C.P{C.N{2n}, C.N{3n}}) == C.prim(C.PLt{}, C.P{C.N{2n}, C.N{3n}}) : C.Val}

law eq_3_3:
  {C.eval(False{}, C.eqT(), C.P{C.N{3n}, C.N{3n}}) == C.prim(C.PEq{}, C.P{C.N{3n}, C.N{3n}}) : C.Val}

law divmod_7_2:
  {C.eval(False{}, C.divmodT(), C.P{C.N{7n}, C.N{2n}}) == C.prim(C.PDivmod{}, C.P{C.N{7n}, C.N{2n}}) : C.Val}

# With intrinsics, each defining term compiles to its one intrinsic.
law add_is_prim:
  {C.compile(True{}, C.addT()) == C.KPrim{C.PAdd{}} : C.Code}

law lt_is_prim:
  {C.compile(True{}, C.ltT()) == C.KPrim{C.PLt{}} : C.Code}

law divmod_is_prim:
  {C.compile(True{}, C.divmodT()) == C.KPrim{C.PDivmod{}} : C.Code}
