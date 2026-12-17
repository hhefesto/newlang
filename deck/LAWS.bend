# What depends on this deck's own slides and animations. How a reader moves
# among the slides is bend-deck's (its LAWS.bend holds for every deck); what
# the two languages and the translations do is bend-functor's
# (examples/newtel/LAWS.bend). PROOF.bend proves each law here, by
# computing; a law that turns out false is reported, not reworded.

import Base
import ./bend-deck/Nav.bend as N
import ./bend-deck/Doc.bend as D
import ./bend-functor/examples/newtel/Val.bend as V
import ./bend-functor/examples/newtel/New.bend as Nl
import ./bend-functor/examples/newtel/Tel.bend as T
import ./bend-functor/examples/newtel/Trans.bend as X
import ./bend-functor/examples/newtel/Cut.bend as C
import ./bend-functor/examples/newtel/Local.bend as L
import ./Moves.bend as M
import ./Deck.bend as Dk

# The deck
# --------

# Every page's own address leads back to it.
law addr_route:
  {N.addr_back(List.length(&2, D.Slide, Dk.deck())) == True{} : Bool}

# Every claim, table, card, fact, diagram and rewrite names where it comes
# from.
law sourced:
  {D.sourced(Dk.deck()) == True{} : Bool}

# Every diagram and every rewrite can be drawn, each under a name of its own.
law drawn:
  {D.drawn(Dk.deck()) == True{} : Bool}

# The rewrites: where each ends
# -----------------------------

# G on the branch: the last frame has no G(...) and no cond left, and is
# what Trans.bend's G answers.
law g_if_end:
  {M.gm.fin(M.g.end(M.t.branch())) == X.G(M.t.branch()) : Nl.Term}

law g_if_done:
  {M.gm.rest(M.g.end(M.t.branch())) == 0n : Nat}

# G on three Twices.
law g_twice_end:
  {M.gm.fin(M.g.end(M.t.thrice())) == X.G(M.t.thrice()) : Nl.Term}

law g_twice_done:
  {M.gm.rest(M.g.end(M.t.thrice())) == 0n : Nat}

# F(2) on newlang's subtraction: no F(...), step or tower left, and what
# Trans.bend's F answers.
law f_iter_end:
  {M.fm.fin(M.f.end(2n, L.sub())) == X.F(2n, L.sub()) : T.F}

law f_iter_done:
  {M.fm.rest(M.f.end(2n, L.sub())) == 0n : Nat}

# The way back: out through G, then back through F(1); what comes back is
# F(1) of G of the program, and is not the program.
law back_end:
  {M.fm.fin(M.f.end(1n, M.gm.fin(M.g.end(M.t.once())))) == X.F(1n, X.G(M.t.once())) : T.F}

law back_done:
  {M.fm.rest(M.f.end(1n, M.gm.fin(M.g.end(M.t.once())))) == 0n : Nat}

law back_text:
  {M.t.show(X.F(1n, X.G(M.t.once()))) == "Then{Left, Left}" : String}

# The runs: where each ends
# -------------------------

# The turns of newlang's Iter end at what New.bend's eval answers.
law iter_end:
  {V.right(M.it.end(8n, M.n.succ(), M.at.three())) == Nl.eval(M.n.add(), M.at.three()) : V.V}

# The four runs of the floor's body end at what Tel.bend's mean answers.
law twice_end:
  {C.stepsT(4n, M.t.succ(), L.sp(2n)) == T.mean(M.t.four(), L.sp(2n)) : V.V}

# F(1)'s two guarded steps end at what its floor program means, which is
# newlang cut at fuel 1, at both inputs shown; and at (3, 2) newlang's own
# answer is another.
law cut_end:
  {V.right(C.stepsT(2n, M.f1.step(), M.at.three())) == T.mean(M.f1.add(), M.at.three()) : V.V}

law cut_end_short:
  {V.right(C.stepsT(2n, M.f1.step(), M.at.one())) == T.mean(M.f1.add(), M.at.one()) : V.V}

law cut_is_cut:
  {T.mean(M.f1.add(), M.at.three()) == C.evalC(1n, M.n.add(), M.at.three()) : V.V}

law cut_answers:
  {M.v.show(T.mean(M.f1.add(), M.at.three())) ++ " and " ++ M.v.show(Nl.eval(M.n.add(), M.at.three())) == "4 and 5" : String}

law short_answers:
  {M.v.show(T.mean(M.f1.add(), M.at.one())) ++ " and " ++ M.v.show(Nl.eval(M.n.add(), M.at.one())) == "3 and 3" : String}
