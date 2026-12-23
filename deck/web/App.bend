import Base
import ../bend-frp/Web.bend as W
import ../bend-deck/Page.bend as P
import ../Deck.bend as Dk

# The deck as a bend-frp page: bend-deck's Page.bend, with these slides and
# this name. Its state is where the reader is (Nav.bend's View, a fold of
# the inputs: keys, clicks, the address); its view is a function of that
# state.

def names() -> P.Names:
  P.slides("ouro, and newlang before it")

def init() -> P.S:
  P.init(Dk.deck())

def view(s: P.S) -> W.Html:
  P.view(Dk.deck(), names(), s)

def step(s: P.S, i: W.Input) -> P.S & W.Out:
  W.app.step(~P.S, ~P.update, ~view, s, i)
