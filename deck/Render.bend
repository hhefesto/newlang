import Base
import ./bend-deck/Page.bend as P
import ./Deck.bend as Dk
import ./web/App.bend as A

# The whole deck as HTML (bend-frp's W.render), for the page to show before
# its script runs and for readers without one: the flake puts it inside
# web/index.html's root, and the page's script replaces it.
#
# It is the page's every-slide view from the first slide (P.whole.first),
# written a slide at a time and joined (P.rendered): one W.render of the
# whole page appends inside a single string as deep as the page is long,
# and with every law's code in it (slides 11-13) that overflowed the
# machine's stack.

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(String.join(P.rendered(Dk.deck(), A.names()), ""))
