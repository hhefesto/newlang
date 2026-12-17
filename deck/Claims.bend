import Base
import ./bend-deck/Claims.bend as C
import ./Deck.bend as Dk

# Every claim, table and card of the deck with its kind and its source, one
# per line (slide, kind, text, source; tab-separated), as README.md lists
# them.

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(C.lines(Dk.deck(), 1n))
