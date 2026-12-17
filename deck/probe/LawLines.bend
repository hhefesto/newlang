# The laws the deck shows (LawsCode.bend), a line each, for the flake's
# check `lawtext` to find every one in bend-functor's LAWS.bend.
import Base
import ../LawsCode.bend as LC

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(LC.all())
