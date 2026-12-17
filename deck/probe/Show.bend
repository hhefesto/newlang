# The deck's animations and computed tables as plain text, to read them
# without a browser: bend probe/Show.bend
import Base
import ../bend-deck/Doc.bend as D
import ../Moves.bend as M

def lines(ls: List<&2, String>) -> String:
  match ls:
    case Nil{}:
      ""
    case Con{l, rest}:
      l ++ "\n" ++ lines(rest)

def turns(ts: List<&2, D.Turn>, +i: Nat) -> String:
  match ts:
    case Nil{}:
      ""
    case Con{D.Turn{ls, s}, rest}:
      "-- " ++ Nat.show(i) ++ ": " ++ s ++ "\n" ++ lines(ls) ++ turns(rest, 1n+i)

def table(rs: List<&2, List<&2, String>>) -> String:
  match rs:
    case Nil{}:
      ""
    case Con{r, rest}:
      String.join(r, " | ") ++ "\n" ++ table(rest)

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("== iter\n" ++ turns(M.m.iter(), 1n))
    IO.print("== twice\n" ++ turns(M.m.twice(), 1n))
    IO.print("== g.if\n" ++ turns(M.m.g.if(), 1n))
    IO.print("== g.twice\n" ++ turns(M.m.g.twice(), 1n))
    IO.print("== f.iter\n" ++ turns(M.m.f.iter(), 1n))
    IO.print("== cut\n" ++ turns(M.m.cut(), 1n))
    IO.print("== back\n" ++ turns(M.m.back(), 1n))
    IO.print("== sizes\n" ++ table(M.size.rows(7n, 0n)))
    IO.print("== reach\n" ++ table(M.reach.rows()))
    IO.print("== cut table\n" ++ table(M.cut.table(6n, 0n)))
