#!/usr/bin/env bash
# parity.sh NEWLANG NL TELOMARE [EXAMPLES] [INPUTS]: the programs written
# here in telomare-laws' language against newlang's own. For each .tel
# file, newlang builds the example it is written after; then telomare
# (one core), newlang's interpreter host and nl run the same inputs, and
# every answer must be the same (telomare's first line, the answer to its
# call on the atom, is left out). A program per core, all at once.
set -u
newlang=$(realpath "$1"); nl=$(realpath "$2"); telomare=$(realpath "$3")
here=$(realpath "$(dirname "$0")")
examples=$(realpath "${4:-$here/../examples}")
inputs=$(realpath "${5:-$here/inputs}")
out=$(mktemp -d)
one() {
  t=$1; p=$2; d=$out/$t
  mkdir -p "$d"
  "$newlang" build "$examples/$p.surface" -o "$d" --model digits > "$d/build.log" 2>&1 || { echo "FAIL $t: build of $p"; return; }
  "$telomare" "$here/$t.tel" < "$inputs/$t.in" 2>&1 | sed 1d > "$d/tel"
  "$newlang" stream "$d/$p.core" --backend interpreter < "$inputs/$t.in" > "$d/hs" 2>&1
  "$nl" run-plain digits "$d/$p.core" "$d/$p.cost.core" 0 "$inputs/$t.in" > "$d/bend" 2>&1
  if cmp -s "$d/tel" "$d/hs" && cmp -s "$d/tel" "$d/bend" && test "$(wc -l < "$d/tel")" = "$(wc -l < "$inputs/$t.in")"; then
    echo "same $t ($p): $(wc -l < "$d/tel") answers"
  else
    echo "DIFF $t ($p): telomare, newlang, nl:"; head -3 "$d/tel"; head -3 "$d/hs"; head -3 "$d/bend"
  fi
}
export -f one; export newlang nl telomare here examples inputs out
printf '%s\n' "counter counter" "counter-short counter" "gcd gcd" "gcd-mod gcd" "sumlist sumlist" |
  xargs -P "$(nproc)" -L 1 bash -c 'one $0 $1' > "$out/report" 2>&1
grep '^same' "$out/report" | sort; grep -v '^same' "$out/report"
! grep -q '^DIFF\|^FAIL' "$out/report" && test "$(grep -c '^same' "$out/report")" = 5
