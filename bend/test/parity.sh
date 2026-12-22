#!/usr/bin/env bash
# parity.sh NEWLANG NL [EXAMPLES] [INPUTS]: the Bend tools against
# newlang itself. For each example program and each cost model, newlang
# builds the .core and .cost.core files; then its interpreter host and
# nl's run the same inputs four ways (bound and exact cost, only the
# bound, only the cost, neither), and every line must be the same.
# A run (program, model, way) per core, all at once.
set -u
newlang=$(realpath "$1"); nl=$(realpath "$2")
examples=$(realpath "${3:-$(dirname "$0")/../../examples}")
inputs=$(realpath "${4:-$(dirname "$0")/inputs}")
out=$(mktemp -d)
one() {
  p=$1; m=$2; way=$3; d=$out/$p.$m
  case $way in
    run) flags="--cost --measure" ;;
    run-cost) flags="--cost" ;;
    run-measure) flags="--measure" ;;
    run-plain) flags="" ;;
  esac
  # shellcheck disable=SC2086
  "$newlang" stream "$d/$p.core" --backend interpreter $flags --model "$m" < "$inputs/$p.in" > "$d/$way.hs" 2>&1
  "$nl" "$way" "$m" "$d/$p.core" "$d/$p.cost.core" 0 "$inputs/$p.in" > "$d/$way.bend" 2>&1
  if cmp -s "$d/$way.hs" "$d/$way.bend"; then
    echo "same $p $m $way: $(wc -l < "$d/$way.hs") lines"
  else
    echo "DIFF $p $m $way: newlang, then nl:"; head -3 "$d/$way.hs"; head -3 "$d/$way.bend"
  fi
}
build() {
  p=$1; m=$2; d=$out/$p.$m
  mkdir -p "$d"
  "$newlang" build "$examples/$p.surface" -o "$d" --model "$m" > "$d/build.log" 2>&1 || echo "FAIL $p $m: build"
}
export -f one build; export newlang nl examples inputs out
pairs() { for p in counter gcd sumlist shapes tree; do for m in reference digits; do echo "$p $m"; done; done; }
pairs | xargs -P "$(nproc)" -L 1 bash -c 'build $0 $1' > "$out/builds" 2>&1
pairs | while read -r p m; do for w in run run-cost run-measure run-plain; do echo "$p $m $w"; done; done |
  xargs -P "$(nproc)" -L 1 bash -c 'one $0 $1 $2' > "$out/report" 2>&1
cat "$out/builds"; grep '^same' "$out/report" | sort; grep -v '^same' "$out/report"
! grep -q '^DIFF\|^FAIL' "$out/builds" "$out/report" && test "$(grep -c '^same' "$out/report")" = 40
