#!/usr/bin/env zsh
# bench.zsh NEWLANG NL [EXAMPLES] [INPUTS] [REPS]: wall seconds of the
# interpreter host of each implementation on the same inputs, a line per
# (program, model, way): the best of REPS runs each (default 3), one
# run at a time so that the two do not share cores. Ways as in
# parity.sh; the times include reading and preparing the files.
zmodload zsh/datetime
newlang=${1:A}; nl=${2:A}
examples=${3:-${0:A:h}/../../examples}; inputs=${4:-${0:A:h}/inputs}; reps=${5:-3}
out=$(mktemp -d)
best() {  # best CMD...: the least wall time of reps runs, stdin from $in
  local b=1e9 s e i
  for i in {1..$reps}; do
    s=$EPOCHREALTIME; "$@" < $in > /dev/null 2>&1; e=$EPOCHREALTIME
    (( e - s < b )) && b=$(( e - s ))
  done
  printf '%.3f' $b
}
print "program\tmodel\tway\tnewlang_s\tnl_s"
for p in counter gcd sumlist shapes tree; do
  for m in reference digits; do
    d=$out/$p.$m; mkdir -p $d
    $newlang build $examples/$p.surface -o $d --model $m > /dev/null 2>&1
    in=$inputs/$p.in
    for way in run-plain run-cost run-measure run; do
      case $way in
        run) flags=(--cost --measure) ;;
        run-cost) flags=(--cost) ;;
        run-measure) flags=(--measure) ;;
        run-plain) flags=() ;;
      esac
      h=$(best $newlang stream $d/$p.core --backend interpreter $flags --model $m)
      b=$(best $nl $way $m $d/$p.core $d/$p.cost.core 0 $in)
      print "$p\t$m\t$way\t$h\t$b"
    done
  done
done
