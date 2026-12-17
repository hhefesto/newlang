#!/usr/bin/env zsh
# bench2.zsh NEWLANG NL [EXAMPLES] [REPS]: the bound of one step, from
# the built cost file, in each implementation: `newlang eval` and
# `nl eval` on FILE.cost.core and the step's boundary. A line per
# (program, model): the bound, the wall seconds of each (best of REPS,
# default 3, one run at a time), and nl's own milliseconds to read the
# file, to prepare its code and to run it.
zmodload zsh/datetime
newlang=${1:A}; nl=${2:A}
examples=${3:-${0:A:h}/../../examples}; reps=${4:-3}
out=$(mktemp -d)
best() {
  local b=1e9 s e i
  for i in {1..$reps}; do
    s=$EPOCHREALTIME; "$@" > /dev/null 2>&1; e=$EPOCHREALTIME
    (( e - s < b )) && b=$(( e - s ))
  done
  printf '%.3f' $b
}
typeset -A state input
state=(counter 300 gcd 0 sumlist 0 shapes 0 tree 0)
input=(counter 4000 gcd '(1071, 462)' sumlist '[10, 20, 30, 40, 50, 60]' shapes '[(1, [7, 8]), (1, [2, 3]), (0, [5])]' tree 7)
print "program\tmodel\tbound\tnewlang_s\tnl_s\tnl_read_ms\tnl_prepare_ms\tnl_run_ms"
for p in counter gcd sumlist shapes tree; do
  for m in reference digits; do
    d=$out/$p.$m; mkdir -p $d
    $newlang build $examples/$p.surface -o $d --model $m > /dev/null 2>&1
    s=$state[$p]
    # the tree's state: five numbers already in it
    if [[ $p == tree ]]; then for i in 5 3 8 1 4; do s=$($nl step $d/$p.core $s $i | sed -n 2p); done; fi
    x=$($nl boundary $s $input[$p])
    b=$($nl eval $d/$p.cost.core $x)
    [[ $b == $($newlang eval $d/$p.cost.core $x) ]] || b="DIFFER"
    h=$(best $newlang eval $d/$p.cost.core $x)
    n=$(best $nl eval $d/$p.cost.core $x)
    t=$($nl time $d/$p.cost.core $x 2>&1 > /dev/null | sed -n 's/^ms: parse \([0-9]*\), compile \([0-9]*\), run \([0-9]*\)$/\1\t\2\t\3/p')
    print "$p\t$m\t$b\t$h\t$n\t$t"
  done
done
