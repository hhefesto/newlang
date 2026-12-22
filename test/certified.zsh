#!/usr/bin/env zsh
# A finite check of the per-record time certificates (stream --max-time):
# on every record where the host certifies "time <= X" before running,
# the measured time must be at most X. Prints one row per record and
# exits 1 on any violation. It tests, it does not prove: the proof is the
# argument in Core/Recurrence.hs (numericTraversal and the arithmetic
# rules), and this only looks for counterexamples to it.
#
#   zsh test/certified.zsh NEWLANG [OUT.tsv]
set -u
N=${1:?usage: certified.zsh NEWLANG [OUT.tsv]}
out=${2:-/dev/stdout}
tmp=$(mktemp -d)
trap 'rm -rf $tmp' EXIT
root=${0:A:h:h}

fib() { local a=1 b=1 i t; for (( i = 2; i <= $1; i++ )); do t=$(( a + b )); a=$b; b=$t; done; print "($b, $a)" }
list() { local i s="[$2"; for (( i = 2; i <= $1; i++ )); do s+=", $2"; done; print -r -- "$s]" }

typeset -A inputs
inputs=(
  counter "0 1 10 1000 100000 10000000"
  gcd "(0, 0)|(5, 0)|(0, 5)|(12, 12)|(1071, 462)|(1000, 999)|$(fib 10)|$(fib 15)|$(fib 20)|(123456, 7890)"
  sumlist "[]|[0]|[1, 2, 3]|$(list 10 1)|$(list 10 1000)|$(list 100 7)|$(list 3 100000)|[[1, 2], 3]|[(1, 2), 0]"
)
bad=0
print -r -- $'model\tprogram\tinput\tcertified\tmeasured' > $out
for model in reference digits; do
  for p in counter gcd sumlist; do
    $N build $root/examples/$p.surface --model $model -o $tmp/$model-$p > /dev/null 2>&1 || { print "build failed: $p $model"; exit 2 }
    sep=' '; [[ $p != counter ]] && sep='|'
    for x in ${(ps:$sep:)inputs[$p]}; do
      r=$(print -r -- "$x" | timeout 600 $N stream $tmp/$model-$p/$p.core --backend interpreter \
            --model $model --max-time 100000000000000000 --measure 2>&1)
      c=$(print -r -- "$r" | sed -n 's/.*certified time <= \([0-9]*\).*/\1/p')
      m=$(print -r -- "$r" | sed -n 's/^measured: time \([0-9]*\).*/\1/p')
      print -r -- "$model	$p	$x	${c:-none}	${m:-?}" >> $out
      # A run that dies (out of memory in the certificate, say) fails too.
      if [[ -z $m ]]; then
        print -u2 -r -- "NO RUN $model $p $x"
        bad=1
      elif [[ -n $c ]] && (( m > c )); then
        print -u2 -r -- "VIOLATION $model $p $x: certified $c < measured $m"
        bad=1
      fi
    done
  done
done
exit $bad
