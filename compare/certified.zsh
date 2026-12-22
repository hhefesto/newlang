#!/usr/bin/env zsh
# newlang's certificate at start (new at 6f9d830): `stream` with a
# --max-time proves a time bound before the run and skips the predictor.
# For each program and input, the certified bound (or none) and the
# measured time under the reference model. Writes certified.tsv.
#   zsh certified.zsh NEWLANG    (NEWLANG: newlang 6f9d830's bin/newlang)
set -eu
newlang=$1
here=${0:A:h}
examples=${here:h}/examples
tmp=$(mktemp -d)
trap 'rm -rf $tmp' EXIT
for p in counter gcd sumlist; do
  $newlang build $examples/$p.surface --model reference -o $tmp/$p > /dev/null 2>&1
done
# the inputs of bench.zsh
fib() { local a=1 b=1 i t; for (( i = 2; i <= $1; i++ )); do t=$(( a + b )); a=$b; b=$t; done; print "($b, $a)" }
list() { local i s="[1000"; for (( i = 2; i <= $1; i++ )); do s+=", 1000"; done; print -r -- "$s]" }
input() { case $1 in counter) print $2 ;; gcd) fib $2 ;; sumlist) list $2 ;; esac; }
print -r -- $'program\tsize\tcertified_time\tmeasured_time\tselection_ns' > $here/certified.tsv
for p n in counter 10 counter 100 counter 1000 counter 10000 counter 100000 counter 1000000 counter 10000000 \
           gcd 10 gcd 15 gcd 20 sumlist 3 sumlist 10; do
  out=$(input $p $n | timeout 600 $newlang stream $tmp/$p/$p.core --backend interpreter --model reference \
          --max-time 4000000000 --measure 2>&1 || true)
  c=$(print -r -- $out | sed -n 's/.*certified time <= \([0-9]*\).*/\1/p' | head -1)
  m=$(print -r -- $out | sed -n 's/^measured: time \([0-9]*\).*/\1/p' | head -1)
  s=$(print -r -- $out | sed -n 's/^selection: \([0-9]*\) ns.*/\1/p' | head -1)
  print -r -- "$p	$n	${c:-none}	${m:-none}	${s:-none}" >> $here/certified.tsv
done
