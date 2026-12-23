#!/usr/bin/env zsh
# ouro.zsh BASE OURO [REPS] [LIMIT] [TABLES]
#
# newlang 6f9d830 (BASE, its bin/newlang) against the branch ouro (OURO,
# 6f9d830 and ebea286), on bench.zsh's three programs and inputs, under
# both cost models. Writes beside this script:
#
#   ouro-build.tsv  per program and model, for each version: what
#                   `build --all-inputs` proves (a formula, or why not),
#                   the seconds a plain `build` takes (best of REPS), and
#                   whether the two versions build the same .core and
#                   .cost.core and compile the same executable, byte for
#                   byte (the same bytes run at the same speed; `compile`
#                   needs a C compiler on PATH, else `no cc`).
#   ouro.tsv        per program, input, model and --max-time budget, for
#                   each version: which bound the session reports
#                   (certified, before the run; or predicted, the
#                   predictor's), its value, the measured time, the
#                   `selection` nanoseconds, and the session's wall
#                   seconds (best of REPS, the run included).
#
# Two budgets: 4000000000 (certified.zsh's) and 1e17 (any certificate is
# under it). A session that passes LIMIT seconds (default 60) is `none`,
# and the larger inputs of the same row are not tried. TABLES: `build`,
# `sessions` or both (the default).
zmodload zsh/datetime
base=${1:A}; ouro=${2:A}; reps=${3:-3}; limit=${4:-60}
tables=" ${5:-build sessions} "
here=${0:A:h}; examples=$here/../examples
out=$(mktemp -d); trap 'rm -rf $out' EXIT

fib() { local a=1 b=1 i t; for (( i = 2; i <= $1; i++ )); do t=$(( a + b )); a=$b; b=$t; done; print "($b, $a)" }
list() { local i s="[1000"; for (( i = 2; i <= $1; i++ )); do s+=", 1000"; done; print -r -- "$s]" }
input() { case $1 in counter) print $2 ;; gcd) fib $2 ;; sumlist) list $2 ;; esac }
typeset -A sizes
sizes=(counter "10 100 1000 10000 100000 1000000 10000000" gcd "10 15 20 25 30" sumlist "3 10 100 1000 10000")
typeset -A bin; bin=(6f9d830 $base ouro $ouro)

wall() {  # wall seconds of one call, stdin from $1; 124 on timeout
  local in=$1 s e; shift
  s=$EPOCHREALTIME; timeout $limit "$@" < $in > /dev/null 2>&1 || { (( $? == 124 )) && { print none; return } }
  e=$EPOCHREALTIME; printf '%.4f' $(( e - s ))
}
best() {  # best of reps; a call over 10 s is not repeated
  local in=$1; shift
  local b=1e9 t i
  for i in {1..$reps}; do
    t=$(wall $in "$@"); [[ $t == none ]] && { print none; return }
    (( t < b )) && b=$t; (( t > 10 )) && break
  done
  printf '%.4f' $b
}

for p in counter gcd sumlist; do for n in ${=sizes[$p]}; do input $p $n > $out/$p.$n.in; done; done
for v in 6f9d830 ouro; do
  for m in reference digits; do
    for p in counter gcd sumlist; do
      ${bin[$v]} build $examples/$p.surface -o $out/$v/$m --model $m > /dev/null 2>&1
    done
  done
  for p in counter gcd sumlist; do ${bin[$v]} compile $examples/$p.surface -o $out/$v/$p.exe > /dev/null 2>&1; done
done

[[ $tables == *" build "* ]] && {
  print "program\tmodel\tversion\tall_inputs\tbuild_s\tcore_same\tcost_same\texe_same"
  for p in counter gcd sumlist; do
    for m in reference digits; do
      cs=$(cmp -s $out/6f9d830/$m/$p.core $out/ouro/$m/$p.core && print same || print DIFFER)
      ks=$(cmp -s $out/6f9d830/$m/$p.cost.core $out/ouro/$m/$p.cost.core && print same || print DIFFER)
      xs="no cc"
      [[ -f $out/6f9d830/$p.exe ]] && xs=$(cmp -s $out/6f9d830/$p.exe $out/ouro/$p.exe && print same || print DIFFER)
      for v in 6f9d830 ouro; do
        a=$(timeout $limit ${bin[$v]} build $examples/$p.surface --model $m --all-inputs -o $out/ai 2>&1 \
              | sed -n 's/^proof-opt: plan 0: \(time <= [^,]*\).*/\1/p; s/^proof-opt: plan 0: \(inconclusive: .*\)/\1/p' | head -1)
        b=$(best /dev/null ${bin[$v]} build $examples/$p.surface -o $out/b.$v --model $m)
        print "$p\t$m\t$v\t${a:-none}\t$b\t$cs\t$ks\t$xs"
      done
    done
  done
} | tee $here/ouro-build.tsv

typeset -A dead
[[ $tables == *" sessions "* ]] && {
  print "program\tsize\tmodel\tbudget\tversion\tkind\tbound\tmeasured\tselection_ns\tsession_s"
  for p in counter gcd sumlist; do
    for n in ${=sizes[$p]}; do
      i=$out/$p.$n.in
      for m in reference digits; do
        for budget in 4000000000 100000000000000000; do
          for v in 6f9d830 ouro; do
            k=$v.$p.$m.$budget
            if (( ${+dead[$k]} )); then print "$p\t$n\t$m\t$budget\t$v\tnone\tnone\tnone\tnone\tnone"; continue; fi
            run=(${bin[$v]} stream $out/$v/$m/$p.core --backend interpreter --model $m --max-time $budget --measure)
            o=$(timeout $limit $run < $i 2>&1); rc=$?
            if (( rc == 124 )); then
              dead[$k]=1; print "$p\t$n\t$m\t$budget\t$v\tnone\tnone\tnone\tnone\tnone"; continue
            fi
            c=$(print -r -- $o | sed -n 's/.*certified time <= \([0-9]*\).*/\1/p' | head -1)
            q=$(print -r -- $o | sed -n 's/^proof-opt: [0-9]* (time \([0-9]*\),.*/\1/p' | head -1)
            ms=$(print -r -- $o | sed -n 's/^measured: time \([0-9]*\).*/\1/p' | head -1)
            s=$(print -r -- $o | sed -n 's/^selection: \([0-9]*\) ns.*/\1/p' | head -1)
            if [[ -n $c ]]; then kind=certified; bd=$c; elif [[ -n $q ]]; then kind=predicted; bd=$q; else kind="rc=$rc"; bd=none; fi
            print "$p\t$n\t$m\t$budget\t$v\t$kind\t$bd\t${ms:-none}\t${s:-none}\t$(best $i $run)"
          done
        done
      done
    done
  done
} | tee $here/ouro.tsv
exit 0
