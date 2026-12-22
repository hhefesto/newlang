#!/usr/bin/env zsh
# bench.zsh NEWLANG NL TELOMARE TLB [EXAMPLES] [REPS] [LIMIT] [TABLES]
#
# Optional, from the environment: NEWTEL, newtel's command
# (impl/bin/newtel on the branch newtel-laws), with NEWTEL_EXAMPLES, its
# impl/examples (counter.nt, gcd.nt, sumlist.nt), adds newtel's columns;
# a C compiler on PATH (newlang's `compile` links with it) adds newlang's
# native x86-64 executables.
#
# The same three programs (counter, gcd, sumlist) in newlang
# (EXAMPLES/*.surface, built once to .core) and in telomare-laws' language
# (*.tel beside this script), on inputs of growing size, one input a
# session. Writes the tables named in TABLES (default: all four) beside
# this script:
#
#   speed.tsv    a whole session's wall seconds, its start included, in
#                telomare (one core), newlang's interpreter, newlang's
#                arena (its default back end), newlang's native
#                executable (`newlang compile`), newtel, nl with the library
#                native (the digits model's step) and nl with nothing
#                native (the reference model's step); and whether those
#                that answered in time answered the same.
#   bounds.tsv   the step's bound in each: telomare-laws' T.time and
#                T.space (tlb), and the seconds and bytes its constants
#                promise (1e-7 s a step and 5 ms; 32 bytes a cell and
#                8 MB); newlang's bound under the reference and the
#                digits model, the seconds newlang and nl take to compute
#                it (`eval` of the built cost file on the step's
#                boundary), and the step's exact cost under the same
#                model (`nl measure`).
#   ahead.tsv    what telomare-laws' bound costs to know: the wall
#                seconds of `tlb ahead`, a whole process that reads the
#                program and the input and prints T.time and T.space of
#                the call without running it.
#   counted.tsv  counter-short.tel (the loop written `^ 13`): the bound
#                beside the counted run T.run (`tlb count`), which goes
#                through every round, and the seconds `telomare` takes.
#
# Seconds are the best of REPS (default 3), one run at a time (the times
# would disturb each other; nothing here runs side by side). A run that
# takes more than LIMIT seconds (default 60) is written `none`, and that
# runner is not tried on the program's larger sizes.
zmodload zsh/datetime
newlang=${1:A}; nl=${2:A}; telomare=${3:A}; tlb=${4:A}
here=${0:A:h}
examples=${5:-$here/../examples}; reps=${6:-3}; limit=${7:-60}
tables=" ${8:-speed bounds ahead counted} "
out=$(mktemp -d)

# best IN CMD...: the least wall seconds of REPS runs, each reading IN
# from its start, or `none`. (Redirecting the whole call instead gives the
# runs one stdin: a command that reads fd 0 reads it only in the first run,
# and the later runs see an empty input. That was so in the tables of
# 2026-12-17 for newlang's interpreter and arena; see README.md.)
best() {
  local in=$1; shift
  local b=1e9 s e i
  for i in {1..$reps}; do
    s=$EPOCHREALTIME; timeout $limit "$@" < $in > /dev/null 2>&1
    (( $? == 124 )) && { print none; return }
    e=$EPOCHREALTIME
    (( e - s < b )) && b=$(( e - s ))
  done
  printf '%.4f' $b
}
# a value, or `none` past the limit
val() { local v; v=$(timeout $limit "$@" 2> /dev/null) && print -r -- $v || print none }

fib() { local a=1 b=1 i t; for (( i = 2; i <= $1; i++ )); do t=$(( a + b )); a=$b; b=$t; done; print "($b, $a)" }
list() { local i s="[1000"; for (( i = 2; i <= $1; i++ )); do s+=", 1000"; done; print -r -- "$s]" }

typeset -A sizes
sizes=(counter "10 100 1000 10000 100000 1000000 10000000" gcd "10 15 20 25 30" sumlist "3 10 100 1000 10000")
input() {
  case $1 in
    counter) print $2 ;;
    gcd) fib $2 ;;
    sumlist) list $2 ;;
  esac
}
# what the size is, for a reader
what() {
  case $1 in
    counter) print "add $2 to 0" ;;
    gcd) print "gcd of Fibonacci numbers $(( $2 + 1 )) and $2: $(fib $2)" ;;
    sumlist) print "sum of $2 numbers, 1000 each" ;;
  esac
}

# once a runner has passed the limit on a program, it is not tried on the
# larger sizes: guard KEY best|val CMD... leaves the answer in REPLY
typeset -A dead
guard() {
  local k=$1; shift
  if (( ${+dead[$k]} )); then REPLY=none; return; fi
  REPLY=$("$@")
  [[ $REPLY == none ]] && dead[$k]=1
}
# the session's answers, or nothing past the limit
ans() { timeout $limit "$@" 2> /dev/null }

for m in reference digits; do
  mkdir -p $out/$m
  for p in counter gcd sumlist; do
    $newlang build $examples/$p.surface -o $out/$m --model $m > /dev/null 2>&1
    [[ $m == reference ]] && $newlang compile $examples/$p.surface -o $out/$p.exe > /dev/null 2>&1
    for n in ${=sizes[$p]}; do input $p $n > $out/$p.$n.in; done
  done
done

[[ $tables == *" speed "* ]] && {
  print "program\tsize\twhat\ttelomare_s\tnewlang_interpreter_s\tnewlang_arena_s\tnewlang_native_s\tnewtel_s\tnl_s\tnl_reference_s\tanswers"
  for p in counter gcd sumlist; do
    for n in ${=sizes[$p]}; do
      i=$out/$p.$n.in
      c=$out/reference/$p.core; k=$out/reference/$p.cost.core
      d=$out/digits/$p.core; e=$out/digits/$p.cost.core
      guard $p.tel best $i $telomare $here/$p.tel; t=$REPLY
      guard $p.int best $i $newlang stream $c --backend interpreter; h=$REPLY
      guard $p.arena best $i $newlang stream $c; r=$REPLY
      x=none; [[ -x $out/$p.exe ]] && { guard $p.exe best $i $out/$p.exe; x=$REPLY }
      w=none; [[ -n $NEWTEL ]] && { guard $p.nt best $i $NEWTEL $NEWTEL_EXAMPLES/$p.nt; w=$REPLY }
      guard $p.nl best /dev/null $nl run-plain digits $d $e 0 $i; b=$REPLY
      guard $p.nlref best /dev/null $nl run-plain reference $c $k 0 $i; f=$REPLY
      # the answers of those that answered in time, telomare's without its first 0
      all=()
      [[ $t == none ]] || all+=("$(ans $telomare $here/$p.tel < $i | sed 1d)")
      [[ $h == none ]] || all+=("$(ans $newlang stream $c --backend interpreter < $i)")
      [[ $r == none ]] || all+=("$(ans $newlang stream $c < $i)")
      [[ $x == none ]] || all+=("$(ans $out/$p.exe < $i)")
      [[ $w == none ]] || all+=("$(ans $NEWTEL $NEWTEL_EXAMPLES/$p.nt < $i)")
      [[ $b == none ]] || all+=("$(ans $nl run-plain digits $d $e 0 $i)")
      [[ $f == none ]] || all+=("$(ans $nl run-plain reference $c $k 0 $i)")
      same="same ($#all)"
      for a in $all; do [[ -n $a && $a == $all[1] ]] || same=DIFFER; done
      print "$p\t$n\t$(what $p $n)\t$t\t$h\t$r\t$x\t$w\t$b\t$f\t$same"
    done
  done
} | tee $here/speed.tsv

[[ $tables == *" bounds "* ]] && {
  print "program\tsize\ttel_input_cells\ttel_time\ttel_space\ttel_bound_ms\ttel_promised_s\ttel_promised_bytes\tmodel\tnewlang_bound\tnewlang_measured\tnewlang_bound_s\tnl_bound_s\tnewtel_bound\tnewtel_bound_session_s"
  for p in counter gcd sumlist; do
    for n in ${=sizes[$p]}; do
      i=$out/$p.$n.in
      # the second call's two lines: the one on (input, state)
      row=($(timeout $limit $tlb bound $here/$p.tel $i | sed -n '3,4p'))
      tel="$row[1]\t$row[2]\t$row[3]\t$row[5]\t$(( row[2] * 1e-7 + 0.005 ))\t$(( row[3] * 32 + 8388608 ))"
      # newtel's bound (steps, cells of its Spec.bend), printed before the
      # step by `newtel --bound`; the wall seconds are the whole session's,
      # the step's run included
      nt="none\tnone"
      [[ -n $NEWTEL ]] && {
        nb=$(timeout $limit $NEWTEL $NEWTEL_EXAMPLES/$p.nt --bound < $i | sed -n 's/^bound //p')
        nt="${nb:-none}\t$(best $i $NEWTEL $NEWTEL_EXAMPLES/$p.nt --bound)"
      }
      for m in reference digits; do
        x=$($nl boundary 0 "$(<$i)")
        guard $p.$m.h best /dev/null $newlang eval $out/$m/$p.cost.core $x; h=$REPLY
        guard $p.$m.b best /dev/null $nl eval $out/$m/$p.cost.core $x; b=$REPLY
        bd=none
        [[ $h == none ]] || bd=$(val $newlang eval $out/$m/$p.cost.core $x)
        [[ $b == none ]] || { bn=$(val $nl eval $out/$m/$p.cost.core $x); [[ $bd == none ]] && bd=$bn; [[ $bn == $bd ]] || bd="DIFFER $bd $bn" }
        guard $p.$m.ms val $nl measure $m $out/$m/$p.core 0 "$(<$i)"; ms=${REPLY%%$'\n'*}
        print "$p\t$n\t$tel\t$m\t$bd\t$ms\t$h\t$b\t$nt"
      done
    done
  done
} | tee $here/bounds.tsv

[[ $tables == *" ahead "* ]] && {
  print "program\tsize\ttel_input_cells\ttel_time\ttel_space\ttlb_ahead_s"
  for p in counter gcd sumlist; do
    for n in ${=sizes[$p]}; do
      i=$out/$p.$n.in
      row=($(timeout $limit $tlb ahead $here/$p.tel $i | sed -n '3p'))
      print "$p\t$n\t$row[1]\t$row[2]\t$row[3]\t$(best /dev/null $tlb ahead $here/$p.tel $i)"
    done
  done
} | tee $here/ahead.tsv

[[ $tables == *" counted "* ]] && {
  print "input\ttel_input_cells\ttel_time\ttel_space\tcounted_steps\tcounted_cells\ttelomare_s\tanswer"
  for n in 10 100 1000 8000; do
    i=$out/short.$n.in; print $n > $i
    row=($(timeout $limit $tlb count $here/counter-short.tel $i | sed -n '3,4p'))
    print "$n\t$row[1]\t$row[2]\t$row[3]\t$row[4]\t$row[5]\t$(best $i $telomare $here/counter-short.tel)\t$row[8]"
  done
} | tee $here/counted.tsv
