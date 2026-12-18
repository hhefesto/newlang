#!/usr/bin/env zsh
# Measures the rows of the README's table: the numbers of impl/MEASURED.md.
# A thin shim: it only runs impl/bin/judge and impl/bin/newtel, and reads
# a clock.
#
#   impl/measure.sh rows   one line a row: answers, bound, walls, memory
#   impl/measure.sh cost   one line a row: the counted run (slow on the
#                          last three rows: up to a minute each)
#   impl/measure.sh session   M8: the three examples, as sessions
#   impl/measure.sh laws      M9: the laws accepted and refused
#
# Wall time is the whole process, the best of ten, in ms. Memory is GNU
# time's %M, in kB.
zmodload zsh/datetime
here=$(cd "$(dirname "$0")" && pwd)
J=$here/bin/judge
T=/run/current-system/sw/bin/time
chain=(counter:10 counter:100 counter:1000 counter:10000 counter:100000 counter:1000000 counter:10000000 gcd:10 gcd:15 gcd:20 gcd:25 gcd:30 gcdmod:10 gcdmod:15 gcdmod:20 gcdmod:25 gcdmod:30 sumlist:3 sumlist:10 sumlist:100 sumlist:1000 sumlist:10000 loop:20000000)
split=(maptree:12:10000 sumrange:12:10000)

# wall CMD...: the best of ten, in ms
wall() {
  local best=999999 i t0 t1 d
  for i in 1 2 3 4 5 6 7 8 9 10; do
    t0=$EPOCHREALTIME
    timeout 120 "$@" > /dev/null 2>&1
    t1=$EPOCHREALTIME
    (( d = (t1 - t0) * 1000 ))
    (( d < best )) && best=$d
  done
  printf '%.2f' $best
}

# rss CMD...: the peak resident memory, in kB
rss() {
  timeout 120 $T -f %M "$@" 2>&1 > /dev/null | tail -n 1
}

# said CMD...: the two lines the judge prints, on one
said() {
  timeout 120 "$@" 2>&1 | tr '\n' ' '
}

case $1 in
  rows)
    for row in $chain $split; do
      a=(${(s.:.)row})
      echo "row $a"
      echo "  one(1):    $(said $J one $a +RTS --threads 1)"
      echo "  many(16):  $(said $J many $a +RTS --threads 16)"
      echo "  bound(1):  $(said $J bound $a +RTS --threads 1)"
      echo "  wall one(1) $(wall $J one $a +RTS --threads 1)  many(16) $(wall $J many $a +RTS --threads 16)  many(1) $(wall $J many $a +RTS --threads 1)  bound(1) $(wall $J bound $a +RTS --threads 1)"
      echo "  rss one(1) $(rss $J one $a +RTS --threads 1)  many(16) $(rss $J many $a +RTS --threads 16)"
    done
    ;;
  cost)
    for row in $chain $split; do
      a=(${(s.:.)row})
      echo "row $a: $(said $J cost $a +RTS --threads 1)"
    done
    ;;
  session)
    # M8: the three examples on the README's lines, against its lines out
    N=$here/bin/newtel
    E=$here/examples
    for p in counter gcd sumlist; do
      for th in 1 16; do
        if timeout 60 $N $E/$p.nt +RTS --threads $th < $E/lines/$p.in | cmp -s - $E/lines/$p.out; then
          echo "$p, $th threads: the lines out are the README's"
        else
          echo "$p, $th threads: DIFFERENT lines out"
        fi
      done
      if timeout 60 $N $E/$p.nt --bound < $E/lines/$p.in | grep -v '^bound ' | cmp -s - $E/lines/$p.out; then
        echo "$p, --bound: the same lines, and $(timeout 60 $N $E/$p.nt --bound < $E/lines/$p.in | grep -c '^bound ') bounds for $(wc -l < $E/lines/$p.in) lines"
      else
        echo "$p, --bound: DIFFERENT lines out"
      fi
      echo "  bounds: $(timeout 60 $N $E/$p.nt --bound < $E/lines/$p.in | grep '^bound ' | sed 's/^bound //' | tr '\n' ';')"
      echo "  wall, whole session: $(wall $N $E/$p.nt < $E/lines/$p.in) ms"
    done
    ;;
  laws)
    # M9: the laws accepted, and the laws refused
    N=$here/bin/newtel
    E=$here/examples
    for f in $E/laws.nt $E/refused/*.nt; do
      out=$(timeout 60 $N $f --check 2>&1)
      st=$?
      echo "$(basename $f): status $st: $out"
    done
    ;;
  *)
    echo "usage: impl/measure.sh rows|cost|session|laws"
    ;;
esac
