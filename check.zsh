#!/usr/bin/env zsh
# check.zsh [FILE.bend...]: `bend FILE --verdict` on every module and every
# example's PROOF.bend at once, a process each on every core (they are
# independent: each file is checked with what it imports). A line each;
# exits 0 only when every one says ALL PROOFS CHECK.
#   BEND  the bend to run (default: bend on PATH)
#   WRAP  a command each run goes through (e.g. a systemd scope with a
#         memory cap: `systemd-run --user --scope -q --slice=S --`)
#   T     seconds a run may take (default 900)
#   P     runs at once (default: the cores)
#   MODE  --verdict (default) or --check-only
emulate -L zsh
set -u
here=${0:A:h}
if [[ ${1:-} == --one ]]; then
  f=$2; s=$SECONDS
  out=$(cd $here && ${=WRAP:-} timeout ${T:-900} ${=BEND:-bend} $f ${MODE:---verdict} 2>&1)
  lines=("${(@f)out}")
  print -r -- "$f: ${lines[1]:-no output} ($(( SECONDS - s )) s)"
  exit 0
fi
if (( $# )); then files=($@); else files=(Order.bend Square.bend Functor.bend Back.bend Galois.bend Adj.bend Equiv.bend Free.bend
  Rel.bend RSquare.bend RAdj.bend Fuel.bend RNat.bend
  examples/cata/Core.bend examples/cata/Facts.bend examples/cata/Lang.bend examples/cata/PROOF.bend
  examples/cata/rec/Loop.bend examples/cata/rec/Lang.bend examples/cata/rec/PROOF.bend
  examples/ana/Kern.bend examples/ana/PROOF.bend
  examples/bendbis/Prog.bend examples/bendbis/PROOF.bend
  examples/stack/Stack.bend examples/stack/PROOF.bend); fi
log=$(mktemp)
print -l -- $files | xargs -P ${P:-$(nproc)} -I{} zsh $0 --one {} | tee $log
n=$(grep -c ': ALL PROOFS CHECK' $log)
print "$n of ${#files} files: ALL PROOFS CHECK (${MODE:---verdict})"
rm -f $log
(( n == ${#files} ))
