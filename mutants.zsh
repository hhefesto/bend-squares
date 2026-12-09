#!/usr/bin/env zsh
# mutants.zsh [NAME...]: every mutant of mutants.txt (or those named), each
# in its own copy of the tree, all at once on every core. A mutant is a
# wrong variant of a law: a false statement, a definition with a bug, or a
# lemma with a hypothesis it needs made vacuous (`H: Empty -> T`, which
# anything inhabits). The checker must refuse each: bend prints SOME
# PROOFS FAIL with an error of its own checker (an out-of-scope message of
# the kernel would not count, so the mutants are checked with
# --check-only). A line each; exits 0 only when every mutant is refused.
#
# mutants.txt, a line a mutant, fields between |||:
#   sub|||NAME|||FILE|||CHECK|||OLD|||NEW|||WHY    OLD, found once in FILE,
#                                                  becomes NEW
#   drop|||NAME|||FILE|||CHECK|||DEF|||PARAM|||WHY  on def DEF's line,
#                                                  ", PARAM: T" becomes
#                                                  ", PARAM: Empty -> T"
# then `bend CHECK --check-only` in the copy. BEND, WRAP, T, P as in
# check.zsh.
emulate -L zsh
set -u
here=${0:A:h}
if [[ ${1:-} == --one ]]; then
  f=("${(@s:|||:)2}")
  kind=$f[1] name=$f[2] file=$f[3] check=$f[4] a=$f[5] b=$f[6]
  d=$(mktemp -d)
  (cd $here && tar cf - --exclude=./.git --exclude=./scratch --exclude=./result .) | (cd $d && tar xf -)
  content=$(<$d/$file)
  if [[ $kind == sub ]]; then
    if [[ $content != *"$a"* ]]; then print -r -- "$name: NOT APPLIED (not found)"; rm -rf $d; exit 0; fi
    rest=${content/$a/}
    if [[ $rest == *"$a"* ]]; then print -r -- "$name: NOT APPLIED (found more than once)"; rm -rf $d; exit 0; fi
    new=${content/$a/$b}
  else
    lines=("${(@f)content}")
    i=${lines[(i)def $a\(*]}
    if (( i > $#lines )) || [[ $lines[i] != *", $b: "* ]]; then print -r -- "$name: NOT APPLIED (no def $a with $b)"; rm -rf $d; exit 0; fi
    lines[i]=${lines[i]/, $b: /, $b: Empty -> }
    new=${(F)lines}
  fi
  print -r -- $new > $d/$file
  out=$(cd $d && ${=WRAP:-} timeout ${T:-900} ${=BEND:-bend} $check --check-only 2>&1)
  loc=${${(M)${(f)out}:#Location:*}[1]:-}
  if [[ ${${(f)out}[1]:-} == "SOME PROOFS FAIL" && $out != *"out of scope"* ]]; then
    print -r -- "$name: refused (${loc:-no location})"
  else
    print -r -- "$name: NOT REFUSED (${${(f)out}[1]:-no output})"
  fi
  rm -rf $d
  exit 0
fi
all=("${(@f)$(grep -v -e '^#' -e '^$' $here/mutants.txt)}")
if (( $# )); then
  sel=(); for l in $all; do (( ${@[(Ie)${${(s:|||:)l}[2]}]} )) && sel+=($l); done; all=($sel)
fi
log=$(mktemp)
print -rl -- $all | xargs -d '\n' -P ${P:-$(nproc)} -I{} zsh $0 --one {} | tee $log
n=$(grep -c ': refused (' $log)
print "$n of ${#all} mutants refused"
rm -f $log
(( n == ${#all} ))
