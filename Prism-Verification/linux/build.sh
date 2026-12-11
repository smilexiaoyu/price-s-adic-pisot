#!/usr/bin/env bash
# Run from a new directory with src/, deps/, dag, evidence/ and lean on PATH.
set -euo pipefail
umask 077
export LC_ALL=C.UTF-8
r=$PWD
out=$r/objects
log=$r/evidence
mkdir "$out" "$r/logs"
exec > "$log/build.log" 2>&1
trap 'code=$?; printf "%d\n" "$code" > "$log/build.exit"; date -u -Iseconds' EXIT
date -u -Iseconds
uname -smr
cat /etc/os-release
lean --version
lake --version
bwrap --version
sha256sum "$(command -v lean)" "$(command -v lake)" "$(command -v leanexport)" "$(command -v bwrap)"
cd "$r/src"
echo "bb4eae9cae3e2f299ea3fb9eb9d2d65d32f083232d8bf9842675eb2fad5e075a  SHA256SUMS" | sha256sum -c -
sha256sum --quiet -c SHA256SUMS
test ! -e .lake
test -z "$(find . -name '*.olean' -o -name '*.ir' -o -type l)"
test "$(find . -name '*.lean'|wc -l)" = 265
for part in Adic CommonMatrix Price PaperLib Nonunit Audit AuditFull AuditExamples; do
  test ! -e "$r/deps/$part"
  test ! -e "$r/deps/$part.olean"
done
echo "Inputs verified. Initially empty output directory. No project olean or IR."
export LEAN_PATH="$out:$r/deps:$r/core"
export LEAN_NUM_THREADS=2
echo "LEAN_PATH=$LEAN_PATH"
declare -A state pending deps
declare -a modules
while read -r m imports; do
  modules+=("$m")
  state[$m]=queued
  deps[$m]=$imports
done < "$r/dag"
test "${#modules[@]}" = 265
active=0
complete=0
cap=${JOBS:-3}
while ((complete<265)); do
 for m in "${modules[@]}"; do
   ((active<cap)) || break
   [[ ${state[$m]} = queued ]] || continue
   for k in ${deps[$m]}; do
      [[ ${state[$k]} = done ]] || continue 2
   done
   state[$m]=running
   mkdir -p "$(dirname "$out/$m")" "$(dirname "$r/logs/$m")"
   opts=()
   case "$m" in Adic|Adic/*|Audit*) opts=(-DwarningAsError=true);; esac
   lean -j2 "${opts[@]}" -o "$out/$m.olean" "$m.lean" >"$r/logs/$m.log" 2>&1 &
   pending[$!]=$m
   active=$((active+1))
 done
 ((active>0)) || exit 11
 code=0
 wait -n -p pid || code=$?
 m=${pending[$pid]}
 unset 'pending[$pid]'
 if ((code)) || [[ ! -s "$out/$m.olean" ]]; then
    echo "FAIL $m $code"; tail -40 "$r/logs/$m.log"; wait; exit 12
 fi
 state[$m]=done
 complete=$((complete+1))
 active=$((active-1))
 echo "OK $complete $SECONDS $m"
done
sha256sum --quiet -c SHA256SUMS
for pair in Audit:axioms AuditFull:full-axioms AuditExamples:examples-axioms; do
  f=${pair%:*}
  ref=${pair#*:}.log
  sha256sum "$r/logs/$f.log" "verification/$ref"
  cmp "$r/logs/$f.log" "verification/$ref"
  echo "MATCH $ref"
  grep 'depends on axioms' "$r/logs/$f.log"
done
cd "$out"
find . -name '*.olean' -print0 | sort -z | xargs -0 sha256sum >"$log/objects.sha256"
test "$(wc -l < "$log/objects.sha256")" = 265
echo "BUILD PASS seconds=$SECONDS"
