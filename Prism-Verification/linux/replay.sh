#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=2
unset LEAN_PATH
log=$PWD/evidence
test "$(cat "$log/export.exit")" = 0
cd -P exports
for name in full explicit examples; do
  if [[ -s $log/$name.exit ]]; then continue; fi
  sha256sum -c "$log/$name.sha256"
  date -u -Iseconds > "$log/$name.start"
  cat /sys/fs/cgroup/memory.events > "$log/$name.before"
  code=0
  lake check --paranoid --json --from-export="$PWD/$name.ndjson" > "$log/$name.stdout" 2>"$log/$name.stderr" || code=$?
  echo "$code" > "$log/$name.exit"
  date -u -Iseconds > "$log/$name.end"
  cat /sys/fs/cgroup/memory.events > "$log/$name.after"
  sha256sum -c "$log/$name.sha256"
  echo "$name result $code"
done
