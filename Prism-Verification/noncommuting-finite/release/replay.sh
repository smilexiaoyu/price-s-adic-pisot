#!/usr/bin/env bash
# Input is a finished verify.py output directory.
set -eu
out=$(cd "$1" && pwd)
test -f "$out/Higher/Audit.olean"
bindir=$(lean --print-prefix)/bin
export PATH="$bindir:$PATH"
export LEAN_PATH="$(python3 -c 'import sys,os,pathlib;print(":".join([sys.argv[1]]+[str(pathlib.Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(":") if p and "/packages/" in str(pathlib.Path(p).resolve())]))' "$out")"
export LEAN_NUM_THREADS=2
ulimit -s 65520 2>/dev/null || true
case "${2:-external}" in
  modules)
    # Run one isolated process per module, avoiding concurrent module loads
    # inside one Lean process. The number of processes is controlled separately.
    python3 - <<'PY'
from pathlib import Path
import os, subprocess, concurrent.futures
def replay(p):
    n = "Higher." + p.stem
    r = subprocess.run(["leanchecker","--verbose",n],text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(n,r.returncode,r.stdout.strip(),flush=True)
    return r.returncode
with concurrent.futures.ThreadPoolExecutor(int(os.getenv("JOBS", "2"))) as ex:
    rr = list(ex.map(replay,sorted(Path("Higher").glob("*.lean"))))
print('COUNT',len(rr),'FAIL',sum(bool(x) for x in rr),flush=True)
if any(rr) or len(rr)!=len(list(Path('Higher').glob('*.lean'))):
    raise SystemExit(1)
PY
    ;;
  external)
    work="${3:-../sadic-export}"
    mkdir "$work"
    cp nanoda.json "$work/"
    "$bindir/leanexport" Higher.Audit -- Sadic.finite_alphabet Sadic.finite_family Sadic.Example.all_orders Sadic.binary_finite_family Sadic.uniform > "$work/sadic.ndjson"
    python3 export_roots.py "$work/sadic.ndjson" > "$work/roots.json"
    cd "$work"
    wc -lc sadic.ndjson
    python3 -c 'import hashlib; print(hashlib.sha256(open("sadic.ndjson","rb").read()).hexdigest())'
    "$bindir/leanchecker" --from-export sadic.ndjson
    "$bindir/nanoda_bin" nanoda.json
    ;;
  *) echo 'Expected modules or external' >&2; exit 1 ;;
esac

