#!/usr/bin/env python3
"""Run six local kernel checks on our own export using the pinned Lean binaries.
Use the sandboxed Lake recipe in README.md for other projects or untrusted data.
"""
from pathlib import Path
import json, os, subprocess, tempfile, time, concurrent.futures, sys
p = Path.cwd()
f = p / 'full.ndjson'
if sys.argv[1:] != ['--local-built-export']:
    raise SystemExit('For the output of full.sh on this machine only. See README.md.')
assert f.is_file() and f.stat().st_size > 0
env = {**os.environ, 'LEAN_NUM_THREADS': '2', 'LEAN_ABORT_ON_PANIC': '1'}
config = dict(use_stdin=False, export_file_path=str(f),
              permitted_axioms=['propext', 'Classical.choice', 'Quot.sound'],
              unpermitted_axiom_hard_error=True, num_threads=2, nat_extension=True,
              string_extension=True)
def run(item):
    name, cmd = item
    start = time.monotonic()
    with (p / ('full-' + name + '.log')).open('w') as out:
        code = subprocess.run(cmd, env=env, cwd=p, stdout=out, stderr=subprocess.STDOUT).returncode
    result = dict(name=name,exit=code,seconds=round(time.monotonic()-start,2))
    print(json.dumps(result),flush=True)
    return result
with tempfile.NamedTemporaryFile(mode='w') as cfg:
    json.dump(config,cfg)
    cfg.flush()
    checks = {
        'paranoid':['leanchecker-paranoid','--silent','--from-export',str(f)],
        'lean4lean':['lean4lean','--import',str(f)],
        'default':['lake','check','--json','--from-export='+str(f),'--inadvisably-no-sandbox'],
        'leche':['con-leche','--verified','--jobs=2',str(f)],
        'ron':['con-ron','--verified','--jobs=2',str(f)],
        'nanoda':['nanoda_bin',cfg.name]
    }
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(run,checks.items()))
sys.exit(1 if any(r['exit'] for r in results) else 0)
