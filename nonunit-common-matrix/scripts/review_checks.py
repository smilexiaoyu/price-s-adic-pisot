#!/usr/bin/env python3
"""Replay the independent statement's proof with the other five checks on a trusted local macOS build.
The separate con-leche --verified invocation is described in README.md.
Linux users with bwrap can instead use lake check --paranoid --from-export=... ."""
import json, os, sys, subprocess, tempfile, concurrent.futures, time
from pathlib import Path
p=Path(sys.argv[1]).resolve()
f=p/'review.ndjson'
assert f.is_file() and f.stat().st_size > 0
env={**os.environ,'LEAN_NUM_THREADS':'2','LEAN_ABORT_ON_PANIC':'1'}
config={'use_stdin':False,'export_file_path':str(f),'permitted_axioms':['propext','Classical.choice','Quot.sound'],'unpermitted_axiom_hard_error':True,'num_threads':2,'nat_extension':True,'string_extension':True}
def run(item):
 name,cmd=item
 print('START',name,time.strftime('%H:%M:%S UTC',time.gmtime()),flush=True)
 with (p/('review-'+name+'.log')).open('w') as out:
  code=subprocess.run(cmd,env=env,cwd=p,stdout=out,stderr=subprocess.STDOUT).returncode
 print('EXIT',name,code,time.strftime('%H:%M:%S UTC',time.gmtime()),flush=True)
 return code
if '--trusted-local-build' not in sys.argv: sys.exit('Use only on a trusted local build. Pass --trusted-local-build to confirm.')
with tempfile.NamedTemporaryFile(mode='w') as cfg:
 json.dump(config,cfg)
 cfg.flush()
 checks={'default':['lake','check','--json','--from-export='+str(f),'--inadvisably-no-sandbox'],
         'paranoid':['leanchecker-paranoid','--silent','--from-export',str(f)],
         'lean4lean':['lean4lean','--import',str(f)],
         'ron':['con-ron','--verified','--jobs=2',str(f)],
         'nanoda':['nanoda_bin',cfg.name]}
 with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
  codes=list(pool.map(run,checks.items()))
sys.exit(1 if any(codes) else 0)
