#!/usr/bin/env python3
"""Compile an independent statement against Mathlib, then check the proof against the rebuilt modules."""
from pathlib import Path
import os, sys, shutil, hashlib, subprocess
root=Path.cwd().resolve()
out=Path(sys.argv[1]).resolve()
ext=[str(Path(x).resolve()) for x in os.environ['LEAN_PATH'].split(os.pathsep) if x and Path(x).is_dir() and not any((Path(x)/d).exists() for d in ('PaperLib','Nonunit','CommonMatrix','Price','Review'))]
env={**os.environ,'LEAN_PATH':os.pathsep.join(ext),'LEAN_NUM_THREADS':'2'}
assert (out/'Nonunit/Directive.olean').is_file()
(out/'Review').mkdir(exist_ok=True)
for p in ['Review/Statement.lean','Review/Proof.lean','ReviewAudit.lean']:
 shutil.copyfile(root/p,out/p)
 audit=p=='ReviewAudit.lean'
 opts=[] if audit else ['-o',str(Path(p).with_suffix('.olean'))]
 with (out/('review-axioms.log' if audit else 'logs/'+p.replace('/','.report.').replace('.lean','.log'))).open('w') as f:
  subprocess.run(['lean','-j2','-DwarningAsError=true',*opts,p],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
 print('OK',p,hashlib.sha256((out/p).read_bytes()).hexdigest(),flush=True)
 env['LEAN_PATH']=os.pathsep.join([str(out)]+ext)
with (out/'review.ndjson').open('wb') as f:
 subprocess.run(['leanexport','Review.Proof','--','Review.verified'],cwd=out,env=env,stdout=f,check=True)
h=hashlib.sha256()
with (out/'review.ndjson').open('rb') as f:
 for b in iter(lambda:f.read(1048576),b''):h.update(b)
(out/'review.sha256').write_text(h.hexdigest()+'  review.ndjson\n')
print('EXPORTED',h.hexdigest(),flush=True)
