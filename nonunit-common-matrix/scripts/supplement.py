#!/usr/bin/env python3
"""Build the direct statement, example, umbrella and second audit in the clean output tree."""
from pathlib import Path
import os, sys, shutil, hashlib, subprocess, json
root=Path.cwd().resolve()
out=Path(sys.argv[1]).resolve()
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576), b''): h.update(b)
 return h.hexdigest()
main=json.loads((out/'rebuild.json').read_text())
assert len(main['modules'])==228
for m in main['modules']:
 p=out/(m['module'].replace('.','/')+'.lean')
 assert m['sha256']==sha(p) and m['object']==sha(p.with_suffix('.olean'))
ext=[str(Path(x).resolve()) for x in os.environ['LEAN_PATH'].split(os.pathsep) if x and Path(x).is_dir() and not any((Path(x)/d).exists() for d in ('PaperLib','Nonunit','CommonMatrix','Price'))]
env={**os.environ,'LEAN_PATH':os.pathsep.join([str(out)]+ext),'LEAN_NUM_THREADS':'2'}
results=[]
for line in (root/'verification/extras.sha256').read_text().splitlines():
 v,p=line.split('  ',1)
 assert sha(root/p)==v
 shutil.copyfile(root/p,out/p)
 obj=Path(p).with_suffix('.olean')
 audit=p=='AuditAll.lean'
 opts=[] if audit else ['-o',str(obj)]
 with (out/('extras-axioms.log' if audit else 'logs/'+Path(p).stem+'.log')).open('w') as f:
  subprocess.run(['lean','-j2','-DwarningAsError=true',*opts,p],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
 results.append({'source':p,'sha256':v,'object':None if audit else sha(out/obj)})
 print('OK',p,flush=True)
(out/'supplement.json').write_text(json.dumps(dict(modules=results,log_sha256=sha(out/'extras-axioms.log')),indent=1)+'\n')
with (out/'extension.ndjson').open('wb') as f:
 subprocess.run(['leanexport','Nonunit','--','Nonunit.all_directives','Nonunit.Example.all_orders','Nonunit.Example.different','Nonunit.Example.determinant'],cwd=out,env=env,stdout=f,check=True)
v=sha(out/'extension.ndjson')
(out/'extension.sha256').write_text(v+'  extension.ndjson\n')
print('EXPORTED',v,flush=True)
