#!/usr/bin/env python3
"""Recompile the locked Lean sources in an empty directory using Mathlib as the sole external build."""
from pathlib import Path
import os, json, hashlib, sys, subprocess, time, shutil, re, graphlib, concurrent.futures as cf
root=Path.cwd().resolve()
out=Path(sys.argv[1]).resolve()
jobs=int(sys.argv[2]) if len(sys.argv)>2 else 2
jobs=max(1,jobs)
def sha(p):
 return hashlib.sha256(p.read_bytes()).hexdigest()
def key(p):
 return p[:-5].replace('/','.')
def lean(m):
 return Path(m.replace('.','/')+'.lean')
source={}
for group in ['base','new','native']:
 for l in (root/'verification'/f'{group}.sha256').read_text().splitlines():
  v,p=l.split('  ',1)
  assert sha(root/p)==v, p
  source[key(p)]=v
out.mkdir(exist_ok=False,parents=True)
(out/'logs').mkdir()
for p in [lean(m) for m in source]+[Path('Audit.lean'),Path('lean-toolchain')]:
 (out/p).parent.mkdir(exist_ok=True,parents=True)
 shutil.copyfile(root/p,out/p)
ext=[str(Path(x).resolve()) for x in os.environ['LEAN_PATH'].split(os.pathsep) if x and Path(x).is_dir() and not any((Path(x)/d).exists() for d in ('PaperLib','Nonunit','CommonMatrix','Price'))]
env={**os.environ,'LEAN_PATH':os.pathsep.join([str(out)]+ext),'LEAN_NUM_THREADS':'2'}
version=subprocess.check_output(['lean','--version'],env=env,cwd=out,text=True).strip()
print(version,flush=True)
assert '4.36.0' in version
dag=graphlib.TopologicalSorter()
for m in source:
 deps=re.findall(r'^(?:public )?(?:meta )?import\s+(?:all )?([A-Za-z0-9_.]+)',(out/lean(m)).read_text(),re.M)
 assert all(d in source or d.startswith('Mathlib.') for d in deps), (m,deps)
 dag.add(m,*(d for d in deps if d in source))
dag.prepare()
def build(m):
 p=lean(m)
 obj=p.with_suffix('.olean')
 opts=['lean','-j2','-DwarningAsError=true','-o',str(obj),str(p)]
 log=out/'logs'/(m+'.log')
 with log.open('w') as f:
  code=subprocess.run(opts,cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
 if code:
  print('FAILED',m,code,log.read_text()[:3000],flush=True)
  raise RuntimeError(m)
 return {'module':m,'sha256':sha(out/p),'object':sha(out/obj)}
results=[]
waiting={}
with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
 while dag.is_active():
  for m in dag.get_ready():waiting[pool.submit(build,m)]=m
  for fut in cf.wait(waiting,return_when=cf.FIRST_COMPLETED).done:
   m=waiting.pop(fut);results.append(fut.result());dag.done(m)
   print(len(results),m,flush=True)
with (out/'axioms.log').open('w') as f:
 subprocess.run(['lean','-j2','-DwarningAsError=true','Audit.lean'],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
assert len(results)==len(source)
(out/'rebuild.json').write_text(json.dumps(dict(lean=version,modules=results,audit_sha256=sha(out/'Audit.lean'),log_sha256=sha(out/'axioms.log')),indent=1)+'\n')
print('ALL_REBUILT',len(results),flush=True)
with (out/'proof.ndjson').open('wb') as f:
 subprocess.run(['leanexport','Nonunit.Complete','--','Nonunit.pureDiscreteConjecture','Nonunit.nonsingular'],cwd=out,env=env,stdout=f,check=True)
h=hashlib.sha256()
with (out/'proof.ndjson').open('rb') as f:
 for b in iter(lambda:f.read(1048576),b''):h.update(b)
(out/'export.sha256').write_text(h.hexdigest()+'  proof.ndjson\n')
print('EXPORTED',h.hexdigest(),flush=True)

