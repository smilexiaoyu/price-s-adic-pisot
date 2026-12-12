#!/usr/bin/env python3
"""Build only transitive project imports, with a fresh output and external caches."""
import os,sys,subprocess,pathlib,graphlib,concurrent.futures,re,time,hashlib
P=pathlib.Path
out=P(sys.argv[1]).resolve()
out.mkdir(exist_ok=False)
env=os.environ.copy()
paths=[str(out)]+[str(P(p).resolve()) for p in env['LEAN_PATH'].split(':') if p and '/packages/' in str(P(p).resolve())]
env['LEAN_PATH']=':'.join(paths)
print('LEAN_PATH',env['LEAN_PATH'],flush=True)
print(subprocess.check_output(['lean','--version'],text=True).strip(),flush=True)
def path(m):return P(*m.split('.')).with_suffix('.lean')
graph={}
def visit(m):
 if m in graph:return
 f=path(m)
 imports=re.findall(r'^\s*(?:(?:public|private|meta) +)*import +([\w.]+)',f.read_text(),re.M)
 graph[m]={i for i in imports if path(i).is_file()}
 for i in graph[m]:visit(i)
for m in sys.argv[2:]:visit(m)
print('PROJECT MODULES',len(graph),flush=True)
g=graphlib.TopologicalSorter(graph)
g.prepare()
def build(m):
 f=path(m); obj=out/f.with_suffix('.olean')
 obj.parent.mkdir(exist_ok=True,parents=True)
 r=subprocess.run(['lean','-j2','-DwarningAsError=true','-o',str(obj),str(f)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 print(m,hashlib.sha256(f.read_bytes()).hexdigest(),r.returncode,r.stdout,flush=True)
 if r.returncode:raise RuntimeError(m)
with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS','4'))) as ex:
 futures={}
 while g.is_active():
  for m in sorted(g.get_ready()):futures[ex.submit(build,m)]=m
  for f in concurrent.futures.wait(futures,return_when=concurrent.futures.FIRST_COMPLETED).done:
   f.result();g.done(futures.pop(f))
print('COMPLETE',len(graph),flush=True)
