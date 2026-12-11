"""Recompile every imported local module in topological order using an empty output tree."""
from pathlib import Path
import re, os, sys, shutil, subprocess, concurrent.futures, hashlib
root=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True)
assert out!=root and not list(out.glob("**/*.olean")), "Choose a fresh output directory"
sources={p.stem:p for p in (root/'Price').glob('*.lean')}
(out/'Price').mkdir(exist_ok=True)
for rel in ['Price.lean','Audit.lean','lean-toolchain']:
    if (root/rel).exists(): shutil.copy2(root/rel,out/rel)
for p in sources.values(): shutil.copy2(p,out/'Price'/p.name)
env=dict(os.environ)
env["LEAN_PATH"]=os.pathsep.join([str(out)]+[str(Path(x).resolve()) for x in env['LEAN_PATH'].split(os.pathsep) if x and Path(x).resolve() not in {root,(root/'.lake/build/lib/lean').resolve()}])
def run(cmd,**kw):
    subprocess.run(cmd,check=True,cwd=out,env=env,**kw)
run(['lean','--version'])
def build(name):
    f=Path('Price')/(name+'.lean') if name!='Price' else Path('Price.lean')
    print('compiling',f,flush=True)
    run(['lean','-j1','-DwarningAsError=true','-o',str(f.with_suffix('.olean')),str(f)])
def deps(p): return set(re.findall(r'^import Price\.(\w+)',p.read_text(),re.M))
edges={n:deps(p) for n,p in sources.items()}
if len(sys.argv)>2 and sys.argv[2]=='--modules-only':
    seen=set(edges)
else:
    seen=set()
    def visit(n):
        if n not in seen:
            seen.add(n)
            for y in edges[n]: visit(y)
    for y in deps(out/'Price.lean'): visit(y)
    assert len(seen)==len(sources), (set(sources)-seen)
done=set()
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    while seen-done:
        ready=sorted(n for n in seen-done if edges[n]<=done)
        assert ready, seen-done
        list(pool.map(build,ready))
        done.update(ready)
print(len(done),'modules rebuilt',flush=True)
if len(sys.argv)>2 and sys.argv[2]=='--modules-only': sys.exit()
build('Price')
with open(out/'audit.txt','w') as f: run(['lean','-j1','-DwarningAsError=true','Audit.lean'],stdout=f)
names=[q.split()[2] for q in (out/'Audit.lean').read_text().splitlines() if q.startswith('#print axioms ')]
assert len(set(names))==len(names) and 'sorry' not in (out/'audit.txt').read_text()
with open(out/'fresh.ndjson','wb') as f: run(['leanexport','Price','--',*names],stdout=f)
for p in [out/'fresh.ndjson',root/'proof.ndjson']:
    if p.exists(): print(hashlib.sha256(p.read_bytes()).hexdigest(),p)
if (root/'proof.ndjson').exists(): run(['cmp','fresh.ndjson',str(root/'proof.ndjson')])
print('COMPLETE',flush=True)
