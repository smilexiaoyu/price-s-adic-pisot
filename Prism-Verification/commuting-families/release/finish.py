#!/usr/bin/env python3
"""Second phase. Verify all phase-one source hashes and compile the remaining files."""
import os, re, sys, subprocess, hashlib
from pathlib import Path as P

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

out = P(sys.argv[1]).resolve()
base = P(sys.argv[2]).read_text().splitlines()
if base[-1] != 'COMPLETE 240':
    raise RuntimeError('Incomplete first phase')
env = os.environ.copy()
external = [str(P(p).resolve()) for p in env['LEAN_PATH'].split(':')
            if p and '/packages/' in str(P(p).resolve())]
env['LEAN_PATH'] = ':'.join([str(out)] + external)
if base[0] != 'LEAN_PATH ' + env['LEAN_PATH']:
    raise RuntimeError('The two phases must use the same isolated search path')
version = subprocess.check_output(['lean','--version'],text=True).strip()
if base[1] != version or 'version 4.36.0,' not in version:
    raise RuntimeError('Expected Lean 4.36.0')
files = sorted(f for d in ('CommonMatrix','PaperLib','Price','Nonunit','Powers','Commute')
               for f in P(d).rglob('*.lean'))
for p in files:
    if re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool)\b',p.read_text()):
        raise RuntimeError('Forbidden declaration or proof shortcut in '+str(p))
expected = {name:digest for digest,name in (row.split('  ',1) for row in P('evidence/PR5.sha256').read_text().splitlines())}
pinned = {name for name in expected if name.endswith('.lean')}
if len(pinned)!=240:
    raise RuntimeError('Wrong size of baseline inventory')
for filename in sorted(pinned | {'lake-manifest.json','lean-toolchain','fresh.py','LICENSE'}):
    if sha(P(filename))!=expected[filename]:
        raise RuntimeError('PR #5 mismatch: '+filename)
print('PR #5 sources, lockfile, toolchain, fresh.py and license match',flush=True)
print(version,flush=True)
print('Checked source scan',len(files),flush=True)
old = set()
for row in base[3:-1]:
    if not re.match(r'^[\w.]+ [a-f0-9]{64} 0( |$)',row):
        continue
    name, digest, code = row.split()[:3]
    f = P(*name.split('.')).with_suffix('.lean')
    if code != '0' or sha(f) != digest or not (out/f.with_suffix('.olean')).is_file():
        raise RuntimeError('Inconsistent first phase '+name)
    old.add(f)
if len(old) != 240:
    raise RuntimeError('Missing local modules')
print('Phase one checked',len(old),flush=True)
targets = [P('Commute')/(n+'.lean') for n in
    ('Products Language Perron Mixed Rates RatePisot Block Decay Balance Estimate Frame '
     'Returns Uniform Placement Scale Gaps Main Example Centralizer Negative Audit').split()]
if old.intersection(targets) or old.union(targets) != set(files):
    raise RuntimeError('The file list changed')
if (out/'Commute').exists():
    raise RuntimeError('Expected a clean project output directory')
(out/'Commute').mkdir()
for src in targets:
    obj = out/src.with_suffix('.olean')
    if obj.exists():
        raise RuntimeError('Existing object: '+str(obj))
    cmd = ['lean','-j2','-DwarningAsError=true','-o',str(obj),str(src)]
    run = subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(src,sha(src),run.returncode,flush=True)
    if run.stdout:
        print(run.stdout,end='',flush=True)
    run.check_returncode()
roots = re.findall(r'^#print axioms (\S+)',targets[-1].read_text(),re.M)
rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",run.stdout)
if len(roots) != 37 or len(rows) != len(roots) or {n for n,_ in rows} != set(roots):
    raise RuntimeError('Incomplete axiom audit')
for n,ax in rows:
    if not set(a.strip() for a in ax.split(',')) <= {'propext','Classical.choice','Quot.sound'}:
        raise RuntimeError('Unexpected axioms of '+n)
print('AXIOM AUDITS',len(roots),'PASS')
print('COMPLETE',len(files),'local Lean sources')
