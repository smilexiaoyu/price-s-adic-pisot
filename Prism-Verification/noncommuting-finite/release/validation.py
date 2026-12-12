#!/usr/bin/env python3
"""Source and recorded-build consistency checks; not a Lean proof checker."""
from pathlib import Path
import hashlib,re
DIRS=('CommonMatrix','PaperLib','Price','Nonunit','Powers','Commute','Moving','Higher')
ALLOWED={'propext','Classical.choice','Quot.sound'}
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def require(ok,message):
    if not ok:raise RuntimeError(message)
def sources():
    return {p.as_posix():sha(p) for d in DIRS for p in Path(d).rglob('*.lean')}
def preflight():
    p=Path('evidence/PR7.sha256')
    require(sha(p)=='c3dd3158c1eceda4d7d28c49442b7f38a1c76bebf4b03a8956c9a162c6e7438e','PR #7 manifest mismatch')
    catalog={n:h for h,n in (row.split('  ',1) for row in p.read_text().splitlines())}
    old={n for n in catalog if n.endswith('.lean')}
    require(len(old)==280,'Expected 280 pinned baseline Lean files')
    for n in old|{'lake-manifest.json','lean-toolchain','fresh.py','LICENSE'}:
        require(sha(n)==catalog[n],'Baseline file changed: '+n)
    files=sources()
    for f in files:
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool)\b',Path(f).read_text()),
                'Forbidden declaration/shortcut: '+f)
    require(Path('lean-toolchain').read_text().strip()=='leanprover/lean4:v4.36.0','Toolchain is not pinned to Lean 4.36.0')
    print('Pinned PR #7 baseline: 280 Lean sources and all four locked files match')
    print('Local Lean source scan:',len(files),'files, no prohibited token')
    return files
def build_receipt(log,out=None):
    files=preflight()
    text=Path(log).read_text()
    require('\x00' not in text,'Malformed build log')
    rows={m.replace('.','/')+'.lean':h for m,h in
          re.findall(r'^([\w.]+) ([a-f0-9]{64}) 0(?: |$)',text,re.M)}
    require(rows==files,'Source hashes do not match complete build')
    require(text.strip().endswith('COMPLETE '+str(len(files))),'Missing clean-build completion')
    require('version 4.36.0,' in text,'Wrong Lean version in build record')
    path_line=text.splitlines()[0]
    require(path_line.startswith('LEAN_PATH '),'Missing isolated search path')
    path_parts=path_line[len('LEAN_PATH '):].split(':')
    require(path_parts[0].endswith('/olean') and all('/packages/' in p for p in path_parts[1:]),
            'Unexpected project build cache in search path')
    if out is not None:
        require(Path(path_parts[0]).resolve()==Path(out).resolve(),'Wrong clean output path')
        for f in files:
            require((Path(out)/Path(f).with_suffix('.olean')).is_file(),'Missing object: '+f)
    roots=re.findall(r'^#print axioms (\S+)',Path('Higher/Audit.lean').read_text(),re.M)
    audits=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)
    seen=set()
    for n,ax in audits:
        vals={a.strip() for a in ax.split(',') if a.strip()}
        require(vals<=ALLOWED,'Unexpected axioms: '+n+' '+repr(vals))
        seen.add(n)
    require(set(roots)<=seen,'Incomplete main axiom audit')
    print('Clean source rebuild:',len(files),'matching source hashes')
    print('Main proof axiom audits:',len(roots),'PASS; only standard axioms')
    return dict(local_sources=len(files),main_axiom_audits=len(roots))

