#!/usr/bin/env python3
"""Offline release and receipt consistency check. This does not run Lean."""
from pathlib import Path
import hashlib,re,subprocess,sys
def digest(f):
    return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def check(ok,what):
    if not ok: raise SystemExit('Failed: '+what)
files=Path('SHA256SUMS').read_text().splitlines()
for line in files:
    expected,name=line.split('  ',1)
    check(digest(name)==expected,name)
print(len(files),'release files match the manifest')
src={f.as_posix():digest(f) for d in ['Price','Nonunit','CommonMatrix','PaperLib','Powers'] for f in Path(d).rglob('*.lean')}
base=Path('evidence/base.log').read_text()
extra=Path('evidence/audit.log').read_text()
parsed={}
for m,h in re.findall(r'^([\w.]+) ([a-f0-9]{64}) 0 *$',base,re.M):
    parsed[m.replace('.','/')+'.lean']=h
check(len(parsed)==229 and base.strip().endswith('COMPLETE 229'),'base receipts')
for p,h in re.findall(r'^([\w/]+\.lean) ([a-f0-9]{64}) 0 *$',extra,re.M):
    parsed[p]=h
check(len(src)==240 and src==parsed,'compiled sources')
print('All 240 local source hashes match their Lean build records')
roots=re.findall(r'^#print axioms (\S+)',Path('Powers/Audit.lean').read_text(),re.M)
audits=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",extra)
check(len(audits)==len(roots)==13 and set(roots)=={n for n,_ in audits},'roots')
for name,ax in audits:
    check({a.strip() for a in ax.split(',')}=={'propext','Classical.choice','Quot.sound'},name)
check('AXIOM AUDITS 13 PASS' in extra and 'COMPLETE 240 local Lean sources' in extra,'final build')
print('All 13 recorded audits have exactly the three standard axioms')
actual=subprocess.check_output([sys.executable,'regression/overlap.py'])
check(actual==Path('regression/overlap.txt').read_bytes(),'overlap reproduction')
print('Exact overlap certificate reproduced')
