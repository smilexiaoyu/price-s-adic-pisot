#!/usr/bin/env python3
"""Offline release and receipt consistency check. This does not run Lean."""
from pathlib import Path
import hashlib,re,subprocess,sys,json
def digest(f):
    return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def check(ok,what):
    if not ok: raise SystemExit('Failed: '+what)
files=Path('SHA256SUMS').read_text().splitlines()
for line in files:
    expected,name=line.split('  ',1)
    check(digest(name)==expected,name)
print(len(files),'release files match the manifest')
src={f.as_posix():digest(f) for d in ['Price','Nonunit','CommonMatrix','PaperLib','Powers','Commute'] for f in Path(d).rglob('*.lean')}
base=Path('evidence/base.log').read_text()
extra=Path('evidence/audit.log').read_text()
parsed={}
for m,h in re.findall(r'^([\w.]+) ([a-f0-9]{64}) 0(?: |$)',base,re.M):
    parsed[m.replace('.','/')+'.lean']=h
check(len(parsed)==240 and base.strip().endswith('COMPLETE 240'),'base receipts')
for p,h in re.findall(r'^([\w/]+\.lean) ([a-f0-9]{64}) 0 *$',extra,re.M):
    parsed[p]=h
check(len(src)==261 and src==parsed,'compiled sources')
catalog={line.split('  ',1)[1]:line.split('  ',1)[0] for line in Path('evidence/PR5.sha256').read_text().splitlines()}
check(digest('evidence/PR5.sha256')=='d2b44134c2b59ed61a9995ccc40cf156779bb19cd3607b2a7097c6c208ab11c2','PR #5 release inventory')
check(all(digest(f)==h for f,h in catalog.items() if f.endswith('.lean') or f in ('lean-toolchain','lake-manifest.json','fresh.py','LICENSE')),'PR #5 sources')
check(sum(f.endswith('.lean') for f in catalog)==240,'PR #5 count')
print('All 261 local source hashes match their Lean build records')
roots=re.findall(r'^#print axioms (\S+)',Path('Commute/Audit.lean').read_text(),re.M)
audits=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",extra)
check(len(audits)==len(roots)==37 and set(roots)=={n for n,_ in audits},'roots')
for name,ax in audits:
    check({a.strip() for a in ax.split(',')}<={'propext','Classical.choice','Quot.sound'},name)
check('AXIOM AUDITS 37 PASS' in extra and 'COMPLETE 261 local Lean sources' in extra,'final build')
print('All 37 recorded audits use only the three standard axioms')
modules = {f.stem for f in Path('Commute').glob('*.lean')}
replay = Path('evidence/single.log').read_text()
check('COUNT 21 FAIL 0' in replay and all(
    'Commute.'+name+' 0 replaying Commute.'+name+'\n' in replay for name in modules),'module replay receipts')
check(Path('evidence/from-export.log').read_text().strip()=='Lean default kernel accepts the solution','default kernel on export')
independent = Path('evidence/nanoda.log').read_text()
requested = {'Twin.commuting_pair','Twin.finite_family','Twin.pair','Twin.Example.all_orders'}
config=json.loads(Path('nanoda.json').read_text())
check(set(config['pp_declars'])==requested and config['unpermitted_axiom_hard_error'] and
      set(config['permitted_axioms'])=={'propext','Classical.choice','Quot.sound'},'Nanoda configuration')
check('Checked 63146 declarations with no errors' in independent and
      all('theorem '+name in independent for name in requested),'external checker receipt')
lock=json.loads(Path('lake-manifest.json').read_text())['packages']
cache=Path('evidence/cache.log').read_text().splitlines()
check(len(lock)==9 and all(p['name']+' '+p['rev'] in cache for p in lock),'locked package receipts')
print('Kernel replay, independent checker and dependency receipts match')
actual=subprocess.check_output([sys.executable,'-B','regression/overlap.py'])
check(actual==Path('regression/overlap.txt').read_bytes(),'overlap reproduction')
print('Exact overlap certificate reproduced')
if '--all' in sys.argv[1:]:
    actual=subprocess.check_output([sys.executable,'-B','regression/all_orders.py'])
    check(actual==Path('regression/all_orders.txt').read_bytes(),'all rules')
    print('Exhaustive 3583-rule finite regression reproduced')
