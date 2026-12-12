#!/usr/bin/env python3
"""Offline package and receipt consistency. Executes exact regression, not Lean."""
from pathlib import Path as P
import hashlib,re,subprocess,sys,json
def digest(p):
    return hashlib.sha256(P(p).read_bytes()).hexdigest()
def require(ok,msg):
    if not ok:
        raise SystemExit('FAILED '+msg)
for row in P('SHA256SUMS').read_text().splitlines():
    h,p=row.split('  ',1)
    require(digest(p)==h,p)
print('Release files match SHA256SUMS')
for filename,expected,size in (
    ('PR5.sha256','d2b44134c2b59ed61a9995ccc40cf156779bb19cd3607b2a7097c6c208ab11c2',240),
    ('Twin.sha256','91b5925328e110af2997adda5f5324b78c86a1fef44d5a9269014c1fae360a47',261)):
    p=P('evidence')/filename
    require(digest(p)==expected,filename)
    catalog={n:h for h,n in (r.split('  ',1) for r in p.read_text().splitlines())}
    require(sum(n.endswith('.lean') for n in catalog)==size,filename+' count')
    for n,h in catalog.items():
        if n.endswith('.lean') or n in ('lake-manifest.json','lean-toolchain','LICENSE','fresh.py'):
            require(digest(n)==h,filename+' '+n)
print('All 261 existing sources and locked dependencies are unchanged')
src={p.as_posix():digest(p) for d in ('Price','Nonunit','CommonMatrix','PaperLib','Powers','Commute','Moving')
     for p in P(d).rglob('*.lean')}
base=P('evidence/base.log').read_text()
extra=P('evidence/audit.log').read_text()
parsed={m.replace('.','/')+'.lean':h for m,h in re.findall(r'^([\w.]+) ([a-f0-9]{64}) 0(?: |$)',base,re.M)}
require(len(parsed)==261 and base.strip().endswith('COMPLETE 261'),'phase one')
parsed.update({m:h for m,h in re.findall(r'^([\w/]+\.lean) ([a-f0-9]{64}) 0 *$',extra,re.M)})
require(len(src)==280 and parsed==src,'compiled sources')
require('version 4.36.0,' in base and 'COMPLETE 280 local Lean sources' in extra,'Lean version and completion')
print('All 280 source hashes match their actual clean build records')
roots=re.findall(r'^#print axioms (\S+)',P('Moving/Audit.lean').read_text(),re.M)
audits=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",extra)
allowed={'propext','Classical.choice','Quot.sound'}
require(len(roots)==len(audits)==35 and set(roots)=={n for n,_ in audits},'audit roots')
for n,ax in audits:
    require({a.strip() for a in ax.split(',')}<=allowed,n)
require('AXIOM AUDITS 35 PASS' in extra,'axiom completion')
print('All 35 recorded audits use only the three standard axioms')
mods={p.stem for p in P('Moving').glob('*.lean')}
sing=P('evidence/single.log').read_text()
require(len(mods)==19 and 'COUNT 19 FAIL 0' in sing and all(
    'Moving.'+n+' 0 replaying Moving.'+n+'\n' in sing for n in mods),'module replays')
ex=P('evidence/external.log').read_text()
require('Lean default kernel accepts the solution' in ex,'default kernel export replay')
wanted={'Drift.pair','Drift.finite_family','Drift.Example.all_orders','Drift.uniform'}
cfg=json.loads(P('nanoda.json').read_text())
rr=json.loads(P('evidence/roots.json').read_text())
require(set(cfg['pp_declars'])==wanted and set(cfg['permitted_axioms'])==allowed and
    cfg['unpermitted_axiom_hard_error'],'Nanoda configuration')
require(rr['roots']=={n:'thm' for n in wanted} and set(rr['axioms'])==allowed and
    rr['metadata']['lean']['version']=='4.36.0','export root records')
match=re.search(r'Checked (\d+) declarations with no errors',ex)
require(match and int(match[1])>60000 and all('theorem '+n in ex for n in wanted),'Nanoda receipt')
for n,h in json.loads(P('evidence/tools.json').read_text()).items():
    require(n in ('lean','leanchecker','leanexport','nanoda_bin') and re.fullmatch('[a-f0-9]{64}',h),'binary hashes')
print('Module replay, default kernel export replay and Nanoda records match')
lock=json.loads(P('lake-manifest.json').read_text())['packages']
cache=P('evidence/cache.log').read_text().splitlines()
require(len(lock)==9 and all(p['name']+' '+p['rev'] in cache for p in lock),'cache revisions')
actual=subprocess.check_output([sys.executable,'-B','regression/overlap.py'])
require(actual==P('regression/overlap.txt').read_bytes(),'exact regression')
print('All 58-rule exact overlap regressions reproduced')
print('PASS')
