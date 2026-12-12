#!/usr/bin/env python3
"""Offline artifact and receipt validation. Does not invoke Lean."""
from pathlib import Path
import json,re,subprocess,sys
from validation import sha,require,build_receipt,ALLOWED
for row in Path('SHA256SUMS').read_text().splitlines():
    h,p=row.split('  ',1)
    require(sha(p)==h,'Delivery file differs: '+p)
print('Delivery manifest matches all files')
result=build_receipt('evidence/clean.log')
require(json.loads(Path('evidence/summary.json').read_text())==result,'Build summary differs')
lock=json.loads(Path('lake-manifest.json').read_text())['packages']
cache=Path('evidence/cache.log').read_text().splitlines()
require(len(lock)==9 and all(p['name']+' '+p['rev'] in cache for p in lock),'Cache revision record')
require('MATCH 9 package revisions' in cache,'Missing cache completion')
print('Nine locked dependency revisions match the cache receipt')
state=json.loads(Path('evidence/cache-worktrees.json').read_text())
require(set(state)=={p['name'] for p in lock} and not any(state.values()),'Tracked cache source modifications')
print('Dependency tracked worktrees are unchanged')
mods={p.stem for p in Path('Higher').glob('*.lean')}
s=Path('evidence/modules.log').read_text()
require('COUNT '+str(len(mods))+' FAIL 0' in s,'Module replay completion')
require(all('Higher.'+n+' 0 replaying Higher.'+n+'\n' in s for n in mods),'Module replay record')
print('All new-module Lean kernel replay records match')
cfg=json.loads(Path('nanoda.json').read_text())
wanted={'Sadic.finite_alphabet','Sadic.finite_family','Sadic.Example.all_orders',
        'Sadic.binary_finite_family','Sadic.uniform'}
require(set(cfg['pp_declars'])==wanted and set(cfg['permitted_axioms'])==ALLOWED
        and cfg['unpermitted_axiom_hard_error'],'Checker configuration')
roots=json.loads(Path('evidence/roots.json').read_text())
require(roots['roots']=={n:'thm' for n in wanted}
        and set(roots['axioms'])==ALLOWED
        and roots['metadata']['lean']['version']=='4.36.0','Export roots/axioms')
s=Path('evidence/external.log').read_text()
require('Lean default kernel accepts the solution' in s,'Export default-kernel replay')
m=re.search(r'Checked (\d+) declarations with no errors',s)
require(m and int(m[1])>60000,'Nanoda completion')
require(all('theorem '+n in s for n in wanted),'Nanoda root declarations')
receipt=json.loads(Path('evidence/export.json').read_text())
require(re.fullmatch('[0-9a-f]{64}',receipt['sha256']) and receipt['sha256'] in s,'Export hash')
require(receipt['declarations']==int(m[1]),'Export declaration count')
print('Same-export default-kernel and Nanoda replay receipts match')
tools=json.loads(Path('evidence/tools.json').read_text())
require(set(tools)=={'lean','leanchecker','leanexport','nanoda_bin'}
        and all(re.fullmatch('[0-9a-f]{64}',h) for h in tools.values()),'Tool hash records')
actual=subprocess.check_output([sys.executable,'-B','regression/matrices.py'])
require(actual==Path('regression/matrices.json').read_bytes(),'Exact integer regression')
print('Exact matrix regression reproduced')
print('PASS: receipt consistency only; this command does not replay proofs')

