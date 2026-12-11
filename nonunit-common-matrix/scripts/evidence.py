#!/usr/bin/env python3
"""Check local source and recorded log consistency without running Lean. Invoke from project root."""
from pathlib import Path
import json, re, hashlib
if not __debug__:
 raise SystemExit('Run Python without -O')
def sha(path):
 return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def read(path):
 return Path(path).read_text()
def data(path):
 return json.loads(read(path))
def manifest(p):
 return {f:h for h,f in (l.split('  ',1) for l in read(p).splitlines())}
V=Path('verification')
D=V/'clean'
files={}
for group in ('new','base','native','extras','sources','review-sources'):
 for f,d in manifest(V/(group+'.sha256')).items():
  assert sha(f)==d,f
  if f.endswith('.lean'):files[f]=d
assert len(files)==236
for name in files:
 assert not re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|megatheorem|unsafe|extern|implemented_by)\b',read(name)),name
assert all(ln.startswith('import Mathlib.') for ln in read('Review/Statement.lean').splitlines() if ln.startswith('import '))
main=data(D/'rebuild.json')
assert len(main['modules'])==228
assert sha('Audit.lean')==main['audit_sha256']
assert sha(D/'axioms.log')==main['log_sha256']
seen={'Audit.lean'}
obj=manifest(V/'objects.sha256')
assert len(obj)==19
for e in main['modules']:
 s=e['module'].replace('.','/')
 p=s+'.lean'
 assert p not in seen and e['sha256']==files[p]
 seen.add(p)
 if s.startswith('Nonunit/'):assert obj[s+'.olean']==e['object']
supp=data(D/'supplement.json')
assert sha(D/'extras-axioms.log')==supp['log_sha256']
for e in supp['modules']:
 assert e['sha256']==files[e['source']]
 seen.add(e['source'])
for p,h in manifest(V/'review-sources.sha256').items():
 assert 'OK '+p+' '+h in read(D/'review.log')
 seen.add(p)
assert seen==set(files)
for f in ['axioms.log','extras-axioms.log']:assert read(V/f)==read(D/f)
for f in ['axioms.log','extras-axioms.log','review-axioms.log']:
 for z in re.findall(r'depends on axioms: \[([^\]]*)\]',read(D/f)):
  assert set(z.split(', '))<={'propext','Classical.choice','Quot.sound'}
for name,f in [('Nonunit.pureDiscreteConjecture','axioms.log'),('Nonunit.all_directives','extras-axioms.log'),('Review.verified','review-axioms.log')]:
 assert "'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in read(D/f)
for f in [V/'check.exit',V/'ext.exit',D/'source-build.exit',D/'supplement.exit',D/'review.exit',D/'checked-main.exit',D/'review-leche.exit',D/'review-checks.exit']:
 assert read(f).strip()=='0',str(f)
for declaration in ('Lean paranoid','lean4lean','nanoda','con-leche','con-ron','Lean default'):
 assert declaration+' kernel accepts the solution' in read(V/'paranoid.log')
assert 'Uses axioms: propext, Quot.sound, Classical.choice' in read(V/'paranoid.log')
for kind in ('proof','extension'):
 d=data(D/(kind+'.compare.json'))
 assert all(d[k]['public_count']==0 for k in ('different_kind_or_type','only_left','only_right'))
 assert d['same_root_type_and_value']['.Nonunit.pureDiscreteConjecture']
 assert all(d['same_root_type_and_value'].values())
for key in ('default','paranoid','nanoda','lean4lean','ron'):
 assert 'EXIT '+key+' 0' in read(D/'review-checks.log')
for p in (V/'ext-leche.log',V/'ext-ron.log',D/'checked-main.log',D/'review-leche.log',D/'review-ron.log'):
 assert 'accepted' in read(p) and '(--verified)' in read(p)
assert 'Lean default kernel accepts the solution' in read(D/'review-default.log')
print('OK: 236 Lean sources, 228 clean main modules, 19 matching main objects, 3 audits')
print('OK: matching public types and root terms in both comparison reports')
print('OK: six recorded successful kernel checks on each of the first main export and clean review export')
print('This checks recorded evidence only. To replay kernels follow README.md.')
