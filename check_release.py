#!/usr/bin/env python3
"""Check the release manifest and audit table, optionally inspect a Lean 4.36 export.
Uses the Python standard library. Does not typecheck Lean terms.
"""
from pathlib import Path
from collections import Counter
import hashlib, re, json, sys
root = Path(__file__).resolve().parent
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
known = '381bab20f7e75896af061b6cfc8d2cce68735249e848f02e7281a92e9b745f17'
targets = {'Price.Directive.' + t for t in (
    'pric_explicit', 'PRIC.degree_eq_one', 'PRIC.complete', 'PRIC.rauzy_tiling',
    'PRIC.one_sided', 'PRIC.pure_discrete', 'price_s_adic_pisot', 'price_conjecture')}
def need(ok, why):
    if not ok: raise SystemExit("ERROR: " + str(why))
def check_hashes(name):
    rows = (root/name).read_text().splitlines()
    seen = set()
    for row in rows:
        sha, rel = row.split('  ', 1)
        f = (root/rel).resolve()
        need(root in f.parents and rel not in seen, rel)
        need(hashlib.sha256(f.read_bytes()).hexdigest() == sha, rel)
        seen.add(rel)
    print(name, len(seen), "files match")
    return seen
if (root/'SHA256SUMS').exists(): check_hashes('SHA256SUMS')
files = check_hashes('proof-sha.txt')
mods = {'Price.'+p.stem:p for p in (root/'Price').glob('*.lean')}
mods['Price'] = root/'Price.lean'
need(files == {str(p.relative_to(root)) for p in mods.values()} | {'Audit.lean'}, 'source coverage')
seen = set()
def walk(mod):
    if mod in seen: return
    need(mod in mods, mod)
    seen.add(mod)
    s = mods[mod].read_text()
    need(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|run_tac)\b',s), mod)
    for dep in re.findall(r'^import\s+(\S+)', s, re.M):
        if not dep.startswith('Mathlib.'): walk(dep)
walk('Price')
need(seen == set(mods) and len(seen)==90, 'local modules unreachable or missing')
print("Local import graph: 89 subordinate modules + Price.lean")
script = (root/'Audit.lean').read_text().splitlines()
need(script[0]=='import Price' and all(x.startswith('#print axioms ') for x in script[1:]), 'Audit.lean')
roots = [s.split()[2] for s in script[1:]]
need(len(roots)==len(set(roots))==196 and targets <= set(roots), 'audit roots')
report = (root/'proof-axioms.txt').read_text().splitlines()
need(len(roots)==len(report), 'audit row count')
counts = Counter()
for name, s in zip(roots,report):
    m = re.fullmatch(r"'(.+)' depends on axioms: \[(.*)\]",s)
    need(m and m[1] == name, name)
    ax = set(m[2].split(', '))
    need(ax <= allowed, (name, ax))
    counts[m[2]] += 1
print('Axiom table:',dict(counts))
def inspect_export(path):
    names = {0:''}
    declared, thms, axioms = set(), set(), set()
    h = hashlib.sha256()
    with path.open('rb') as f:
        head = next(f)
        h.update(head)
        print('Export metadata:',json.loads(head)['meta'])
        for raw in f:
            h.update(raw)
            if b'"in":' in raw and (b'"str":' in raw or b'"num":' in raw):
                e=json.loads(raw)
                if 'in' not in e: continue
                d=e.get('str',e.get('num'))
                if not isinstance(d,dict) or 'pre' not in d: continue
                pre=names[d['pre']]
                names[e['in']]=(pre+'.' if pre else '')+str(d.get('str',d.get('i')))
            elif raw.startswith((b'{"thm":', b'{"def":', b'{"axiom":', b'{"opaque":')):
                kind, item=next(iter(json.loads(raw).items()))
                n = names[item['name']]
                declared.add(n)
                if kind=='thm': thms.add(n)
                if kind=='axiom': axioms.add(n)
    print('SHA256:',h.hexdigest(), 'exact Mac export match:', h.hexdigest()==known)
    print('Axiom records:', sorted(axioms))
    need(axioms <= allowed | {'Quot.sound','Quot','Quot.mk','Quot.lift','Quot.ind'},axioms)
    need(targets <= thms, 'missing theorem(s) '+str(targets-thms))
    need(set(roots)<=declared, 'missing roots '+str(set(roots)-declared))
    print(len(roots), 'roots found in NDJSON, including',len(targets),'principal theorems')
    if '--exact' in sys.argv: need(h.hexdigest()==known,'different export')
if len(sys.argv)>1: inspect_export(Path(sys.argv[1]))
print('OK. These static checks do not replace kernel replay.')
