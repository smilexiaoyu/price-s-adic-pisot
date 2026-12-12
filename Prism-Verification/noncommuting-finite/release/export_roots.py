#!/usr/bin/env python3
"""Check the exported roots, metadata and axiom entries."""
import sys,json,hashlib
from collections import Counter
from pathlib import Path
p=Path(sys.argv[1])
wanted=["Sadic.finite_alphabet","Sadic.finite_family","Sadic.Example.all_orders","Sadic.binary_finite_family","Sadic.uniform"]
wanted=set(wanted)
names={0:''}; found={}; axioms=[]; counts=Counter(); meta=None
with p.open() as f:
    for line in f:
        row=json.loads(line)
        if 'meta' in row:
            meta=row['meta']
        if 'in' in row:
            d=row.get('str',row.get('num'))
            key='str' if 'str' in row else 'i'
            value=d.get(key,d.get('num'))
            if value is None:
                raise RuntimeError('Unsupported name record '+repr(row))
            pre=names[d['pre']]
            names[row['in']]=(pre+'.' if pre else '')+str(value)
        for kind in ('thm','def','opaque','axiom','inductive','quot'):
            if kind not in row:
                continue
            counts[kind]+=1
            data=row[kind]
            if isinstance(data,dict) and 'name' in data:
                name=names[data['name']]
                if name in wanted:
                    found[name]=kind
                if kind=='axiom':
                    axioms.append(name)
assert set(found)==wanted and set(found.values())=={'thm'},found
assert set(axioms)=={'Classical.choice','Quot.sound','propext'},axioms
assert meta['lean']['version']=='4.36.0',meta
print(json.dumps(dict(metadata=meta,roots=found,axioms=sorted(axioms),
                     selected_record_counts=dict(counts)),ensure_ascii=False,indent=2))

