#!/usr/bin/env python3
"""Read a source-only project, prioritising its longest local import chains."""
from pathlib import Path
import re,graphlib,functools
tree={str(p)[:-5].replace('/','.'):p for p in Path('.').glob('**/*.lean') if not any(t.startswith('.') for t in p.parts)}
assert len(tree)==265
edges={}
for m,p in tree.items():
    ds=re.findall(r'^(?:public )?(?:meta )?import\s+(?:all )?([a-zA-Z0-9_.]+)',p.read_text(),re.M)
    assert all(d in tree or d.startswith('Mathlib.') for d in ds)
    edges[m]=sorted(set(d for d in ds if d in tree))
# Compute lengths in the other direction to avoid starving high fanout modules
height={m:1 for m in tree}
for m in reversed(list(graphlib.TopologicalSorter(edges).static_order())):
    for d in edges[m]: height[d]=max(height[d],height[m]+1)
for m in sorted(tree,key=lambda m:(-height[m],m)):
    print(str(tree[m])[:-5],*(d.replace('.','/') for d in edges[m]))
