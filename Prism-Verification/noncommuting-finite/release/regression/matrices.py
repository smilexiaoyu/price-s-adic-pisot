#!/usr/bin/env python3
"""Exact integer regression only. This is not a spectral proof or Lean replay."""
from itertools import combinations
from fractions import Fraction
import json

M=[[1,2,0],[2,2,2],[1,0,1]]
N=[[2,1,3],[3,3,3],[0,1,0]]
def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def det(a):
    if len(a)==1:return a[0][0]
    return sum((-1)**j*a[0][j]*det([r[:j]+r[j+1:] for r in a[1:]]) for j in range(len(a)))
def compound(a):
    pairs=list(combinations(range(len(a)),2))
    return [[a[i][r]*a[j][s]-a[i][s]*a[j][r] for r,s in pairs] for i,j in pairs]
def record(a):
    c=compound(a)
    cn=max(sum(abs(x) for x in col) for col in zip(*c))
    mc=min(map(sum,zip(*a)))
    return dict(matrix=a,det=det(a),positive=all(x>0 for r in a for x in r),
                compound=c,compound_norm=cn,min_column=mc,ratio=str(Fraction(cn,mc)))
out={name:record(a) for name,a in [
    ('M',M),('N',N),('MM',mul(M,M)),('MN',mul(M,N)),('NM',mul(N,M)),('NN',mul(N,N))]}
assert det(M)==2 and det(N)==3 and mul(M,N)!=mul(N,M)
assert [(out[n]['compound_norm'],out[n]['min_column']) for n in ('MM','MN','NM','NN')]==[(10,11),(18,19),(14,16),(24,25)]
assert all(out[n]['positive'] and Fraction(out[n]['ratio'])<1 for n in ('MM','MN','NM','NN'))
assert all(not out[n]['positive'] and Fraction(out[n]['ratio'])>1 for n in ('M','N'))
print(json.dumps(out,ensure_ascii=False,indent=2))

