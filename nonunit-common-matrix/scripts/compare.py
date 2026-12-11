#!/usr/bin/env python3
"""Diagnostic comparison of two Lean 4.36 exports. Not a kernel.
Use identical prefix indices as shared tokens. Expand later references to typed
SHA-256 keys. Binder names and universe parameter names are retained.
This deliberately does not identify judgements up to defeq or proof irrelevance.
"""
import sys, json, hashlib, itertools, collections
from pathlib import Path
def key(*args):
 return hashlib.sha256(repr(args).encode()).digest()
class Scan:
 def __init__(self):
  self.names={0:''}
  self.expr={}
  self.level={}
  self.by={}
  self.kinds=collections.Counter()
 def add(self,line,common):
  if line.startswith(b'{"in"'):
   d=json.loads(line)
   t=d.get('str') or d['num']
   name=self.names[t['pre']]+'.'+str(t.get('str',t.get('i')))
   self.names[d['in']]=name
   return name
  if common:
   if line.startswith((b'{"app":',b'{"ie":',b'{"il":',b'{"bvar":',b'{"const":',b'{"forallE":',b'{"meta":')):return
  d=json.loads(line)
  e=lambda a:self.expr.get(a,a)
  l=lambda a:self.level.get(a,a)
  n=self.names.__getitem__
  if 'ie' in d:
   if common:return
   i=d.pop('ie');(k,x),=d.items()
   if k=='sort':v=l(x)
   elif k=='const':v=n(x['name']),list(map(l,x['us']))
   elif k in ('bvar','natVal','strVal'):v=x
   elif k in ('forallE','lam','letE'):v=(n(x['name']),e(x['type']),e(x['body']),e(x['value']) if k=='letE' else None,x.get('binderInfo'),x.get('nondep'))
   elif k=='app':v=e(x['fn']),e(x['arg'])
   elif k=='proj':v=n(x['typeName']),x['idx'],e(x['struct'])
   else:raise ValueError(d)
   self.expr[i]=key(k,v)
  elif 'il' in d:
   if common:return
   i=d.pop('il');(k,x),=d.items()
   if k=='param':v=n(x)
   elif k=='succ':v=l(x)
   elif k in ('max','imax'):v=list(map(l,x))
   else:raise ValueError(d)
   self.level[i]=key(k,v)
  else:
   (k,x),=d.items()
   if k=='meta':return
   def decl(kind,t):
    self.kinds[kind]+=1
    name=n(t['name'])
    assert name not in self.by
    self.by[name]=(kind,key(list(map(n,t['levelParams'])),e(t['type'])),e(t['value']) if 'value' in t else None)
   if k=='inductive':
    for field,ts in x.items():
     for t in ts:decl(field,t)
   else:decl(k,x)
def compare(a,b):
 one=Scan();two=Scan();common=True;cnt=0;first=None
 with open(a,'rb') as l,open(b,'rb') as r:
  for i,(s,t) in enumerate(itertools.zip_longest(l,r),1):
   if common and s==t:
    one.add(s,True)
    continue
   change=common
   if common:
    cnt=i-1;two.names=one.names.copy();two.by=one.by.copy();two.kinds=one.kinds.copy();common=False
   n1=one.add(s,False) if s else None
   n2=two.add(t,False) if t else None
   if change:first=[n1,n2]
 if common:return {'identical':True}
 A=one.by;B=two.by
 def diff(keys):
  pub=sorted(k for k in keys if not k.startswith('._private.'))
  return {'count':len(keys),'public_count':len(pub),'public_samples':pub[:8],'private_samples':sorted(set(keys)-set(pub))[:3]}
 shared=A.keys()&B.keys()
 targets={k:(A[k]==B[k]) for k in shared if k in ('.Nonunit.nonsingular','.Nonunit.pureDiscreteConjecture','.Nonunit.all_directives','.Nonunit.Example.all_orders','.Nonunit.Example.different','.Nonunit.Example.determinant')}
 return dict(identical=False,identical_prefix_lines=cnt,first_difference=first,kinds_left=one.kinds,kinds_right=two.kinds,
  only_left=diff(A.keys()-B.keys()),only_right=diff(B.keys()-A.keys()),
  different_kind_or_type=diff({k for k in shared if A[k][:2]!=B[k][:2]}),
  different_value=diff({k for k in shared if A[k][2]!=B[k][2]}),same_root_type_and_value=targets)
print(json.dumps(compare(*sys.argv[1:3]),indent=2,ensure_ascii=False,sort_keys=True))
