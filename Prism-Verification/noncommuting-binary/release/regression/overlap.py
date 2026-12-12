#!/usr/bin/env python3
"""Exact overlapping cuts with changing column lengths. Python 3.10+."""
from itertools import combinations, product
from fractions import Fraction as Q
from collections import defaultdict
from bisect import bisect_left

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

M = ((2, 2), (1, 2))
N = ((3, 3), (1, 2))
S = ('aab', 'aabb')
T = ('aaab', 'aaabb')
C = ((1, 1), (1, 4))
D = ((5, 1), (1, 1))
A = range(2)
LOW, HIGH = Q(1), Q(3, 2)
BOUND = 37


def det(m):
    return m[0][0]*m[1][1] - m[0][1]*m[1][0]


def mul(m, n):
    return tuple(tuple(sum(m[i][k]*n[k][j] for k in A) for j in A) for i in A)


def columns(m):
    return tuple(sum(col) for col in zip(*m))


def incidence(f):
    return tuple(tuple(w.count(c) for w in f) for c in 'ab')


def matrix_check():
    assert incidence(S) == M and incidence(T) == N
    assert columns(M) == (3,4) and columns(N) == (4,5)
    assert det(M) == 2 and det(N) == 3
    assert mul(M,N) == ((8,10),(5,7)) and mul(N,M) == ((9,12),(4,6))
    print('det=2,3 min_column=3,4 MN=((8,10),(5,7)) NM=((9,12),(4,6))')
    assert min(columns(C)) == min(columns(D)) == 2
    assert mul(C,D) == ((6,2),(9,5))
    for m,t,d,disc,x in ((C,5,3,13,3), (D,6,4,20,4), (mul(C,D),11,12,73,8)):
        assert t == m[0][0]+m[1][1] and d == det(m)
        assert t*t-4*d == disc and x*x < disc < (x+1)**2
        assert (disc > (t-2)**2) == (m in (C,D))
    print('stepwise test: C,D Pisot; CD smaller root (11-sqrt(73))/2 > 1')


def psi(a,r):
    return 1+r/(a+r)


def flip(s):
    i,j,x,y = s
    return j,i,-x,-y


def inequalities(s):
    # Positive intersection is equivalent to c+d*r > 0 for BOTH pairs below.
    i,j,x,y = s
    return ((1-i-x,i-y), (1-j+x,j+y))


def positive(s,r):
    return all(c*r.denominator+d*r.numerator>0 for c,d in inequalities(s))


def partition():
    # Include singletons at all boundary ratios, with no tie breaking.
    box = [(i,j,x,y) for i,j,x,y in product(A,A,range(-21,22),range(-13,14))
           if abs(x-2*y) <= BOUND]
    ends = {LOW, HIGH}
    for s in box:
        for c,d in inequalities(s):
            if d and LOW <= Q(-c,d) <= HIGH:
                ends.add(Q(-c,d))
    while True:
        pre = {a*(t-1)/(2-t) for t in ends for a in (2,3)}
        new = {u for u in pre if LOW <= u <= HIGH} - ends
        if not new:
            break
        ends.update(new)
    ends = sorted(ends)
    tests = [r for l,h in zip(ends, ends[1:]) for r in (l,(l+h)/2)]+[HIGH]

    def locate(r):
        assert LOW <= r <= HIGH
        k = bisect_left(ends,r)
        return 2*k if ends[k] == r else 2*k-1

    transitions = {(n,a):locate(psi(a,r)) for n,r in enumerate(tests) for a in (2,3)}
    for (n,a),h in transitions.items():
        if n%2:
            assert h%2 and tests[h-1] <= psi(a,tests[n-1]) < psi(a,tests[n+1]) <= tests[h+1]
    states = [sorted(s for s in box if positive(s,r)) for r in tests]
    reps = [sorted(s for s in row if s<=flip(s)) for row in states]
    for row,half in zip(states,reps):
        assert set(row) == set(half).union(map(flip,half))
    print('pool |x-2y|<=',BOUND,' endpoints=',len(ends),' cells=',len(tests),
          ' states/cell=',min(map(len,states)),'..',max(map(len,states)),sep='')
    return tests,transitions,reps


def arrangements(w):
    for b in combinations(range(len(w)),w.count('b')):
        yield ''.join('b' if i in b else 'a' for i in range(len(w)))


def cuts(w):
    x=y=0
    for c in w:
        yield ('ab'.index(c), x, y)
        x += c == 'a'
        y += c == 'b'


def graph(tests,trans,reps):
    # For each parent orbit, store its mask of positive child orbits.
    graphs = {}
    for n,r in enumerate(tests):
        idx = {s:k for k,s in enumerate(reps[n])}
        for a,f,m in ((2,S,M),(3,T,N)):
            h = trans[n,a]
            all_f = list(product(*map(arrangements,f)))
            assert len(all_f) == (18 if a==2 else 40)
            for rule in all_f:
                assert incidence(rule)==m
                digits = [list(cuts(w)) for w in rule]
                rows=[]
                for i,j,x,y in reps[h]:
                    X,Y = a*(x+y), x+2*y
                    mask = 0
                    for u,b,c in digits[i]:
                        for v,d,e in digits[j]:
                            t = (u,v,X+d-b,Y+e-c)
                            # This bound holds for every candidate, even when
                            # it fails the overlap test. Its endpoints therefore
                            # belong to the classified band or cannot overlap
                            # at any ratio in [1,3/2].
                            assert abs(t[2]-2*t[3])<=BOUND
                            if positive(t,r):
                                mask |= 1 << idx[min(t,flip(t))]
                    assert mask
                    rows.append(mask)
                graphs[n,rule]=(h,tuple(rows))
    print('checked every positive child for all 18+40 rules, across all ratio cells')
    return graphs


def minimal(row):
    small=[]
    for mask in sorted(row,key=lambda x:(x.bit_count(),x)):
        if all(v & mask != v for v in small):
            small.append(mask)
    return {v:row[v] for v in small}


def direct_failure(path, state):
    # Check the lower-bound witness by expanding the words independently.
    words = ('a','b')
    for f in path:
        words = tuple(''.join(words['ab'.index(c)] for c in w) for w in f)
    i,j,x,y=state
    (a,b),(c,d)=incidence(words)
    u,v=a*x+b*y,c*x+d*y
    assert -len(words[j]) < u+v < len(words[i])
    left = set(cuts(words[i]))
    assert all((label,x0+u,y0+v) not in left for label,x0,y0 in cuts(words[j]))
    print('expanded lengths',tuple(map(len,words)),'signed displacement',u+v,'no hit')


def certify(title,tests,reps,graphs,only_named):
    # Each singleton and each open cell is allowed as the initial length class.
    rules = [(S,T) if only_named else tuple(f for m,f in graphs if m==n) for n in range(len(tests))]
    def full(n):
        return (1<<len(reps[n]))-1
    rows={n:{sum(1<<k for k,s in enumerate(row) if s[0]==s[1] and s[2:]==(0,0)):(n,())}
          for n,row in enumerate(reps)}
    print(title)
    print('depth nonfull_cells minimal_nonfull max_missing_orbits')
    for depth in range(101):
        missing=max(((full(n)^w).bit_count() for n,row in rows.items() for w in row),default=0)
        print(depth,len(rows),sum(map(len,rows.values())),missing,flush=True)
        if not rows:
            break
        new=defaultdict(dict)
        for n,row in rows.items():
            for w,(start,path) in row.items():
                for f in rules[n]:
                    h,arcs=graphs[n,f]
                    next_w=sum(1<<i for i,allowed in enumerate(arcs) if allowed&w)
                    if next_w != full(h):
                        new[h].setdefault(next_w,(start,path+(f,)))
        if not new:
            n=min(rows)
            w=min(rows[n])
            start,path=rows[n][w]
            failing=reps[n][next(i for i in range(len(reps[n])) if not (w>>i)&1)]
            print('last failure: initial ratio',tests[start], 'path',path,'state',failing,flush=True)
            assert tests[start]==1 and depth+1==(6 if only_named else 8)
            direct_failure(path,failing)
        rows={n:minimal(row) for n,row in new.items()}
    else:
        raise AssertionError('depth cap exceeded')


if __name__=='__main__':
    matrix_check()
    tests,trans,reps=partition()
    graphs=graph(tests,trans,reps)
    certify('two named rules',tests,reps,graphs,True)
    certify('all 58 rules',tests,reps,graphs,False)

