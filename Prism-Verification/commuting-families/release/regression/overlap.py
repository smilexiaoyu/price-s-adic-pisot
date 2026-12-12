#!/usr/bin/env python3
"""Exact finite overlap checks in Z[sqrt(2)] for a pair with opposite transverse signs."""
from itertools import combinations, product
from collections import Counter
from hashlib import sha256
import json

if not __debug__:
    raise RuntimeError("Run without -O to enable certificate checks")

S = ("aaab", "ab")
T = ("a" * 9 + "b" * 4, "a" * 4 + "b")
M = ((3, 1), (1, 1))
N = ((9, 4), (4, 1))
RULES = ((S, M), (T, N))
ABC = range(2)

def incidence(rule):
    return tuple(tuple(w.count(c) for w in rule) for c in "ab")

def determinant(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]

def mul(m,n):
    return tuple(tuple(sum(m[i][k] * n[k][j] for k in ABC) for j in ABC) for i in ABC)

def compose(f, g):
    return tuple("".join(f["ab".index(c)] for c in w) for w in g)

# (a,b) denotes a+b*sqrt(2). All decisions are exact.
def positive(a,b):
    if a >= 0 and b >= 0: return bool(a or b)
    if a <= 0 and b <= 0: return False
    return a*a > 2*b*b if a > 0 else a*a < 2*b*b

def matrix_check():
    assert incidence(S) == M and incidence(T) == N
    assert all(N[i][j] == mul(M,M)[i][j] - (i==j) for i,j in product(ABC, repeat=2))
    assert mul(M,N) == mul(N,M) and compose(S,T) != compose(T,S)
    assert (determinant(M), determinant(N)) == (2, -7)
    for mat,a,b in ((M,2,1),(N,5,4)):
        assert min(map(min,mat)) > 0
        assert sum(mat[i][i] for i in ABC) == 2*a
        assert determinant(mat) == a*a-2*b*b
        assert positive(a-1,b) and positive(1-a,b) and positive(1+a,-b)
        # Eigenvalues are a +/- b sqrt(2) and b != 0.
        assert b != 0 and mat == ((a+b,b),(b,a-b))
    print('det=2,-7; commute=True; substitutions_commute=False; eigenvalues=2+/-sqrt(2),5+/-4sqrt(2)')

def overlaps(s):
    i,j,x,y = s
    return positive(1+x+y,1-j+x) and positive(1-x-y,1-i-x)

def inside(x,y,bound):
    # |G(x,y)| <= (a+b*sqrt(2))/2 with G=x+y-x*sqrt(2)
    a,b = bound
    return all(not positive(sign*2*(x+y)-a,-sign*2*x-b) for sign in (-1,1))

def pool(bound):
    # |H|<3, |G|<25 imply |x|<10 and |y|<33.
    a,b = bound
    assert positive(50-a,-b)
    return {s for s in product(ABC,ABC,range(-10,11),range(-33,34))
            if overlaps(s) and inside(s[2],s[3],bound)}

def cuts(w):
    x=y=0
    for c in w:
        yield ("ab".index(c),x,y)
        x += c=="a"
        y += c=="b"

def prefix_check():
    for (f,_),k in zip(RULES,(3,9)):
        for w in f:
            for _,x,y in cuts(w):
                assert not positive(x+y,-x)
                assert not positive(k-x-y,x-k)

def children(s,f,m):
    i,j,x,y=s
    X,Y=tuple(a*x+b*y for a,b in m)
    return {child for a,u,v in cuts(f[i]) for b,r,t in cuts(f[j])
            if overlaps(child := (a,b,X+r-u,Y+t-v))}

def certify(label,bound):
    states=pool(bound)
    nxt=[{s:children(s,f,m) for s in states} for f,m in RULES]
    assert all(row and row <= states for D in nxt for row in D.values())
    # A true match at zero steps.
    base={(a,a,0,0) for a in ABC}
    hist=Counter({frozenset(base):1})
    worst=[]
    while True:
        d=len(worst)
        assert sum(hist.values()) == 2**d
        worst.append(min(map(len,hist)))
        if worst[-1]==len(states): break
        new=Counter()
        for W,count in hist.items():
            for D in nxt:
                new[frozenset(s for s in states if D[s] & W)]+=count
        hist=new
        assert d < 20
    rows=[[s,*(sorted(D[s]) for D in nxt)] for s in sorted(states)]
    digest=sha256(json.dumps(rows,separators=(",",":")).encode("ascii")).hexdigest()
    print(f"{label}: states={len(states)} edges={[sum(map(len,D.values())) for D in nxt]}")
    print(f"  min_winning_by_word={worst} depth={len(worst)-1}")
    print(f"  graph-sha256={digest}")

def arrangements(w):
    for positions in combinations(range(len(w)),w.count("b")):
        yield "".join("b" if i in positions else "a" for i in range(len(w)))

def multiple():
    states=pool((21,19))
    nxt={s:{} for s in states}
    start=0
    for f,m in RULES:
        rules=list(product(*(arrangements(w) for w in f)))
        assert len(rules) == (8 if f==S else 3575)
        bits=[{} for _ in ABC]
        for q,rule in enumerate(rules,start):
            for a in ABC:
                for cut in cuts(rule[a]):
                    bits[a][cut]=bits[a].get(cut,0) | 1<<q
        for s in states:
            i,j,x,y=s
            X,Y=tuple(a*x+b*y for a,b in m)
            for (a,u,v),left in bits[i].items():
                for (b,r,t),right in bits[j].items():
                    both=left & right
                    if not both:continue
                    child=(a,b,X+r-u,Y+t-v)
                    if overlaps(child):
                        assert child in states
                        nxt[s][child]=nxt[s].get(child,0) | both
        start+=len(rules)
    assert start==3583
    def pre(s,W):
        mask=0
        for child,bits in nxt[s].items():
            if child in W: mask |= bits
        return mask
    full=(1<<start)-1
    assert all(pre(s,states)==full for s in states)
    print('all permutations: rules=8+3575=3583 closed_states=',len(states),sep="")
    return states,nxt,full

def negative_check():
    K=tuple(tuple(M[i][j]+(i==j) for j in ABC) for i in ABC)
    assert mul(M,K) == mul(K,M) and determinant(K) == 7
    assert positive(2,-1)  # 3-sqrt(2) > 1
    print("K=M+I: common Perron direction, expanding transverse factor 3-sqrt(2)>1")

if __name__=="__main__":
    matrix_check()
    prefix_check()
    certify("R", (9,9))
    certify("R+sqrt(2)", (9,11))
    certify("2R+sqrt(2)", (18,20))
    multiple()
    negative_check()
