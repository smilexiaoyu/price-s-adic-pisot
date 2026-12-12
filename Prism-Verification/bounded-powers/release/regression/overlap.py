#!/usr/bin/env python3
"""Exact finite overlap test for sigma, tau. Python 3.9+, standard library only."""
from itertools import combinations, product
from collections import Counter
from hashlib import sha256
import json

if not __debug__:
    raise RuntimeError("Run without -O to enable certificate checks")

S = ("aaab", "ab")
T = ("a" * 10 + "b" * 4, "a" * 4 + "bb")
M = ((3, 1), (1, 1))
M2 = ((10, 4), (4, 2))
RULES = ((S, M), (T, M2))
ABC = range(2)

def incidence(rule):
    return tuple(tuple(w.count(c) for w in rule) for c in "ab")

def determinant(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]

def arrangements(w):
    for places in combinations(range(len(w)), w.count('b')):
        yield "".join("b" if i in places else "a" for i in range(len(w)))

def compose(f, g):
    return tuple("".join(f["ab".index(c)] for c in w) for w in g)

def matrix_check():
    assert incidence(S) == M and incidence(T) == M2
    assert tuple(tuple(sum(M[i][k] * M[k][j] for k in ABC)
                       for j in ABC) for i in ABC) == M2
    assert (determinant(M), determinant(M2)) == (2, 4)
    factors = list(product(*(arrangements(w) for w in S)))
    products = [compose(f, g) for f, g in product(factors, repeat=2)]
    assert len(factors) == 8 and len(products) == 64 and T not in products
    print("det=2,4; M-factor pairs=64; factorizations of tau=0")

# (a,b) denotes a+b*sqrt(2). There is no floating point arithmetic.
def positive(a, b):
    if a >= 0 and b >= 0: return bool(a or b)
    if a <= 0 and b <= 0: return False
    return a * a > 2 * b * b if a > 0 else a * a < 2 * b * b

def overlaps(s):
    # -ell[j] < H(x,y) < ell[i] with ell = (1+sqrt(2),1).
    i, j, x, y = s
    return positive(1+x+y, 1-j+x) and positive(1-x-y, 1-i-x)

def inside(x, y, bound):
    # |G(x,y)| <= (a+b*sqrt(2))/7, where G(x,y)=x+y-x*sqrt(2).
    a, b = bound
    return all(not positive(sign*7*(x+y)-a, -sign*7*x-b) for sign in (-1, 1))

def pool(bound):
    # |H| < 3, |G| < 15 yield |x|=|H-G|/(2*sqrt(2)) < 9,
    # |y| <= |H|+(1+sqrt(2))|x| < 30.
    a, b = bound
    assert positive(7*15-a, -b)
    return {s for s in product(ABC, ABC, range(-9,10), range(-30,31))
            if overlaps(s) and inside(s[2], s[3], bound)}

def cuts(w):
    x = y = 0
    for c in w:
        yield ("ab".index(c), x, y)
        x += c == "a"
        y += c == "b"

def prefix_check():
    for (f, _), k in zip(RULES, (3,10)):
        # -k*(sqrt(2)-1) <= G(proper prefix) <= 0
        for w in f:
            for _, x, y in cuts(w):
                assert not positive(x+y, -x)
                assert not positive(k-x-y, x-k)

def children(s, f, m):
    i, j, x, y = s
    X, Y = tuple(a*x + b*y for a, b in m)
    return {child for a, u, v in cuts(f[i]) for b, r, t in cuts(f[j])
            if overlaps(child := (a, b, X + r - u, Y + t - v))}

def certify(label, bound):
    states = pool(bound)
    nxt = [{s: children(s, f, m) for s in states} for f, m in RULES]
    assert all(row and row <= states for D in nxt for row in D.values())
    # A single child can be chosen after seeing the next expansion rule.
    win = {(a,a,0,0) for a in ABC}
    sizes = [len(win)]
    while win != states:
        larger = {s for s in states if all(D[s] & win for D in nxt)}
        assert win < larger
        win = larger
        sizes.append(len(win))
    # Independent exact quantifier order. For a fixed word of rules w,
    # W(w) is the set of initial states with some matching path along w.
    # At depth n track all distinct W(w), grouping equal sets.
    hist = Counter({frozenset((a,a,0,0) for a in ABC): 1})
    worst = []
    for d in range(len(sizes)):
        assert sum(hist.values()) == 2**d
        worst.append(min(map(len, hist)))
        if worst[-1] == len(states):
            break
        new = Counter()
        for W, count in hist.items():
            for D in nxt:
                new[frozenset(s for s in states if D[s] & W)] += count
        hist = new
    assert worst[-1] == len(states)
    rows = [[s, *(sorted(D[s]) for D in nxt)] for s in sorted(states)]
    digest = sha256(json.dumps(rows, separators=(",",":")).encode("ascii")).hexdigest()
    print(f"{label}: states={len(states)} edges={[sum(map(len,D.values())) for D in nxt]}")
    print(f"  robust={sizes} min_winning_by_word={worst} depth={len(worst)-1}")
    print(f"  graph-sha256={digest}")

if __name__ == "__main__":
    matrix_check()
    prefix_check()
    certify("R", (30,10))
    certify("R+sqrt(2)", (30,17))
    certify("2R+sqrt(2)", (60,27))
