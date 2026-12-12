#!/usr/bin/env python3
"""Check all 3583 rules together, keeping minimal winning sets under inclusion."""
from overlap import multiple, ABC


def flip(s):
    i,j,x,y = s
    return j,i,-x,-y


def graph():
    states,nxt,full = multiple()
    reps = sorted(s for s in states if s <= flip(s))
    index = {s:i for i,s in enumerate(reps)}
    assert len(reps) == 115
    arcs = []
    for s in reps:
        d = {}
        assert nxt[flip(s)] == {flip(t):m for t,m in nxt[s].items()}
        for t,mask in nxt[s].items():
            j = index[min(t,flip(t))]
            d[j] = d.get(j,0) | mask
        arcs.append(tuple((1<<j,m) for j,m in d.items()))
    base = sum(1 << index[(a,a,0,0)] for a in ABC)
    return arcs,base,full


def predecessors(w,arcs,full):
    # For each orbit i get the bits of all rules realizing a child in w.
    fixed = 0
    cuts = []
    for i,edges in enumerate(arcs):
        mask = 0
        for bit,rules in edges:
            if w & bit:
                mask |= rules
        if mask == full:
            fixed |= 1<<i
        elif mask:
            cuts.append((1<<i,mask))
    # Split the rules by their membership pattern. Each final part is
    # nonempty and all its members have the same predecessor table.
    parts = [(fixed,full)]
    for bit,mask in cuts:
        new = []
        for v,group in parts:
            yes = group & mask
            if yes:
                new.append((v|bit,yes))
            if group != yes:
                new.append((v,group^yes))
        parts = new
    for v,_ in parts:
        yield v


def minimal(family,n):
    # blocked[i] indexes earlier minima containing i. To find a subset
    # of s, discard indices containing any element of its complement.
    ordered = sorted(family,key=int.bit_count)
    blocked = [0]*n
    full = (1<<n)-1
    chosen = []
    live = 0
    for s in ordered:
        candidates = live
        outside = full^s
        while candidates and outside:
            bit = outside & -outside
            candidates &= ~blocked[bit.bit_length()-1]
            outside ^= bit
        if not candidates:
            num = 1<<len(chosen)
            chosen.append(s)
            live |= num
            rest = s
            while rest:
                bit = rest & -rest
                blocked[bit.bit_length()-1] |= num
                rest ^= bit
    return chosen


def check():
    arcs,base,full = graph()
    n = len(arcs)
    print('orbits',n)
    print('depth candidates minimal min_size max_size')
    tables = [base]
    count = 1
    for d in range(10):
        sizes = list(map(int.bit_count,tables))
        print(d,count,len(tables),min(sizes),max(sizes),flush=True)
        if tables == [(1<<n)-1]:
            assert d == 9
            return
        family = {v for w in tables for v in predecessors(w,arcs,full)}
        count = len(family)
        tables = minimal(family,n)
    raise AssertionError("not all overlaps were matched")

if __name__ == "__main__":
    check()
