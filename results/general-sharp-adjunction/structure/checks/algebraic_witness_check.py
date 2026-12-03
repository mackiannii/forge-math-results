"""Enumerate the old lists and blockers of three modular examples. Standard library only."""
from collections import Counter
from itertools import combinations
from fractions import Fraction


def mask(points):
    return sum(1 << x for x in points)


def layer(n, k):
    return {mask(X) for X in combinations(range(n), k)}


def verify(n, s, d, mark, facets):
    outside = (1 << n)-1
    colors = ((1 << d)-1) << n
    bare = layer(n, s-1) - mark.keys()
    for B in bare:
        assert sorted(c for F,c in facets.items() if F & B == B) == list(range(d))
    for P,c in mark.items():
        assert any(F & P == P and t == c for F,t in facets.items())
    for F,c in facets.items():
        assert [t for P,t in mark.items() if F & P == P] == [c]
    for X in layer(n,s+1):
        assert any(X^(1 << i) not in facets for i in range(n) if X >> i & 1)
    for X in layer(n,s-2):
        assert any(B & X == X for B in bare)

    A = list(layer(n,s)-facets.keys()) + [P|(1 << (n+c)) for P,c in mark.items()]
    assert len(set(A)) == len(A) and all(L.bit_count() == s for L in A)

    def blockers(family):
        result = set()
        for T in range(1 << (n+d)):
            if all(T & L for L in family) and all(
                    any(T & L == (1 << i) for L in family)
                    for i in range(n+d) if T >> i & 1):
                result.add(T)
        return result

    old, new = blockers(A), blockers(A+[colors])
    predicted_new = {(outside ^ F)|(1 << (n+c)) for F,c in facets.items()}
    assert new == predicted_new
    assert old == predicted_new | {outside ^ B for B in bare}
    assert Counter(T.bit_count() for T in old) == {n-s+1:len(old)}
    assert Fraction(len(new),len(old)) == Fraction(d,s+d-1)
    print(f's={s} d={d} n={n}: marks={len(mark)}, bare={len(bare)}, facets={len(facets)},',
          f'old lists={len(A)}, old/new blockers={len(old)}/{len(new)},',
          f'blocker size={n-s+1}, ratio={Fraction(len(new),len(old))}')


# Affine plane of order three. Encode (a,b) by a+3*b.
def affine_plane():
    dirs = [(1,0),(0,1),(1,1),(1,2)]
    def line_pair(z,i):
        a,b = divmod(z,3)
        u,v = dirs[i]
        return {3*((a+sign*u)%3)+(b+sign*v)%3 for sign in [-1,1]}
    marks = {}
    for z in range(9):
        for i,j in combinations(range(4),2):
            pair = {i,j}
            component = pair if 0 in pair else set(range(4))-pair
            color = next(iter(component-{0}))-1
            marks[mask(line_pair(z,i)|line_pair(z,j))] = color
    facets = {((1<<9)-1)^P:c for P,c in marks.items()}
    return marks,facets


def field_orbits(rows):
    result = {}
    for c,seeds in enumerate(rows):
        for seed in seeds.split():
            for a in [1,3,4,5,9]:
                for b in range(11):
                    X = mask((a*int(x)+b)%11 for x in seed)
                    assert X not in result or result[X] == c
                    result[X] = c
    return result


verify(9,5,3,*affine_plane())
verify(11,5,2,field_orbits(['0126','0124']),field_orbits(['01239','01235']))
verify(11,6,2,field_orbits(['01247 01239','01235 01269']),
       field_orbits(['012457 012349','012346 012689']))
