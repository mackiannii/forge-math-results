"""Independent enumeration of the affine width-five family and its Witt hexads."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

points = list(product(range(3), repeat=2))
E, D = frozenset(range(9)), frozenset(range(9,12))
V = E | D

def subsets(X, k):
    return map(frozenset, combinations(sorted(X), k))

def center(P):
    return tuple(sum(points[i][j] for i in P) % 3 for j in (0,1))

def direction(pt, z):
    x, y = ((pt[i]-z[i]) % 3 for i in (0,1))
    return 3 if x == 0 else (y * pow(x,-1,3)) % 3

line = {L for L in subsets(E,3) if center(L) == (0,0)}
fours = set(subsets(E,4))
bare = {P for P in fours if any(L <= P for L in line)}
marks = fours - bare
all_dir = frozenset(range(4))
splits = {frozenset((T, all_dir-T)) for T in subsets(all_dir,2)}
splits = sorted(splits,key=lambda p: sorted(tuple(sorted(t)) for t in p))
marker = {}
for P in marks:
    z = center(P)
    pair = frozenset(direction(points[i],z) for i in P)
    assert len(pair)==2
    marker[P] = 9+splits.index(frozenset((pair,all_dir-pair)))
facets = {E-P: c for P,c in marker.items()}
assert all([P for P in marks if P<=F] and [marker[P] for P in marks if P<=F]==[c] for F,c in facets.items())
assert all(Counter(c for F,c in facets.items() if P<=F)=={9:1,10:1,11:1} for P in bare)
nonfacets = set(subsets(E,5)) - set(facets)
assert all(any(F<=X for F in nonfacets) for X in subsets(E,6))
assert all(any(X<=B for B in bare) for X in subsets(E,3))
A=nonfacets | {P|{c} for P,c in marker.items()}

def blockers(family):
    answer=set()
    for k in range(len(V)+1):
        for T in subsets(V,k):
            if all(T & L for L in family) and all(any(T & L=={x} for L in family) for x in T):
                answer.add(T)
    return answer

old, new = blockers(A), blockers(A|{D})
assert old == A and new == {P|{c} for P,c in marker.items()}
assert len(old)==126 and len(new)==54
w = lambda sets: sum(Fraction(1,5**len(T)) for T in sets)
print('old/new blockers',len(old),len(new),'weights',w(old),w(new),'ratio',w(new)/w(old))
hexads={D|L for L in line} | {E-L for L in line}
for P,c in marker.items():
    H=P|(D-{c})
    hexads.update((H,V-H))
coverage=Counter(T for H in hexads for T in subsets(H,5))
assert len(hexads)==132 and len(coverage)==792 and set(coverage.values())=={1}
print('Witt check:',len(hexads),'hexads partition the',len(coverage),'five-subsets')
B=frozenset(i for i,pt in enumerate(points) if pt[1]==0 or pt==(0,1))
for P in sorted((P for P in marks if P.isdisjoint(B)),key=lambda p:sorted(p)):
    print('normalized bare complement arc',sorted(points[i] for i in P),'center',center(P),'split',sorted(tuple(sorted(t)) for t in splits[marker[P]-9]))
