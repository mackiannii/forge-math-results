"""Generate every Steiner triple system on seven ordered points by exact cover of pairs."""
from itertools import combinations
V=range(7); pairs=set(combinations(V,2)); tris=set(combinations(V,3)); tri_pairs={t:set(combinations(t,2)) for t in tris}
def cover(rem,chosen):
 if not rem:
  yield frozenset(chosen);return
 p=min(rem)
 for t in sorted(tris):
  if p in tri_pairs[t] and tri_pairs[t]<=rem:yield from cover(rem-tri_pairs[t],(*chosen,t))
systems=list(cover(pairs,()));assert len(systems)==30
for red in systems:
 blue=[S for S in systems if S.isdisjoint(red)]; assert len(blue)==8
 assert not any(a.isdisjoint(b) for a,b in combinations(blue,2))
 assert all(set().union(*selection)==tris-red for selection in combinations(blue,7))
print('30 Fano systems. Each has 8 disjoint mates, any 7 here cover the 28 complementary triples; no three pairwise disjoint systems.')
