"""Automorphisms of the eighteen-point templates, with freely permutable markers."""
from collections import defaultdict
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
import runpy


def verify(rows,d):
    groups=[tuple(tuple(int(v) for v in x) for x in row.split()) for row in rows]
    tri=list(combinations(range(9),3))
    rank={t:i for i,t in enumerate(tri)}
    row=[next(i for i,grp in enumerate(groups) if t in grp) for t in tri]
    color=[i%d for i in row]
    def tri_image(t,permutation):
        return rank[tuple(sorted(permutation[v] for v in t))]
    bins=defaultdict(list)
    for i,c in enumerate(color): bins[c].append(i)
    # A vertex map on either half must preserve its monochromatic triple classes up to π.
    candidates=defaultdict(list)
    starts=[idx[0] for idx in bins.values()]
    lookup=tuple(bins)
    for perm in permutations(range(9)):
        pi=[None]*d
        for c,i in zip(lookup,starts):pi[c]=color[tri_image(tri[i],perm)]
        if len(set(pi))!=d or any(len(bins[c])!=len(bins[pi[c]]) for c in range(d)):continue
        if all(color[tri_image(t,perm)]==pi[color[i]] for i,t in enumerate(tri)):
            candidates[tuple(pi)].append(perm)
    # Local facet condition: opposite triple row chosen by each point and each marker.
    favor={(x,i) for x in range(9) for i in range(len(tri)) if row[i] in
           [list(range(c,7,d))[x % len(range(c,7,d))] for c in range(d)]}
    num=0
    for perms in candidates.values():
        images={p:[tri_image(t,p) for t in tri] for p in perms}
        for a in perms:
            for b in perms:
                if all((a[x],images[b][i]) in favor and (b[x],images[a][i]) in favor for x,i in favor):num+=1
    # The halves are intrinsic up to interchange, and their swap preserves every facet.
    aut=2*num
    print('d',d,'half permutations',sum(map(len,candidates.values())),'automorphisms',aut,'labeled local patterns',factorial(18)*factorial(d)//aut)


if __name__=='__main__':
    here=Path(__file__).resolve().parent
    p=here/'width_four_blockers.py'
    if not p.exists(): p=here/'deliver/weighted-adjunction-sharpness/checks/width_four_blockers.py'
    rows=runpy.run_path(str(p))['ROWS']
    for d in (2,3,4):verify(rows,d)
