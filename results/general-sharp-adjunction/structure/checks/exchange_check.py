"""Exhaustive cross-check of the instance-wise exchange criterion on two small palettes."""
from itertools import combinations
from fractions import Fraction


def test(s,d,n):
    domain=range(1<<n); D=(1<<d)-1
    edges=[sum(1<<x for x in t) for t in combinations(range(n),s)]
    def mins(A):
        up={m for m in domain if all(m&L for L in A)}
        return {m for m in up if all((m^(1<<j)) not in up for j in range(n) if m&(1<<j))}
    def W(H):return sum((Fraction(1,s**q.bit_count()) for q in H), Fraction())
    passed=0
    for a in range(1<<len(edges)):
        A=[x for i,x in enumerate(edges) if a>>i&1]
        old=mins(A); bare={q for q in old if not q&D}; hit=old-bare
        exact=W(mins([*A,D]))*(s+d-1)==d*W(old)
        criterion=all((t&D).bit_count()==1 for t in hit)
        for q in bare:
            for i in range(d):
                full=q|(1<<i); contained=[t for t in hit if t&full==t]
                criterion &= len(contained)==1 and contained[0].bit_count()==q.bit_count()
        for t in hit:
            C=t&~D; above=[q for q in bare if q&C==C]
            criterion &= len(above)==s-1 and all(q.bit_count()==C.bit_count()+1 for q in above)
        assert criterion == exact,(s,d,n,a)
        passed += exact
    return len(edges),passed


for s,d,n in ((2,2,4),(3,2,5),(3,3,5)):
    m,a=test(s,d,n);print((s,d,n),1<<m,'families,',a,'equalities; exchange criterion matches all')
