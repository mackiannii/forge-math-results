from itertools import combinations
from fractions import Fraction

def first_copy(n,d):
    # Fix the apex at 0. For a full orbit each unsigned difference must occur once.
    def dist(a,b):
        f=(a-b)%n
        return min(f,n-f)
    for left in combinations(range(1,n),d):
        used={dist(0,v) for v in left}
        if len(used)!=d: continue
        def rec(start,right,used):
            if len(right)==d: return tuple(right)
            for k in range(start,n):
                if k in left: continue
                add={dist(k,a) for a in (0,*left)}
                if len(add)!=d+1 or add & used: continue
                found=rec(k+1,right+[k],used|add)
                if found is not None:return found
            return None
        right=rec(1,[],used)
        if right is not None:return left,right

def mask(indices):return sum(1<<i for i in indices)
for d in (2,3):
    n=2*(d*d+2*d)+1
    left,right=first_copy(n,d)
    facets=set(); mixed=set(); covered=set()
    for x in range(n):
        edges=set()
        for i,u in enumerate(left):
            for j,v in enumerate(right):
                a,b=(x+u)%n,(x+v)%n
                tri=mask([x,a,b]); pair=mask([a,b]); c=(i+j)%d
                facets.add(tri); mixed.add(pair|(1<<(n+c)))
                edges.update((pair,mask([x,a]),mask([x,b])))
        assert len(edges)==d*d+2*d and not edges&covered
        covered|=edges
    assert len(covered)==n*(n-1)//2
    pure={mask(T) for T in combinations(range(n),3)}-facets
    all_edges=pure|mixed; full_E=(1<<n)-1; DS=((1<<d)-1)<<n
    # Bound omissions using the actual lists: every four outside points contain an old pure list.
    assert all(any(mask(T) in pure for T in combinations(U,3)) for U in combinations(range(n),4))
    def census(edges):
        # For a hitting set T every one-point deletion fails iff each selected point has a private edge.
        found={}; total=0
        for k in range(4):
            for omit in combinations(range(n),k):
                E=full_E^mask(omit)
                for Q in range(1<<d):
                    T=E|(Q<<n)
                    private=0
                    for edge in edges:
                        h=T&edge
                        if not h: break
                        if h&(h-1)==0: private|=h
                    else:
                        if private==T: found[T.bit_count()]=found.get(T.bit_count(),0)+1
        return found,sum(Fraction(count,3**k) for k,count in found.items())
    old,W=census(all_edges); new,V=census(all_edges|{DS})
    assert V/W==Fraction(d,d+2)
    print('s=3', 'd=',d,'N=',n,'left=',left,'right=',right,'old=',old,'new=',new,'ratio=',V/W,flush=True)
