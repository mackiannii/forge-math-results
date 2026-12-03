"""Exact cover of triples by STS(9), and checks for the 4-uniform adjunction construction."""
from collections import Counter
from fractions import Fraction
from itertools import combinations


def mask(t):
    return sum(1 << x for x in t)


def steiner_partition():
    triples = [mask(t) for t in combinations(range(9), 3)]
    pairs = [mask(t) for t in combinations(range(9), 2)]
    covers = [sum(1 << j for j,p in enumerate(pairs) if p & t == p) for t in triples]
    options = [[(i, a) for i,a in enumerate(covers) if a & (1 << j)] for j in range(len(pairs))]

    def generate(missing, blocks):
        if not missing:
            yield blocks
            return
        opts = min(([a for a in options[j] if a[1] & missing == a[1]] for j in range(len(pairs)) if missing & (1 << j)), key=len)
        for i, a in opts:
            yield from generate(missing ^ a, blocks | (1 << i))

    systems = list(generate((1 << len(pairs)) - 1, 0))
    assert len(systems) == 840
    through = [[a for a in systems if a & (1 << j)] for j in range(len(triples))]

    def partition(missing, selected):
        if not missing:
            return selected
        opts = min(([a for a in through[j] if a & missing == a] for j in range(len(triples)) if missing & (1 << j)), key=len)
        for a in opts:
            solution = partition(missing ^ a, selected + [a])
            if solution:
                return solution
        return None

    full = (1 << len(triples)) - 1
    partitioned = partition(full ^ systems[0], [systems[0]])
    assert partitioned and len(partitioned) == 7
    return [set(t for i,t in enumerate(triples) if a & (1 << i)) for a in partitioned]


def verify(d, systems):
    assert set.union(*systems) == {mask(t) for t in combinations(range(9), 3)}
    for sys in systems:
        assert len(sys) == 12
        assert all(sum(p & b == p for b in sys) == 1 for p in (mask(t) for t in combinations(range(9), 2)))
    facets, petals = set(), {}
    for apex_group in (0, 1):
        shift = 9 * (1 - apex_group)
        for i, sys in enumerate(systems):
            for b in sys: petals[b << shift] = i % d
        for x in range(9):
            for c in range(d):
                opts = systems[c::d]
                facets.update((1 << (9 * apex_group + x)) | (b << shift) for b in opts[x % len(opts)])
    b3 = Counter(x for F in facets for x in [F ^ (1 << i) for i in range(18) if F & (1 << i)])
    triples = {mask(t) for t in combinations(range(18), 3)}
    assert set(b3) == triples
    assert all(sum(F & p == p for p in petals) == 1 for F in facets)
    extensions=Counter((F ^ (1 << i),next(c for p,c in petals.items() if p & F == p)) for F in facets for i in range(18) if F & (1<<i))
    assert all(extensions[t,c] == 1 for t in triples - petals.keys() for c in range(d))
    assert not any(all((m ^ (1 << i)) in facets for i in range(18) if m & (1<<i)) for m in (mask(t) for t in combinations(range(18),5)))
    bare=len(triples)-len(petals); hit=len(facets)
    assert bare==648 and hit==216*d
    old,plus=Fraction(bare+hit,4**15),Fraction(hit,4**15)
    assert plus/old == Fraction(d,d+3)
    print(d, 'old lists',3060-len(facets)+len(petals),'bare',bare,'hitting',hit,'old weight',old,'new weight',plus,'ratio',plus/old)


if __name__ == '__main__':
    systems = steiner_partition()
    for i, sys in enumerate(systems): print(i, [''.join(str(j) for j in range(9) if t & (1<<j)) for t in sorted(sys)])
    for d in (2,3,4): verify(d,systems)
