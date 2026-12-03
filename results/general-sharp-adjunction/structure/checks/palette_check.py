"""Independent exact subset checks for the minimum-palette theorem."""
from fractions import Fraction
from itertools import combinations


def subsets(n, k):
    return [sum(1 << x for x in t) for t in combinations(range(n), k)]


def minimal_hits(family, n):
    hits = {m for m in range(1 << n) if all(m & edge for edge in family)}
    return [m for m in hits if not any((m ^ (1 << i)) in hits for i in range(n) if m & (1 << i))]


def sharp(family, s, d, n):
    dmask = (1 << d) - 1
    weight = lambda h: sum((Fraction(1, s**m.bit_count()) for m in h), Fraction())
    return weight(minimal_hits(family + [dmask], n)) / weight(minimal_hits(family, n)) == Fraction(d, s + d - 1)


for s,d,n in ((2,2,4),(3,2,5)):
    edges = subsets(n,s)
    count = sum(sharp([e for j,e in enumerate(edges) if i & (1 << j)],s,d,n) for i in range(1 << len(edges)))
    print(f's={s}, d={d}, palette={n}: {count}/{1 << len(edges)} families attain the bound')
    assert (count > 0) == (s == d)
