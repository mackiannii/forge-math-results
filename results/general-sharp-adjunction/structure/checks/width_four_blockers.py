"""Enumerate blockers of the explicit 18-exterior-point lists using one-point deletions."""
from collections import Counter
from fractions import Fraction
from itertools import combinations

ROWS = (
    '012 034 135 246 056 147 257 367 238 458 168 078',
    '013 024 125 236 456 347 057 167 148 358 068 278',
    '023 014 245 346 156 127 357 067 138 058 268 478',
    '234 025 145 016 356 137 047 267 128 038 468 578',
    '123 015 345 026 146 037 247 567 048 258 368 178',
    '124 035 136 046 256 017 237 457 028 348 158 678',
    '134 235 045 126 036 027 157 467 018 248 568 378',
)
SIZE = 18
ALL = (1 << SIZE) - 1


def lists(d):
    old = set()
    facets = set()
    for start in (0, 9):
        rows = [[sum(1 << (start + int(x)) for x in t) for t in row.split()] for row in ROWS]
        for i, row in enumerate(rows):
            old.update(p | (1 << (SIZE + i % d)) for p in row)
        for x in range(9):
            for c in range(d):
                choices = rows[c::d]
                facets.update(p | (1 << (9-start+x)) for p in choices[x % len(choices)])
    for quad in combinations(range(SIZE), 4):
        mask = sum(1 << x for x in quad)
        if mask not in facets:
            old.add(mask)
    return old


def tally(d):
    old = lists(d)
    forbidden = bytearray(1 << SIZE)
    required = bytearray(1 << SIZE)
    for edge in old:
        outside, marker = edge & ALL, edge >> SIZE
        if marker:
            assert marker.bit_count() == 1
            required[outside] |= marker
        else:
            forbidden[outside] = 1
    # Subset zeta transform. At Z, record all lists whose exterior part would be missed.
    for j in range(SIZE):
        step = 1 << j
        for block in range(0, 1 << SIZE, 2 * step):
            for i in range(block, block + step):
                forbidden[i+step] |= forbidden[i]
                required[i+step] |= required[i]
    before, after = set(), set()
    for z in range(1 << SIZE):
        if forbidden[z]:
            continue
        outside = ALL ^ z
        for c in range(1 << d):
            if required[z] & ~c:
                continue
            # Deleting an exterior point must uncover an old list in both problems.
            pts = outside
            while pts:
                bit = pts & -pts
                if not forbidden[z | bit] and not (required[z | bit] & ~c):
                    break
                pts ^= bit
            if pts:
                continue
            t = outside | (c << SIZE)
            # Deleting a marker must uncover an old list or the new direction list.
            if required[z] == c:
                before.add(t)
            if c and (required[z] == c or c.bit_count() == 1):
                after.add(t)
    def size_counts(ts):
        return Counter(x.bit_count() for x in ts)
    a, b = size_counts(before), size_counts(after)
    def weight(counts):
        return sum(Fraction(count, 4**size) for size, count in counts.items())
    assert a == {15: 648+216*d} and b == {15: 216*d} and not after-before
    print(f'd={d}, lists={len(old)}, subsets={1<<(SIZE+d)}, old={dict(a)}, '
          f'after={dict(b)}, created={len(after-before)}, ratio={weight(b)/weight(a)}')


if __name__ == '__main__':
    for d in (2, 3, 4):
        tally(d)
