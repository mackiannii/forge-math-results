"""Verify local components used to reconstruct the subfield-circle design."""
from collections import Counter, defaultdict

from quadruple_witness import steiner_partition


def faces(facet):
    return [facet ^ bit for bit in (1 << i for i in range(18)) if facet & bit]


def template_facets(systems, d):
    result = set()
    for side in range(2):
        for apex in range(9):
            for color in range(d):
                choices = systems[color::d]
                for block in choices[apex % len(choices)]:
                    result.add((1 << (9 * side + apex)) | (block << (9 * (1-side))))
    return result


def components(facets):
    through_face = defaultdict(set)
    for facet in facets:
        for face in faces(facet):
            through_face[face].add(facet)
    unseen = set(facets)
    while unseen:
        stack = [unseen.pop()]
        component = set()
        while stack:
            facet = stack.pop()
            component.add(facet)
            for face in faces(facet):
                new = through_face[face] & unseen
                unseen.difference_update(new)
                stack.extend(new)
        yield component


systems = steiner_partition()
for d in (2, 3, 4):
    facets = template_facets(systems, d)
    parts = list(components(facets))
    assert len(parts) == 2 and len(facets) == 216 * d
    halves = []
    for part in parts:
        assert len(part) == 108 * d
        degrees = [sum(bool(facet & (1 << i)) for facet in part) for i in range(18)]
        assert Counter(degrees) == {12 * d: 9, 36 * d: 9}
        halves.append({i for i in range(18) if degrees[i] == 12 * d})
    assert {frozenset(half) for half in halves} == {frozenset(range(9)), frozenset(range(9,18))}
    print(f'd={d}, components=2, individual size={108*d}, support=18, degrees={12*d},{36*d}')
