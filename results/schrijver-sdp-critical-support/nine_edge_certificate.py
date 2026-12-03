"""Verify the rational data in nine-edge-certificate.md by integer arithmetic."""
from itertools import combinations

rows = [(3, 0, 0), (0, 3, 3), (0, 3, 0), (3, 0, 3), (1, 1, -1), (2, 2, 4)]
gram = [[sum(x * y for x, y in zip(a, b)) for b in rows] for a in rows]
assert sum(gram[i][i] for i in range(6)) == 81
assert sum(map(sum, gram)) == 243
assert all(min(row) >= 0 for row in gram)
edges = {(i, j) for i, j in combinations(range(6), 2) if gram[i][j] > 0}
assert edges == {(0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 5)}
assert all(i // 2 != j // 2 for i, j in edges)
triangles = [t for t in combinations(range(6), 3) if all(e in edges for e in combinations(t, 2))]
assert triangles and all(4 not in t for t in triangles)
assert gram[4][4] * 27 == 81
print('trace=81, sum=243, edges=9, distinguished vertex=4, triangles=', triangles)
