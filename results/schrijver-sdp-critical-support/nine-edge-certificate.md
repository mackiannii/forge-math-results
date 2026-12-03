# A six-vertex nine-edge spectral counterexample

Number the vertices from 0 to 5. Take the graph with nine edges

    03, 04, 05, 12, 13, 15, 24, 25, 35.

Let X = UUᵀ/81 for the following integer matrix U. Its rows, in vertex order, are

    3  0  0
    0  3  3
    0  3  0
    3  0  3
    1  1 −1
    2  2  4

The numerator of X is

     9   0   0   9   3   6
     0  18   9   9   0  18
     0   9   9   0   3   6
     9   9   0  18   0  18
     3   0   3   0   3   0
     6  18   6  18   0  24

Its trace and sum of entries are 81 and 243. Thus X is positive semidefinite, entrywise nonnegative, trace one, supported on the graph, and has objective 3. The pairs {0,1}, {2,3}, {4,5} properly color the graph. Every feasible matrix has objective at most 3. Indeed, sum its Gram vectors separately in each color class. Their squared norms sum to the trace, because Gram vectors in each class are orthogonal. Cauchy–Schwarz bounds the squared norm of the sum by three times this trace. Hence σ(G) = 3 and X is optimal.

Every triangle-free spanning subgraph H has σ(H) < 3. If H is bipartite the same coloring argument gives σ(H) ≤ 2. Otherwise it contains an induced five-cycle. The sixth vertex has an independent set of at most two neighbors on the cycle. These neighbors have a common neighbor on the cycle (choose a neighbor of the unique neighbor, or any cycle vertex, for zero or one). This maps H homomorphically to C₅. At the cycle positions j take pⱼ = (cos(4πj/5), sin(4πj/5)), assigning each vertex of H the vector of its image. The resulting Gram matrix M has diagonal one and entry −c on every edge of H, where c = cos(π/5) > 1/2. For every feasible Y supported on H, positivity gives 0 ≤ tr(MY) = 1 − c(ΣYᵢⱼ − 1). Thus σ(H) ≤ 1 + 1/c < 3. This reproduces the six-vertex triangle-free argument in [Liu and Yuan, proof of Theorem 2.9(ii)](https://arxiv.org/html/2612.01591v1#S2.SS2).

Consequently every optimal matrix with critical support has a triangle in its support. An extra support edge outside that triangle could be deleted while leaving the normalized clique matrix of that triangle feasible, still of objective 3. This would contradict criticality. Thus a critical optimal support is precisely one triangle with the other vertices isolated.

For an optimal matrix on that support, let t denote its total diagonal mass on the triangle. Its objective is at most 3t + (1−t), by the three-vector Cauchy–Schwarz bound on that triangle and the diagonal form on its isolated vertices. Objective 3 therefore forces t = 1. Vertex 4 belongs to no triangle in G, since its neighbors 0 and 2 are nonadjacent. Every critical-support optimal matrix therefore has zero at entry (4,4). The displayed X has X₄₄ = 1/27. It cannot be a convex combination of critical-support optimal matrices. This refutes Chung and Richardson's Conjecture 5.7 on this graph. [Original conjecture](https://fanchung.ucsd.edu/wp/sigma.pdf)

The nine-edge witness also gives an optimal matrix outside the completely positive cone. In any decomposition into entrywise nonnegative rank-one terms, the vector of every nonzero term must be supported on a clique. To reach objective three, every such vector must attain equality in the inequality (Σxᵢ)² ≤ 3‖x‖². Its support is then a triangle. This would again give X₄₄ = 0.

The accompanying `nine_edge_certificate.py` checks the Gram arithmetic, coloring, edge list, and the absence of vertex 4 from any triangle using integer calculations. The structural reduction to triangular critical supports is a written proof. The separate Lean theorem `SchrijverCritical.verified_disproof` (`SchrijverCritical/Full.lean`) uses a ten-edge witness. The nine-edge certificate supplies an upper bound on the minimum number of edges needed.
