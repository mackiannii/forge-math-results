# A critical-support counterexample on the complement of a six-vertex path

Let the five missing edges be 01, 15, 23, 24 and 45. They form the path 0–1–5–4–2–3. The trace-one matrix in the proof is

```
       [ 6  0  1  5  2  4 ]
       [ 0  2  1  1  2  0 ]
1/24 × [ 1  1  2  0  0  2 ]
       [ 5  1  0  6  4  2 ]
       [ 2  2  0  4  4  0 ]
       [ 4  0  2  2  0  4 ].
```

Its entries sum to 3. A positive linear combination of three real rank-one Gram matrices certifies positive semidefiniteness. The color classes 01, 23 and 45 bound the Schrijver objective above by 3. Hence the matrix is optimal.

Suppose it is a convex combination of optimal matrices. Choose a summand `X` with positive coefficient. The following three column vectors lie in the kernel of the displayed matrix.

```
(-1, -1,  1, 1, 0, 0)
(-1, -3,  2, 0, 2, 0)
(-1,  1, -2, 0, 0, 2)
```

For each vector `z`, its quadratic form on the convex combination is zero. Each summand contributes a nonnegative amount. Thus its quadratic form on `X` vanishes. Positive semidefiniteness gives `X z = 0`. Symmetry, trace one, the five prescribed zeros and these three kernel equations form a linear system in the entries of `X`. The lemma `entries_on_face` gives exact rational linear combinations of its equations that certify four entries.

| Entry | Value |
| --- | ---: |
| 03 | 5/24 |
| 02 | 1/24 |
| 05 | 1/6 |
| 25 | 1/12 |

Deleting the first edge leaves the triangle 025 in the support of `X`. Its normalized clique matrix has objective 3, contradicting criticality of that support. This excludes every convex decomposition in `TargetConjecture`. The CP entry identity alone only excludes completely positive factorizations.

Theorem 2.9 of Liu and Yuan already refutes the conjecture using a six-vertex, twelve-edge graph. The present witness has ten edges, and the proof works directly on convex summands. Historical priority for this particular witness is unresolved. [Liu and Yuan, §2.2](https://arxiv.org/html/2612.01591v1#S2.SS2).

The argument also applies to every 3-colorable graph containing this ten-edge graph as a subgraph. Extend the witness by zero on the additional vertices. It remains feasible with value 3, which the coloring bounds from above. Entrywise nonnegativity forces each positive-weight summand to vanish on all zero entries of the extended matrix. Its six-vertex principal submatrix has trace one and obeys the same five zero constraints. Kernel inheritance and the four certified entries give the surviving triangle once more. `SchrijverCritical/Full.lean` (`SchrijverCritical.verified_disproof`) checks the six-vertex counterexample, and `SchrijverCritical/Family.lean` (`SchrijverCritical.family_obstruction`) formalizes the full 3-colorable obstruction family.
