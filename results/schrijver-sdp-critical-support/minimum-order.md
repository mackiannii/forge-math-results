# Six is the minimum order of a Chung–Richardson counterexample

Write σ(G) for the trace-one Schrijver maximum on the complement of G. A feasible matrix is a real, positive semidefinite, entrywise nonnegative matrix of trace one that vanishes on distinct nonadjacent pairs. Its objective is the sum of all its entries. A support retains all vertices. It is σ(G)-critical when it has value σ(G) and deleting any one of its edges reduces that value.

**Theorem.** Every graph on at most five vertices satisfies the optimal-matrix decomposition conjecture. Some graph on six vertices violates it.

**Coloring lemma.** Suppose G has a proper coloring with q ≥ 2 nonempty classes and σ(G) = q. If at most two classes have size greater than one, every optimal matrix is a convex combination of normalized q-clique matrices.

Take Gram vectors aᵥ for an optimum X and write gᵢ for their sum in color class i. Distinct vectors in a color class are orthogonal. Hence Σᵢ‖gᵢ‖² = tr X = 1. Its objective is ‖Σᵢgᵢ‖² = q. The identity

    q Σᵢ‖gᵢ‖² − ‖Σᵢgᵢ‖² = Σᵢ<ⱼ ‖gᵢ − gⱼ‖²

gives gᵢ = g for all i. Designate two classes U and V so that the other classes are singletons S. A singleton vertex has Gram vector g. Put pᵤᵥ = ⟨aᵤ, aᵥ⟩ ≥ 0 for u ∈ U, v ∈ V. Its row sum is ⟨aᵤ,g⟩ = ‖aᵤ‖². Its column sum is ‖aᵥ‖². Their total is ‖g‖². Comparing entries gives

    X = Σᵤᵥ pᵤᵥ 1_{S∪{u,v}} 1_{S∪{u,v}}ᵀ.

If pᵤᵥ > 0, all entries on this q-set are positive, so the set is a clique. Taking traces shows Σ q pᵤᵥ = 1. Each normalized q-clique matrix attains objective q and has critical support. Indeed K_q minus one edge is (q−1)-colorable, and its value is therefore at most q−1. Isolates in the support preserve this upper bound. This proves the lemma.

**Graphs of order at most five.** For an edgeless graph all feasible matrices are diagonal and have the same empty, critical support. At order zero there is no feasible trace-one matrix. A bipartite graph with an edge has σ = 2 by the edge and its bipartition. Apply the lemma with q = 2. A triangle-free graph on at most five vertices that is not bipartite must be a chordless five-cycle. It has σ(C₅) > 2. For example, the trace-one feasible matrix (I + 3A(C₅)/5)/5 has objective 11/5. Its eigenvalues are (1 + (6/5)cos(2πk/5))/5 for k = 0,…,4 and are positive, since the smallest adjacency eigenvalue is −(1+√5)/2 > −5/3. Every proper spanning subgraph of C₅ is bipartite. An optimizer therefore uses every edge, and its support is critical.

If G has clique number three, G is 3-colorable. Otherwise take a vertex-minimal subgraph requiring four or more colors. Each vertex has degree at least three, since a 3-coloring after deletion could extend across any vertex of smaller degree. On at most four vertices this forces K₄. On five vertices its complement has maximum degree one. The missing edges form a matching. To preclude K₄ the matching needs two edges, and their pairs plus the remaining singleton give a 3-coloring, a contradiction. When the clique number is four, at most one vertex lies outside a maximum clique. It can reuse a clique color at a nonneighbor. Clique number five gives the complete graph. In each case q = ω(G) = χ(G) forces σ(G) = q. With at most five vertices and q ≥ 3, at most two color classes can have more than one vertex. Apply the coloring lemma. This completes the lower bound. Liu–Yuan's K₂,₂,₂, or `SchrijverCritical.verified_disproof` (`SchrijverCritical/Full.lean`) on the complement of P₆, gives the upper bound.

**Verification and priority.** The lower bound above is a written proof. The six-vertex witness in `SchrijverCritical/Full.lean` is machine-checked. The earlier refutation is [Liu and Yuan, Theorem 2.9](https://arxiv.org/html/2612.01591v1#S2.SS2). The original formulation is [Chung and Richardson, Conjecture 5.7](https://fanchung.ucsd.edu/wp/sigma.pdf). Neither cited theorem states the minimum-order classification. Priority beyond these sources remains unresolved.
