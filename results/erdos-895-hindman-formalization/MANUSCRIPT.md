# Complete Unconditional Lean 4 Formalization of Erdős Problem #895 (Finite-Dimensional Independent Hindman Sets)

**Author:** Mack Ianni (with AI-assisted formalization; see [AI_DISCLOSURE.md](../../AI_DISCLOSURE.md))  
**Date:** 2026-12-03  
**Formal Artifact:** [`Challenge.lean`](Challenge.lean), [`MillikenTaylor.lean`](MillikenTaylor.lean), [`TriangleGadget.lean`](TriangleGadget.lean), [`Compactness.lean`](Compactness.lean), [`Solution.lean`](Solution.lean)

---

## 1. Epistemic Scope & Prior-Art Attribution

**Important Notice:** This work does **not** claim original mathematical resolution of an open problem. The finite-dimensional theorem formalized here was established in strictly greater generality (for all $K_m$-free graphs, $m \ge 3$) in 1998:

1. **Base case ($k = 2$, Schur triples $\{a, b, a+b\}$):** Posed by Erdős and Hajnal (1995); quantitatively verified for all $n \ge 18$ via SAT by Barber and formalized in Lean 4 by `plby/lean-proofs` (`Erdos895.lean`).
2. **Finite-dimensional arbitrary-$k$ Hindman variant (`Erdos895.erdos_895.variants.hindman`):** Established in full generality for all $K_m$-free graphs ($m \ge 3$) by **T. Łuczak, V. Rödl, and T. Schoen (1998)**, *"Independent finite sums in graphs defined on the natural numbers"*, *Discrete Mathematics* 181, 289–294, **Theorem 5** (`doi:10.1016/S0012-365X(97)00064-2`), and corroborated in **D. S. Gunderson, I. Leader, H. J. Prömel, and V. Rödl (2003)**, *"Independent Deuber sets in graphs on the natural numbers"*, *J. Combin. Theory Ser. A* 103(2), 305–322, Section 2 (`doi:10.1016/S0097-3165(03)00100-6`).
3. **Infinite-dimensional Hindman variant ($\mathrm{FS}(A)$ for infinite $A \subseteq \mathbb{Z}^+$):** **False** — disproved by **W. A. Deuber, D. S. Gunderson, N. Hindman, and D. Strauss (1997)**, *"Independent finite sums for $K_m$-free graphs"*, *J. Combin. Theory Ser. A* 78(2), 171–198 (`doi:10.1006/jcta.1996.2760`), who constructed a triangle-free graph on $\mathbb{Z}^+$ with no infinite independent finite-sums set.

Because both `erdosproblems.com/895` and `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/895.lean`) still listed `erdos_895.variants.hindman` as `open` as of 2026-12-03, our contribution is twofold:
- A **complete, unconditional Lean 4.28.0 formalization** of `Erdos895.erdos_895.variants.hindman` (including a standalone Galvin–Glazer ultrafilter formalization of the Infinite Milliken–Taylor Theorem, not yet present in stock Mathlib `v4.28.0`);
- A **database and bibliography correction** restoring accurate attribution to Łuczak–Rödl–Schoen (1998) and clearly separating the proved finite-dimensional theorem from the disproved infinite-dimensional variant.

---

## 2. Architecture of the Formalized Proof

We prove `Erdos895.erdos_895.variants.hindman` in four completely decoupled Lean 4 modules with zero staged hypotheses and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):

### 2.1 Tychonoff Compactness Bridge (`Compactness.lean`, 163 lines)
`Erdos895Proof.compactness_to_infinite_graph` reduces the finitary `Filter.atTop` statement on `Set.Icc 1 n` to the infinite graph statement on $\mathbb{N}$:
> For every $K_3$-free graph $G$ on $\mathbb{N}$ and every $k \in \mathbb{N}$, there exist strictly increasing $a_1 < \dots < a_k$ ($a_i \ge 1$) such that $\{\sum_{i \in S} a_i : \emptyset \neq S \subseteq \mathrm{Fin}\, k\}$ is independent in $G$.

If no threshold $N(k)$ existed, we obtain counterexamples $G_m$ on $\{1, \dots, n_m\}$ with $n_m \ge m$. Encoding edge indicators as maps $f_m : \mathbb{N} \times \mathbb{N} \to \mathrm{Bool}$ and applying Tychonoff compactness of the product topology (`isCompact_univ.exists_clusterPt`) yields a cluster point $g : \mathbb{N} \times \mathbb{N} \to \mathrm{Bool}$ defining an infinite $K_3$-free limit graph $G_\infty$ whose finite subgraphs agree with infinitely many $G_m$, yielding a contradiction.

### 2.2 Galvin–Glazer Ultrafilter Formalization of Infinite Milliken–Taylor (`MillikenTaylor.lean`, 684 lines)
1. **Idempotent tail ultrafilter:** Equipping `Finset ℕ` with union (`UnionFinset`) and taking the compact subsemigroup $S = \bigcap_{N \in \mathbb{N}} \{U \in \beta(\mathrm{Finset}\, \mathbb{N}) : \{F \neq \emptyset : \forall x \in F,\, N < x\} \in U\}$ via Mathlib's compact-semigroup idempotency (`exists_idempotent_of_compact_t2_of_continuous_mul_left`, via `Mathlib.Combinatorics.Hindman`), we obtain an idempotent ultrafilter $p$ supported on arbitrarily high nonempty finite subsets of $\mathbb{N}$.
2. **Iterated block quantifier (`Large`):** Defines the $r$-fold ultrafilter quantifier $\mathrm{Large}(r, P)$ inductively over ordered $r$-tuples $(A_0 < \dots < A_{r-1})$ of nonempty finite sets of $\mathbb{N}$, proving finite-partition regularity (`large_partition`) and idempotent block splitting.
3. **Infinite Milliken–Taylor (`milliken_taylor`) and simultaneous homogenization (`iterated_milliken_taylor`):** For any $r \ge 1$ and finite coloring of ordered $r$-tuples of nonempty finite blocks, extracts an infinite ordered sequence $B_0 < B_1 < \dots$ whose finite-union $r$-tuples are monochromatic; iterating over all lengths $2 \le r \le k$ and all $3^r$ overlap patterns $c : \mathrm{Fin}\, r \to \mathrm{Fin}\, 3$ yields an infinite ordered block sequence $B : \mathbb{N} \to \mathrm{Finset}\, \mathbb{N}$ and a deterministic predicate $P(r, c)$ governing adjacency between binary block sums:
   $$G.\mathrm{Adj}\!\left(\sum_{x \in \bigcup_{t: c(t) \in \{0,2\}} A_t} 2^x,\; \sum_{x \in \bigcup_{t: c(t) \in \{1,2\}} A_t} 2^x\right) \iff P(r, c)$$
   for every ordered $r$-tuple $A_0 < \dots < A_{r-1}$ of nonempty finite unions of blocks from $B$.

### 2.3 Binary Block Encoding, Run Compression, and Universal Transitive-Triangle Gadget (`TriangleGadget.lean`, 1033 lines)
Given an ordered sequence $B_0 < B_1 < \dots$ of nonempty finite subsets of $\mathbb{N}$, define the binary generators
$$a_i := \sum_{x \in B_i} 2^x \qquad (i \in \mathrm{Fin}\, k).$$
Because the blocks $B_i$ are pairwise disjoint and ordered, binary carries never occur (`binary_block_sums_properties`): for every nonempty $S \subseteq \mathrm{Fin}\, k$, $\sum_{i \in S} a_i = \sum_{x \in \bigcup_{i \in S} B_i} 2^x$.

For any two distinct nonempty subsets $S, T \subseteq \mathrm{Fin}\, k$, scan $i = 0, \dots, k-1$, drop positions outside $S \cup T$, assign color $c_0 = (1,0)$ if $i \in S \setminus T$, $c_1 = (0,1)$ if $i \in T \setminus S$, and $c_2 = (1,1)$ if $i \in S \cap T$, and merge consecutive runs of the same color (`subset_pair_run_compression`). This produces a **reduced pattern** $w \in \{c_0, c_1, c_2\}^r$ ($r \ge 1$, adjacent entries distinct, and either $r \ge 2$ or $w = [c_2]$) together with an ordered $r$-tuple of finite-union blocks $A_0 < \dots < A_{r-1}$ realizing $(S, T)$.

**Universal Closed-Form Transitive-Triangle Gadget (`gadget` & `gadget_eval_eq`):**
Define six atomic boolean triples $T_{111}, T_{110}, T_{100}, T_{011}, T_{001}, T_{010} \in \{0,1\}^3$ and four short motifs:
$$C_0 = [T_{100}, T_{010}, T_{001}], \quad O_0 = [T_{010}, T_{100}], \quad C_1 = [T_{001}, T_{010}, T_{100}], \quad O_1 = [T_{010}, T_{001}].$$
A structurally recursive function $\Phi = \texttt{gadget} : \mathrm{List}\, \{c_0, c_1, c_2\} \to \mathrm{List}\, \{0,1\}^3$ maps every valid reduced pattern $w$ to a finite sequence of boolean triples of length $O(|w|)$ such that **all three pairwise projections** $(u, v)$, $(v, w)$, and $(u, w)$ — after deleting $(0,0)$ entries and deduplicating adjacent identical colors — evaluate identically to $w$:
$$\mathrm{eval}_{UV}(\Phi(w)) = \mathrm{eval}_{VW}(\Phi(w)) = \mathrm{eval}_{UW}(\Phi(w)) = w.$$
Evaluating the three boolean coordinate masks on the first $|\Phi(w)|$ blocks of $B$ produces three distinct binary block sums $x_U, x_V, x_W \in \mathbb{N}$ whose pairwise support-overlap patterns all compress to $w$. If $P(r, w)$ held, Milliken–Taylor homogeneity would force all three pairs $\{x_U, x_V\}, \{x_V, x_W\}, \{x_U, x_W\}$ to be edges of $G$, forming a triangle and contradicting $G.\mathrm{CliqueFree}\, 3$ (`reduced_pattern_forces_triangle`). Therefore $P(r, w)$ is false for every valid reduced pattern $w$, so $\mathrm{FS}(a_0, \dots, a_{k-1})$ is an independent set (`Solution.lean`).

---

## 3. Proof-Mechanism Comparison Against Prior Literature

| Dimension | Łuczak–Rödl–Schoen (1998, Thm 5) & Gunderson et al. (2003, §2) | This Lean 4 Formalization |
| --- | --- | --- |
| **Theorem Generality** | **Strictly stronger:** all $K_m$-free graphs ($m \ge 3$) on $\mathbb{Z}^+$; extended to Deuber $(m,p,c)$-sets in Gunderson et al. (2003). | $K_3$-free ($m = 3$) special case (`Erdos895.erdos_895.variants.hindman`), arbitrary finite $k$. |
| **Core Ramsey Engine** | Crossref reference list of LRS (1998) explicitly cites Furstenberg (1989, idempotents in compact semigroups), Milliken (1975), and Taylor (1976). | Same core architecture: Galvin–Glazer idempotent ultrafilter on $(\mathrm{Finset}\, \mathbb{N}, \cup)$ + iterated Milliken–Taylor + Tychonoff compactness. |
| **Clique-Forcing Step** | Handles arbitrary $K_m$-free graphs (exact internal proof text of LRS 1998 is behind Elsevier paywall; we do not assert novelty of the clique-forcing idea without inspecting the 1998 full text). | Explicit, closed-form recursive 3-coordinate boolean triple transducer $\Phi = \texttt{gadget}$ forcing a transitive triangle for every reduced overlap pattern $w$ simultaneously in $O(|w|)$ blocks. |
| **Formalization Status** | Informal journal papers; prior Lean 4 formalizations exist for the base $k = 2$ case (`plby/lean-proofs`) and for `erdos_895.variants.hindman` (`lefttosolve2/open-math-agents` PR #3096, `DavidLi-Waibibabo`, 2026-11-27). Stock Mathlib `v4.28.0` formalizes Hindman's theorem (`Mathlib.Combinatorics.Hindman`) but not Milliken–Taylor. | Independent rediscovery & modular Lean 4.28.0 formalization (`0 sorry`, standard axioms only, `lean4checker --fresh` exit `0`), with Infinite Milliken–Taylor packaged separately as a reusable library (`results/milliken-taylor-lean4/`). |

**Honest Assessment of Distinctness:** At the high level, our proof uses the same Milliken–Taylor / compact-semigroup Ramsey architecture already referenced by Łuczak, Rödl, and Schoen (1998), proves a strictly narrower graph-theoretic scope ($m = 3$ vs. general $K_m$-free), and follows an earlier Lean 4 formalization of `erdos_895.variants.hindman` merged on 2026-11-27 (`lefttosolve2/open-math-agents` PR #3096). Because the full text of Łuczak–Rödl–Schoen (1998) could not be read line-by-line during this audit (paywalled), we make **no claim of mathematical novelty or first formalization** — we publish this cleanly as an **independent rediscovery, modular Lean 4 formalization, and database-correction record** (while packaging our standalone Galvin–Glazer Infinite Milliken–Taylor library separately in `results/milliken-taylor-lean4/`).
