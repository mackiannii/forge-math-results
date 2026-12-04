# Erdős #600(ii): Induced-Matching Construction, Multi-Apex Extensions, Random Vertex Sampling, Two-Edge Replacement, Paid & Targeted Compression, and Unconditional Obstructions

Complete, unconditional Lean `v4.28.0` / Mathlib `v4.28.0` formalization of the **induced-matching, random vertex-sampling, multi-apex telescoping, two-edge triangle replacement, same-order paid compression, and targeted cloning / obstruction framework** for **Erdős Problem #600(ii)** (Erdős 1987, Problem 11), establishing:
- exact threshold equivalence `e(n, r) = F_r(n) + 1`,
- unconditional Ruzsa–Szemerédi upper bound `ρ_r(n) → 0` (via `SimpleGraph.triangle_removal`),
- **canonical neighborhood induced-matching decomposition** of any `F_2`-admissible graph `G` (inducedness, pairwise edge-disjointness, exact partition of `G.edgeFinset`, and `2 * (canonicalMatching G v).card = G.degree v`),
- **single-apex and multi-apex induced-matching extensions** attaching `k` (resp. `t * k`) independent apices to pairwise edge-disjoint induced matchings `M : Fin k → Finset (Sym2 (Fin n))` with zero unintended triangles, exact triangle multiplicities (`1` on all new edges and uncovered old edges; `2` resp. `t + 1` on covered old edges), `F_3` (resp. `F_{t+2}`)-admissibility, and exact edge count `|E(G)| + 2 * t * ∑ |M_i|`,
- **random vertex-sampling inequality** `F_r(n + k) * choose(n, 3) ≤ choose(n + k, 3) * F_r(n)` for every `r ≥ 2`, `n ≥ 3`, `k ≥ 0`,
- **unconditional existence of infinitely many tail-density record orders** for `ρ_2`,
- **exact and proportional tail-record disproof criteria**, **exact `+1` telescoping product identity**, **direct sublinear `r = 2` disproof without tail records**, and **generalized fixed-`r` multi-apex disproof** from any constant fraction `α > 0`,
- **contrapositive necessary structural degree bound** on every small vertex subset `S` of an `F_2(n)`-extremizer at tail-record orders,
- **two-edge triangle replacement bound** `|E(G)| + 3 * Q ≤ F_2(n + k)` and its **combined sampling bound** `(|E(G)| + 3 * Q) * choose(n, 3) ≤ choose(n + k, 3) * F_2(n)`, simultaneously yielding `Q = o(F_2(n))` for `F_2(n)`-extremizers and the `1/2`-ceiling for full decompositions,
- **same-order paid compression & uniform subset cloning** (`PaidCompression.lean`): exact `F_2`-admissibility and edge count `|E(G)| - 3 * B` for compressed graphs on `n - s` vertices (`s = |S| - k`), `F_3`-admissibility of uniform vertex cloning `clonedGraph H U`, exact uniform expectation lower bound on `F_3(n)`, and conditional resolutions of Part (i) at `r = 2` (under lossless compression) and Part (ii) at `r = 2` (under `3B / m ≤ 2δ - δ^2 - ε` with `s / n ≥ δ`),
- **targeted cloning decomposition, two-population degree-imbalance amplification, spectral bounds, `F_3 ≤ 2 F_2`, and unconditional obstructions** (`TargetedCompression.lean`): exact centered quadratic decomposition of `|E(clonedGraph H U)|`, explicit `Fin 5` bowtie counterexample refuting any uniform-ceiling upper bound for targeted cloning, exact two-population cloning bound and `5/16` amplification corollary with explicit finite-sample constant `C = 3 / 4`, symmetric centered Rayleigh-quotient bounds, sharp deterministic `F_3(n) ≤ 2 * F_2(n)`, and **unconditional compression obstructions** proving `F_2(s + 1) ≤ 3 * B` and impossibility of lossless compression whenever `F_2(n) > F_2(n - s)` (or unconditionally for all `s ≥ 2`, `n ≥ 3`).

All **30 theorems** are proved **100% unconditionally** from stock Mathlib `v4.28.0`, with zero external mathematical premises, zero `sorry`s in proof modules, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Conditional Compression Theorems vs. Unconditional Obstructions

To separate conditional amplification hypotheses cleanly from what holds unconditionally, the compression results are paired directly with structural obstructions and counterexamples:

- **Conditional compression implications (`PaidCompression.lean`, Theorems 19–22):**
  - *Part (i) divergence under lossless compression (`lossless_compression_part_i_divergence`):* If sufficiently large `F_2(n)`-extremizers admit lossless compression (`B = 0`, `s ≥ 1`) and `F_2(n) / n → ∞`, then `F_3(n) - F_2(n) ≥ 2 * F_2(n) / (n - 1) → ∞`.
  - *Part (ii) disproof under paid compression (`paid_compression_part_ii_disproof`, `paid_compression_e_part_ii_disproof`):* If infinitely often an `F_2(n)`-extremizer admits admissible compression with `s / n ≥ δ ∈ (0, 1/2]` and `3B / m ≤ 2δ - δ^2 - ε`, then `F_3(n) / F_2(n)` and `e(n, 3) / e(n, 2)` cannot converge to `1`.
- **Unconditional obstructions & non-uniform witnesses (`TargetedCompression.lean`, Theorems 24, 28, 29–30):**
  - *Gluing lower bound on triangle sacrifice (`paid_compression_gluing_lower_bound`):* Gluing an `F_2(s + 1)`-extremizer onto the `(n - s)`-vertex compressed graph at a shared vertex unconditionally forces `F_2(s + 1) ≤ 3 * B` (and hence `B ≥ 1` whenever `s ≥ 2`) for every valid compression of an `F_2(n)`-extremizer with `s + 1 ≤ n`.
  - *Flatness & `s ≥ 2` impossibility for lossless compression (`lossless_compression_forces_flat_F2`):* Lossless compression (`B = 0`, `s ≥ 1`) of an `F_2(n)`-extremizer unconditionally forces `F_2(n) ≤ F_2(n - s) ≤ F_2(n - 1)` (impossible whenever `F_2(n - 1) < F_2(n)`), and lossless compression with `s ≥ 2` is unconditionally impossible at *all* orders `n ≥ 3`.
  - *Uniform cloning ceiling is not an upper bound for targeted cloning (`targeted_cloning_beats_uniform_ceiling_witness`):* Cloned edge counts can strictly exceed both the uniform `s`-subset expectation and `(1 + p)^2 * F_2(N)`, realized explicitly by the `Fin 5` bowtie (`F_2(5) = 6`, `U = {0}`, `|E(clonedGraph)| = 10 > 42 / 5` and `10 > 216 / 25`).
  - *Sharp deterministic cap (`factor_two_upper_bound`):* Every `F_3`-admissible graph has a triangle-covered `F_2`-admissible subgraph on at least half its edges (`F_3(n) ≤ 2 * F_2(n)`).

## Verified Public Theorems (`Challenge.lean` / `Solution.lean`)

All public definitions and theorem statements live in `namespace Erdos600InducedMatching`:

1. **`Erdos600InducedMatching.e_eq_sInf_erdos600Prop` (`Asymptotics.lean`):**
   Exact equivalence `e n r = sInf {k : ℕ | Erdos600Prop n k r}` for every `1 ≤ r`.
2. **`Erdos600InducedMatching.density_tendsto_zero` (`Asymptotics.lean`):**
   Unconditional `Tendsto (fun n => ρ n r) atTop (nhds 0)` for every `2 ≤ r`.
3. **`Erdos600InducedMatching.canonical_matching_is_induced_and_disjoint` (`InducedMatching.lean`):**
   Canonical neighborhood matchings of any `F_2`-admissible graph are induced, pairwise edge-disjoint, partition `G.edgeFinset`, sum to `G.edgeFinset.card`, and satisfy `2 * card = degree`.
4. **`Erdos600InducedMatching.induced_matching_extension_admissible_and_card` (`InducedMatching.lean`):**
   Single-apex extension `inducedMatchingExtension G M` has exact triangle multiplicities `1` and `2`, is `F_3`-admissible, and has exact edge count `|E(G)| + 2 * ∑ |M_i|`.
5. **`Erdos600InducedMatching.F3_ge_of_induced_matchings` (`InducedMatching.lean`):**
   Extremal corollary `G.edgeFinset.card + 2 * ∑ i : Fin k, (M i).card ≤ F (n + k) 3`.
6. **`Erdos600InducedMatching.exists_infinitely_many_tail_record_orders` (`Asymptotics.lean`):**
   Unconditionally proves `∀ N : ℕ, ∃ n ≥ N, 3 ≤ n ∧ ∀ m ≥ n, ρ m 2 ≤ ρ n 2`.
7. **`Erdos600InducedMatching.induced_matching_disproves_part_ii` (`DisproofCriterion.lean`):**
   Exact tail-record induced-matching disproof criterion for `e(m, 3) / e(m, 2) → 1`.
8. **`Erdos600InducedMatching.induced_matching_proportional_disproof` (`DisproofCriterion.lean`):**
   Proportional tail-record corollary with `k ≤ c * n` and `P ≥ (c + c^2 / 2 + δ) * F_2(n)`.
9. **`Erdos600InducedMatching.part_ii_implies_canonical_degree_bound` (`DisproofCriterion.lean`):**
   Contrapositive structural bound `∑_{v ∈ S} deg_G(v) < (2 * c + c^2 + 2 * δ) * F_2(n)` for `|S| ≤ c * n` at large tail-record orders.
10. **`Erdos600InducedMatching.random_vertex_sampling_bound` (`MultiApex.lean`):**
    Pure double-counting bound `F (n + k) r * Nat.choose n 3 ≤ Nat.choose (n + k) 3 * F n r` for every `3 ≤ n`, `2 ≤ r`, and `k : ℕ`.
11. **`Erdos600InducedMatching.multi_apex_extension_admissible_and_card` (`MultiApex.lean`):**
    Multi-apex extension `multiApexExtension G M t` (`1 ≤ t`) has exact triangle multiplicities `1` and `t + 1`, is `F_{t+2}`-admissible, and has exact edge count `|E(G)| + 2 * t * ∑ |M_i|` (with corollary `F_multi_apex_ge`).
12. **`Erdos600InducedMatching.telescoping_ratio_identity` (`MultiApex.lean`):**
    Exact `+1` telescoping identity `∏ j ∈ Finset.range t, (e m (j + 3) : ℝ) / (e m (j + 2) : ℝ) = (F m (t + 2) + 1) / (F m 2 + 1)`.
13. **`Erdos600InducedMatching.sublinear_cover_disproves_part_ii_r2` (`MultiApex.lean`):**
    Direct `r = 2` disproof criterion from sublinear covers `k ≤ η * n` with `|E(G)| + 2 * P ≥ (1 + ε) * F_2(n)` — no tail-record hypothesis needed.
14. **`Erdos600InducedMatching.generalized_fixed_r_multi_apex_disproof` (`MultiApex.lean`):**
    Generalized fixed-`r` multi-apex disproof criterion: any positive constant fraction `α > 0` with `k ≤ η * n` and `P ≥ α * F_2(n)` disproves `e(m, r + 1) / e(m, r) → 1` for some fixed `r ≥ 2`.
15. **`Erdos600InducedMatching.two_edge_triangle_replacement_bound` (`MultiApex.lean`):**
    Deleting the third edge of each multi-covered triangle and extending along the two covered edges yields an `F_2`-admissible graph on `Fin (n + k)`, proving `|E(G)| + 3 * Q ≤ F_2(n + k)`.
16. **`Erdos600InducedMatching.extremizer_multi_covered_triangles_bound` (`MultiApex.lean`):**
    Combined replacement and sampling bound `(|E(G)| + 3 * Q) * choose(n, 3) ≤ choose(n + k, 3) * F_2(n)`, giving both `Q = o(F_2(n))` on extremizers and the `1/2`-ceiling on full decompositions.
17. **`Erdos600InducedMatching.compressed_cap_one_admissible_and_card` (`PaidCompression.lean`):**
    Vertex deletion `S`, intact-triangle retention, and `k`-apex restoration of orphaned edges along induced pairwise edge-disjoint matchings `M` produce an `F_2`-admissible graph `compressedGraph G S M` on `|V| - |S| + k` vertices with `|E(G)| - 3 * B` edges.
18. **`Erdos600InducedMatching.uniform_subset_cloning_admissible_and_avg` (`PaidCompression.lean`):**
    Duplicating every vertex in an `s`-subset `U ⊆ W` of an `F_2`-admissible graph `H` gives an `F_3`-admissible graph `clonedGraph H U` (`1 ≤ commonNeighbors ≤ 2`), exact edge count `∑ e, cloneEdgeWeight U e`, exact uniform `s`-subset sum, and cleared-denominator bound on `F (N + s) 3`.
19. **`Erdos600InducedMatching.paid_compression_bound` (`PaidCompression.lean`):**
    Real and cleared-denominator `F_3(n)` lower bounds from any `(N = n - s)`-vertex `F_2`-admissible graph with `m - 3 * B` edges.
20. **`Erdos600InducedMatching.lossless_compression_part_i_divergence` (`PaidCompression.lean`):**
    Conditional Part (i) resolution at `r = 2`: eventual lossless compression (`B = 0`, `s ≥ 1`) plus `F_2(n) / n → ∞` yields `F_3(n) - F_2(n) ≥ 2 * F_2(n) / (n - 1) → ∞`.
21. **`Erdos600InducedMatching.paid_compression_part_ii_disproof` (`PaidCompression.lean`):**
    Conditional Part (ii) disproof at `r = 2`: infinitely many compressions with `s / n ≥ δ ∈ (0, 1/2]` and `3 * B / m ≤ 2 * δ - δ^2 - ε` imply `¬ Tendsto (fun n => (F n 3 : ℝ) / (F n 2 : ℝ)) atTop (nhds 1)`.
22. **`Erdos600InducedMatching.paid_compression_e_part_ii_disproof` (`PaidCompression.lean`):**
    Threshold corollary `¬ Tendsto (fun n => (e n 3 : ℝ) / (e n 2 : ℝ)) atTop (nhds 1)` under the same hypotheses.
23. **`Erdos600InducedMatching.targeted_cloning_quadratic_decomp` (`TargetedCompression.lean`):**
    Exact centered decomposition `∑ v, x v = 0` and `|(clonedGraph H U).edgeFinset| = (1 + p)^2 * m + (1 + p) * ∑ d_v x_v + (1 / 2) * quadA H x`.
24. **`Erdos600InducedMatching.targeted_cloning_beats_uniform_ceiling_witness` (`TargetedCompression.lean`):**
    Explicit `Fin 5` bowtie graph (`F 5 2 = 6`) cloned at `U = {0}` achieves `10` edges, strictly exceeding both the uniform expectation `42 / 5` and `(1 + p)^2 * F 5 2 = 216 / 25`.
25. **`Erdos600InducedMatching.two_population_imbalance_bound` (`TargetedCompression.lean`):**
    Exact balanced two-population cloning bound on `F (3 * h) 3` for any `s₁ + s₂ = h` (`2 ≤ h`).
26. **`Erdos600InducedMatching.two_population_five_sixteenths_bound` (`TargetedCompression.lean`):**
    Explicit finite-constant amplification corollary `(F (3 * h) 3 : ℝ) ≥ (9 / 4) * m + (5 / 16) * D^2 / m - (3 / 4) * m / (h - 1)` (`C = 3 / 4`).
27. **`Erdos600InducedMatching.centered_rayleigh_cloning_bound` (`TargetedCompression.lean`):**
    Exact centered norm identity `∑ v, x v ^ 2 = p * (1 - p) * N` together with symmetric Rayleigh-quotient upper and lower bounds on `|(clonedGraph H U).edgeFinset|`.
28. **`Erdos600InducedMatching.factor_two_upper_bound` (`TargetedCompression.lean`):**
    Unconditional deterministic inequality `F n 3 ≤ 2 * F n 2` for every `n : ℕ`.
29. **`Erdos600InducedMatching.paid_compression_gluing_lower_bound` (`TargetedCompression.lean`):**
    Unconditional gluing obstruction: for every valid compression of an `F_2(n)`-extremizer with `s + 1 ≤ n`, `F (s + 1) 2 ≤ 3 * B` (and `2 ≤ s → 1 ≤ B`).
30. **`Erdos600InducedMatching.lossless_compression_forces_flat_F2` (`TargetedCompression.lean`):**
    Unconditional lossless obstruction: `B = 0` and `1 ≤ s` imply `F n 2 ≤ F (n - s) 2 ≤ F (n - 1) 2`, and `3 ≤ n → 2 ≤ s → False`.

## Modules

- [`Challenge.lean`](Challenge.lean) — Standalone specification of all definitions and all 30 target theorem statements (`621` lines; `sorry` placeholders only).
- [`Defs.lean`](Defs.lean) — Shared verbatim definitions and core graph/common-neighbor helpers compiled under `warningAsError = true`.
- [`Asymptotics.lean`](Asymptotics.lean) — Proofs of `e_eq_sInf_erdos600Prop`, `three_le_F`, `density_tendsto_zero`, and `exists_infinitely_many_tail_record_orders`.
- [`InducedMatching.lean`](InducedMatching.lean) — Proofs of `canonical_matching_is_induced_and_disjoint`, `induced_matching_extension_admissible_and_card`, and `F3_ge_of_induced_matchings`.
- [`DisproofCriterion.lean`](DisproofCriterion.lean) — Proofs of `induced_matching_disproves_part_ii`, `induced_matching_proportional_disproof`, and `part_ii_implies_canonical_degree_bound`.
- [`MultiApex.lean`](MultiApex.lean) — Proofs of `random_vertex_sampling_bound`, `multi_apex_extension_admissible_and_card`, `F_multi_apex_ge`, `telescoping_ratio_identity`, `sublinear_cover_disproves_part_ii_r2`, `generalized_fixed_r_multi_apex_disproof`, `two_edge_triangle_replacement_bound`, and `extremizer_multi_covered_triangles_bound`.
- [`PaidCompression.lean`](PaidCompression.lean) — Proofs of `compressed_cap_one_admissible_and_card`, `uniform_subset_cloning_admissible_and_avg`, `paid_compression_bound`, `lossless_compression_part_i_divergence`, `paid_compression_part_ii_disproof`, and `paid_compression_e_part_ii_disproof`.
- [`TargetedCompression.lean`](TargetedCompression.lean) — Proofs of `targeted_cloning_quadratic_decomp`, `targeted_cloning_beats_uniform_ceiling_witness`, `two_population_imbalance_bound`, `two_population_five_sixteenths_bound`, `centered_rayleigh_cloning_bound`, `factor_two_upper_bound`, `paid_compression_gluing_lower_bound`, and `lossless_compression_forces_flat_F2`.
- [`Solution.lean`](Solution.lean) — Top-level export module.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`verify.sh`](verify.sh), [`VERIFICATION_REPORT.md`](VERIFICATION_REPORT.md) — Verification configuration, Palomar metadata, and reproducible audit report.

## Reproducible Verification

```bash
bash verify.sh
```
