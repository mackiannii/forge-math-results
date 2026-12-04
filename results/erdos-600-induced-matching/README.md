# Erdős #600(ii): Induced-Matching Construction, Multi-Apex Extensions, Random Vertex Sampling, Two-Edge Replacement, and Disproof Criteria

Complete, unconditional Lean `v4.28.0` / Mathlib `v4.28.0` formalization of the **induced-matching, random vertex-sampling, multi-apex telescoping, and two-edge triangle replacement framework** for **Erdős Problem #600(ii)** (Erdős 1987, Problem 11), establishing:
- exact threshold equivalence `e(n, r) = F_r(n) + 1`,
- unconditional Ruzsa–Szemerédi upper bound `ρ_r(n) → 0` (via `SimpleGraph.triangle_removal`),
- **canonical neighborhood induced-matching decomposition** of any `F_2`-admissible graph `G` (inducedness, pairwise edge-disjointness, exact partition of `G.edgeFinset`, and `2 * (canonicalMatching G v).card = G.degree v`),
- **single-apex and multi-apex induced-matching extensions** attaching `k` (resp. `t * k`) independent apices to pairwise edge-disjoint induced matchings `M : Fin k → Finset (Sym2 (Fin n))` with zero unintended triangles, exact triangle multiplicities (`1` on all new edges and uncovered old edges; `2` resp. `t + 1` on covered old edges), `F_3` (resp. `F_{t+2}`)-admissibility, and exact edge count `|E(G)| + 2 * t * ∑ |M_i|`,
- **random vertex-sampling inequality** `F_r(n + k) * choose(n, 3) ≤ choose(n + k, 3) * F_r(n)` for every `r ≥ 2`, `n ≥ 3`, `k ≥ 0`,
- **unconditional existence of infinitely many tail-density record orders** for `ρ_2`,
- **exact and proportional tail-record disproof criteria**, **exact `+1` telescoping product identity**, **direct sublinear `r = 2` disproof without tail records**, and **generalized fixed-`r` multi-apex disproof** from any constant fraction `α > 0`,
- **contrapositive necessary structural degree bound** on every small vertex subset `S` of an `F_2(n)`-extremizer at tail-record orders,
- **two-edge triangle replacement bound** `|E(G)| + 3 * Q ≤ F_2(n + k)` and its **combined sampling bound** `(|E(G)| + 3 * Q) * choose(n, 3) ≤ choose(n + k, 3) * F_2(n)`, simultaneously yielding `Q = o(F_2(n))` for `F_2(n)`-extremizers and the `1/2`-ceiling for full decompositions.

All **16 theorems** are proved **100% unconditionally** from stock Mathlib `v4.28.0`, with zero external mathematical premises, zero `sorry`s in proof modules, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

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

## Modules

- [`Challenge.lean`](Challenge.lean) — Standalone specification of all definitions and all 16 target theorem statements (`287` lines; `sorry` placeholders only).
- [`Defs.lean`](Defs.lean) — Shared verbatim definitions and core graph/common-neighbor helpers compiled under `warningAsError = true`.
- [`Asymptotics.lean`](Asymptotics.lean) — Proofs of `e_eq_sInf_erdos600Prop`, `three_le_F`, `density_tendsto_zero`, and `exists_infinitely_many_tail_record_orders`.
- [`InducedMatching.lean`](InducedMatching.lean) — Proofs of `canonical_matching_is_induced_and_disjoint`, `induced_matching_extension_admissible_and_card`, and `F3_ge_of_induced_matchings`.
- [`DisproofCriterion.lean`](DisproofCriterion.lean) — Proofs of `induced_matching_disproves_part_ii`, `induced_matching_proportional_disproof`, and `part_ii_implies_canonical_degree_bound`.
- [`MultiApex.lean`](MultiApex.lean) — Proofs of `random_vertex_sampling_bound`, `multi_apex_extension_admissible_and_card`, `F_multi_apex_ge`, `telescoping_ratio_identity`, `sublinear_cover_disproves_part_ii_r2`, `generalized_fixed_r_multi_apex_disproof`, `two_edge_triangle_replacement_bound`, and `extremizer_multi_covered_triangles_bound`.
- [`Solution.lean`](Solution.lean) — Top-level export module.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`verify.sh`](verify.sh), [`VERIFICATION_REPORT.md`](VERIFICATION_REPORT.md) — Verification configuration, Palomar metadata, and reproducible audit report.

## Reproducible Verification

```bash
bash verify.sh
```
