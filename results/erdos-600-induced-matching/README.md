# Erdős #600(ii): Induced-Matching Construction, Tail-Density Record Orders, Exact Disproof Criterion, and Canonical Degree Bound

Complete, unconditional Lean `v4.28.0` / Mathlib `v4.28.0` formalization of the **induced-matching extension framework** for **Erdős Problem #600(ii)** (Erdős 1987, Problem 11), establishing:
- exact threshold equivalence `e(n, r) = F_r(n) + 1`,
- unconditional Ruzsa–Szemerédi upper bound `ρ_r(n) → 0` (via `SimpleGraph.triangle_removal`),
- **canonical neighborhood induced-matching decomposition** of any `F_2`-admissible graph `G` (inducedness, pairwise edge-disjointness, exact partition of `G.edgeFinset`, and `2 * (canonicalMatching G v).card = G.degree v`),
- **induced-matching vertex-extension construction** attaching `k` independent vertices to pairwise edge-disjoint induced matchings `M : Fin k → Finset (Sym2 (Fin n))` with zero unintended triangles, exact triangle multiplicities (`1` on all new edges and uncovered old edges, `2` on covered old edges), `F_3`-admissibility, exact edge count `|E(G)| + 2 * ∑ |M_i|`, and extremal lower bound `F_3(n + k) ≥ |E(G)| + 2 * ∑ |M_i|`,
- **unconditional existence of infinitely many tail-density record orders** for `ρ_2`,
- **exact and proportional induced-matching disproof criteria** for `e(m, 3) / e(m, 2) → 1`,
- **contrapositive necessary structural degree bound** on every small vertex subset `S` of an `F_2(n)`-extremizer at tail-record orders.

All nine theorems are proved **100% unconditionally** from stock Mathlib `v4.28.0`, with zero external mathematical premises, zero `sorry`s in proof modules, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Verified Public Theorems (`Challenge.lean` / `Solution.lean`)

All public definitions and theorem statements live in `namespace Erdos600InducedMatching`:

1. **`Erdos600InducedMatching.e_eq_sInf_erdos600Prop` (`Asymptotics.lean`):**
   Exact equivalence `e n r = sInf {k : ℕ | Erdos600Prop n k r}` for every `1 ≤ r`, matching Erdős (1987) Problem 11.
2. **`Erdos600InducedMatching.density_tendsto_zero` (`Asymptotics.lean`):**
   Unconditional `Tendsto (fun n => ρ n r) atTop (nhds 0)` for every `2 ≤ r`, proved from Mathlib's `SimpleGraph.triangle_removal`.
3. **`Erdos600InducedMatching.canonical_matching_is_induced_and_disjoint` (`InducedMatching.lean`):**
   For any `G : SimpleGraph (Fin n)` with `Admissible G 2`, each `canonicalMatching G v` is an induced matching, `{canonicalMatching G v | v : Fin n}` are pairwise edge-disjoint and partition `G.edgeFinset`, `∑ v, (canonicalMatching G v).card = G.edgeFinset.card`, and `2 * (canonicalMatching G v).card = G.degree v`.
4. **`Erdos600InducedMatching.induced_matching_extension_admissible_and_card` (`InducedMatching.lean`):**
   For any `G` with `Admissible G 2` and pairwise edge-disjoint induced matchings `M : Fin k → Finset (Sym2 (Fin n))`, the extended graph `G' := inducedMatchingExtension G M` on `Fin (n + k)` has triangle multiplicity `1` on every new edge, multiplicity `2` on old edges covered by some `M i` and `1` on uncovered old edges, satisfies `Admissible G' 3`, and has exact edge count `G'.edgeFinset.card = G.edgeFinset.card + 2 * ∑ i, (M i).card`.
5. **`Erdos600InducedMatching.F3_ge_of_induced_matchings` (`InducedMatching.lean`):**
   Extremal corollary `G.edgeFinset.card + 2 * ∑ i : Fin k, (M i).card ≤ F (n + k) 3`.
6. **`Erdos600InducedMatching.exists_infinitely_many_tail_record_orders` (`Asymptotics.lean`):**
   Unconditionally proves `∀ N : ℕ, ∃ n ≥ N, 3 ≤ n ∧ ∀ m ≥ n, ρ m 2 ≤ ρ n 2`.
7. **`Erdos600InducedMatching.induced_matching_disproves_part_ii` (`DisproofCriterion.lean`):**
   Exact disproof criterion: if there exists `ε > 0` such that arbitrarily large tail-record orders `n` admit `k`, an `F_2(n)`-extremizer `G`, and pairwise edge-disjoint induced matchings `M` with `P := ∑ i, (M i).card` satisfying `(1 + ε) * (1 + k / n)^2 ≤ 1 + 2 * P / F_2(n)`, then `¬ Tendsto (fun m => (e m 3 : ℝ) / (e m 2 : ℝ)) atTop (nhds 1)`.
8. **`Erdos600InducedMatching.induced_matching_proportional_disproof` (`DisproofCriterion.lean`):**
   Proportional corollary: if there exist `c > 0` and `δ > 0` such that arbitrarily large tail-record orders admit `k ≤ c * n` and `P ≥ (c + c^2 / 2 + δ) * F_2(n)`, then `¬ Tendsto (fun m => (e m 3 : ℝ) / (e m 2 : ℝ)) atTop (nhds 1)`.
9. **`Erdos600InducedMatching.part_ii_implies_canonical_degree_bound` (`DisproofCriterion.lean`):**
   Contrapositive structural bound: if `e(m, 3) / e(m, 2) → 1`, then for every `c > 0` and `δ > 0`, for all sufficiently large tail-record orders `n`, every `F_2(n)`-extremizer `G`, and every `S : Finset (Fin n)` with `|S| ≤ c * n`, we have `∑_{v ∈ S} deg_G(v) < (2 * c + c^2 + 2 * δ) * F_2(n)`.

## Modules

- [`Challenge.lean`](Challenge.lean) — Standalone specification of all definitions and target theorem statements (`180` lines; `sorry` placeholders only).
- [`Defs.lean`](Defs.lean) — Shared verbatim definitions and core graph/common-neighbor helpers compiled under `warningAsError = true`.
- [`Asymptotics.lean`](Asymptotics.lean) — Proofs of `e_eq_sInf_erdos600Prop`, `three_le_F`, `density_tendsto_zero`, and `exists_infinitely_many_tail_record_orders`.
- [`InducedMatching.lean`](InducedMatching.lean) — Proofs of `canonical_matching_is_induced_and_disjoint`, `induced_matching_extension_admissible_and_card`, and `F3_ge_of_induced_matchings`.
- [`DisproofCriterion.lean`](DisproofCriterion.lean) — Proofs of `induced_matching_disproves_part_ii`, `induced_matching_proportional_disproof`, and `part_ii_implies_canonical_degree_bound`.
- [`Solution.lean`](Solution.lean) — Top-level export module.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`verify.sh`](verify.sh), [`VERIFICATION_REPORT.md`](VERIFICATION_REPORT.md) — Verification configuration, Palomar metadata, and reproducible audit report.

## Reproducible Verification

```bash
bash verify.sh
```
