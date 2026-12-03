# Erdős #600: Consecutive-Interval Near-Quadratic Gaps, Partial Duplication-and-Repair, Weighted Relative Divergence, and Structural Reductions

Complete, unconditional Lean `v4.28.0` / Mathlib `v4.28.0` formalization of **Erdős Problem #600** (Erdős 1987, Problem 11), establishing:
- exact threshold equivalence `e(n, r) = F_r(n) + 1`,
- a finite double-counting **partial duplication-and-repair lemma** with sharpened repair constant `C_r = 2 + (4 + 8 * (r - 1)) * Nat.choose (r - 1) 2`,
- **unconditional** Ruzsa–Szemerédi upper bound `ρ_r(n) → 0` (via `SimpleGraph.triangle_removal`) and Behrend lower bound with explicit exponent constant `4` (via `ruzsaSzemerediNumberNat_asymptotic_lower_bound`),
- **near-quadratic consecutive-interval gaps** `e(m, r + 1) - e(m, r) ≥ m^2 * exp(-(4 + ε) * √(log m))` on arbitrarily large intervals `[x, x + c * x / (log x)^(1 + η)]` for every fixed `r ≥ 2`,
- **weighted relative divergence** `∑_{n=3}^N (log n)^(1 + η) * (e(n, r + 1)/e(n, r) - 1) / n` unbounded above for every `r ≥ 2`, `η > 0`,
- **two structural reductions** (vertex-deletion minimum-degree bound and diameter `≥ 4` / far-pair reduction).

All eight theorems are proved **100% unconditionally** from stock Mathlib `v4.28.0`, with zero external mathematical premises, zero `sorry`s in proof modules, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Verified Public Theorems (`Challenge.lean` / `Solution.lean`)

All public definitions and theorem statements live in `namespace Erdos600Intervals`:

1. **`Erdos600Intervals.e_eq_sInf_erdos600Prop` (`Asymptotics.lean`):**
   Exact equivalence `e n r = sInf {k : ℕ | Erdos600Prop n k r}` for every `1 ≤ r`, matching Erdős (1987) Problem 11 and `FormalConjectures/ErdosProblems/600.lean`.
2. **`Erdos600Intervals.partial_duplication_repair` (`RepairLemma.lean`):**
   For `2 ≤ r`, `2 ≤ n`, `n ≤ m ≤ 2 * n`, setting `h = (m - n) / n` and `C_r = 2 + (4 + 8 * (r - 1)) * Nat.choose (r - 1) 2`,
   $$\rho_{r+1}(m) \ge (1 - C_r h^2)\,\rho_r(n),$$
   proved constructively by pure finite double-counting over `S ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - n)`.
3. **`Erdos600Intervals.density_tendsto_zero` (`Asymptotics.lean`):**
   Unconditional `Tendsto (fun n => ρ n r) atTop (nhds 0)` for every `2 ≤ r`, proved from Mathlib's `SimpleGraph.triangle_removal`.
4. **`Erdos600Intervals.density_behrend_lower_bound` (`Asymptotics.lean`):**
   Unconditional Behrend / Ruzsa–Szemerédi lower bound: for every `2 ≤ r`,
   $$\exists c > 0,\quad \forall^\infty n,\quad c\,\exp(-4\sqrt{\log n}) \le \rho_r(n),$$
   proved from Mathlib's `ruzsaSzemerediNumberNat_asymptotic_lower_bound`.
5. **`Erdos600Intervals.consecutive_interval_gap` (`IntervalTransfer.lean`):**
   For every fixed `2 ≤ r`, `ε > 0`, `η > 0`, there exists `c > 0` such that for all `X : ℝ` there exists `x ≥ X` such that every integer `m` with `x ≤ m ≤ x + c * x / (log x)^(1 + η)` satisfies
   $$e(m, r + 1) - e(m, r) \ge m^2 \exp(-(4 + \varepsilon)\sqrt{\log m}).$$
6. **`Erdos600Intervals.weighted_relative_divergence` (`IntervalTransfer.lean`):**
   For every fixed `2 ≤ r`, `η > 0`, and `M : ℝ`, there exists `N : ℕ` such that
   $$\sum_{n=3}^N (\log n)^{1 + \eta} \frac{e(n, r + 1)/e(n, r) - 1}{n} \ge M.$$
7. **`Erdos600Intervals.structural_reduction_vertex_deletion` (`StructuralReductions.lean`):**
   For any `F_r(n)`-extremizer `G` (`n ≥ 2`, `r ≥ 2`), deleting a minimum-degree vertex and repairing edges gives `2 * (F n r - F (n - 1) r) ≤ (r + 1) * G.minDegree`.
8. **`Erdos600Intervals.structural_reduction_far_pair` (`StructuralReductions.lean`):**
   If an `F_r(n)`-extremizer `G` (`n ≥ 2`, `r ≥ 2`) has distinct vertices `u ≠ v` with no walk of length `≤ 3`, vertex identification plus single-vertex cloning yields `2 * F n r ≤ n * (e n (r + 1) - e n r)`.

## Modules

- [`Challenge.lean`](Challenge.lean) — Standalone specification of all definitions and target theorem statements (`sorry` placeholders only).
- [`Defs.lean`](Defs.lean) — Shared verbatim definitions compiled under `warningAsError = true`.
- [`RepairLemma.lean`](RepairLemma.lean) — Finite double-counting proof of `partial_duplication_repair`.
- [`Asymptotics.lean`](Asymptotics.lean) — Proofs of `e_eq_sInf_erdos600Prop`, `three_le_F`, `density_tendsto_zero`, and `density_behrend_lower_bound`.
- [`IntervalTransfer.lean`](IntervalTransfer.lean) — Analytic mesh, telescoping tail maxima, `consecutive_interval_gap`, and `weighted_relative_divergence`.
- [`StructuralReductions.lean`](StructuralReductions.lean) — Proofs of `structural_reduction_vertex_deletion` and `structural_reduction_far_pair`.
- [`Solution.lean`](Solution.lean) — Top-level export module.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`verify.sh`](verify.sh), [`VERIFICATION_REPORT.md`](VERIFICATION_REPORT.md) — Verification configuration, Palomar metadata, and reproducible audit report.

## Reproducible Verification

```bash
bash verify.sh
```
