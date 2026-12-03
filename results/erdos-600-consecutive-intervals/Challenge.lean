module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Defs.Filter

/-!
# Challenge: Erdős #600 Consecutive-Interval Gaps, Partial Duplication, and Structural Reductions

Standalone formal specification of Erdős Problem #600 (Erdős 1987, Problem 11):
extremal numbers `F n r` and threshold `e n r = F n r + 1`, the partial duplication and repair
lemma with sharpened constant `C_r = 2 + (4 + 8 * (r - 1)) * Nat.choose (r - 1) 2`,
unconditional Ruzsa-Szemerédi upper and Behrend lower bounds, near-quadratic successive gaps on
consecutive intervals, weighted logarithmic divergence, and structural reductions for extremizers.
-/

@[expose] public section

namespace Erdos600Intervals

open Filter Topology

/-- Triangles of a simple graph `G` containing an element `e : Sym2 V`. -/
noncomputable def trianglesContaining {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Sym2 V) : Finset (Finset V) :=
  open Classical in
  (G.cliqueFinset 3).filter (fun t => e ∈ t.sym2)

/-- Every edge of `G` belongs to at least one triangle. -/
def IsTriangleCovered {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  open Classical in
  ∀ e ∈ G.edgeFinset, (trianglesContaining G e).Nonempty

/-- Every edge of `G` belongs to at most `k` triangles. -/
def MaxTriangleMultiplicity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : Prop :=
  open Classical in
  ∀ e ∈ G.edgeFinset, (trianglesContaining G e).card ≤ k

/-- `G` on `n` vertices is `F_r`-admissible: every edge lies in `[1, r - 1]` triangles. -/
def IsAdmissible (n r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  IsTriangleCovered G ∧ MaxTriangleMultiplicity G (r - 1)

/-- Maximum edge count `F_r(n)` of an `F_r`-admissible simple graph on `n` vertices. -/
noncomputable def F (n r : ℕ) : ℕ :=
  open Classical in
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), IsAdmissible n r G ∧ G.edgeFinset.card = m}

/-- Erdős #600 threshold `e(n, r) = F_r(n) + 1`. -/
noncomputable def e (n r : ℕ) : ℕ := F n r + 1

/-- Normalized extremal edge density `ρ_r(n) = F_r(n) / n^2`. -/
noncomputable def ρ (n r : ℕ) : ℝ := (F n r : ℝ) / (n : ℝ) ^ 2

/-- Direct Erdős (1987) threshold property on `n`-vertex triangle-covered graphs. -/
def Erdos600Prop (n k r : ℕ) : Prop :=
  open Classical in
  ∀ G : SimpleGraph (Fin n),
    k ≤ G.edgeFinset.card →
    IsTriangleCovered G →
    ∃ edge ∈ G.edgeFinset, r ≤ (trianglesContaining G edge).card

/-- Equivalence `e(n, r) = F_r(n) + 1` with the Erdős (1987) Problem 11 threshold. -/
theorem e_eq_sInf_erdos600Prop (n r : ℕ) (hr : 1 ≤ r) :
    e n r = sInf {k : ℕ | Erdos600Prop n k r} := by
  sorry

/-- Partial duplication and repair lemma with sharpened constant
`C_r = 2 + (4 + 8 * (r - 1)) * Nat.choose (r - 1) 2`. -/
theorem partial_duplication_repair (r n m : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (hnm : n ≤ m) (hmn : m ≤ 2 * n) :
    let h : ℝ := ((m - n : ℕ) : ℝ) / (n : ℝ)
    let C_r : ℕ := 2 + (4 + 8 * (r - 1)) * Nat.choose (r - 1) 2
    (1 - (C_r : ℝ) * h ^ 2) * ρ n r ≤ ρ m (r + 1) := by
  sorry

/-- Unconditional Ruzsa-Szemerédi upper bound: `ρ_r(n) → 0` for every fixed `r ≥ 2`. -/
theorem density_tendsto_zero (r : ℕ) (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ => ρ n r) atTop (nhds 0) := by
  sorry

/-- Unconditional Behrend / Ruzsa-Szemerédi lower bound with constant `4` for every `r ≥ 2`. -/
theorem density_behrend_lower_bound (r : ℕ) (hr : 2 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.exp (-4 * Real.sqrt (Real.log (n : ℝ))) ≤ ρ n r := by
  sorry

/-- Near-quadratic successive gaps on arbitrarily large consecutive intervals of length
`c * x / (log x)^(1 + η)`. -/
theorem consecutive_interval_gap (r : ℕ) (hr : 2 ≤ r) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      ∀ m : ℕ, x ≤ (m : ℝ) → (m : ℝ) ≤ x + c * x / (Real.log x) ^ (1 + η) →
        (m : ℝ) ^ 2 * Real.exp (-(4 + ε) * Real.sqrt (Real.log (m : ℝ))) ≤
          ((e m (r + 1) : ℝ) - (e m r : ℝ)) := by
  sorry

/-- Weighted relative divergence: `∑ (log n)^(1 + η) * (e(n, r+1)/e(n, r) - 1) / n` diverges. -/
theorem weighted_relative_divergence (r : ℕ) (hr : 2 ≤ r) {η : ℝ} (hη : 0 < η) (M : ℝ) :
    ∃ N : ℕ, M ≤ ∑ n ∈ Finset.Icc 3 N,
      (Real.log (n : ℝ)) ^ (1 + η) * ((e n (r + 1) : ℝ) / (e n r : ℝ) - 1) / (n : ℝ) := by
  sorry

/-- Vertex-deletion structural reduction for any `F_r(n)`-extremizer (`n ≥ 2`). -/
theorem structural_reduction_vertex_deletion (n r : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (G : SimpleGraph (Fin n)) (hAdm : IsAdmissible n r G)
    (hExt : open Classical in G.edgeFinset.card = F n r) :
    open Classical in 2 * (F n r - F (n - 1) r) ≤ (r + 1) * G.minDegree := by
  sorry

/-- Far-pair / diameter `≥ 4` structural reduction for any `F_r(n)`-extremizer. -/
theorem structural_reduction_far_pair (n r : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (G : SimpleGraph (Fin n)) (hAdm : IsAdmissible n r G)
    (hExt : open Classical in G.edgeFinset.card = F n r)
    (u v : Fin n) (huv : u ≠ v) (hfar : ∀ p : G.Walk u v, 3 < p.length) :
    2 * F n r ≤ n * (e n (r + 1) - e n r) := by
  sorry

end Erdos600Intervals
