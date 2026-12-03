module

public import SchrijverCritical.Defs
public import SchrijverCritical.Partial
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Full Disproof of Chung–Richardson Conjecture 5.7 (`TargetConjecture`)

Proves `SchrijverCritical.verified_disproof : ¬ TargetConjecture` by kernel
inheritance on positive-weight PSD summands and exact rational linear
certificates (`entries_on_face`) forcing the surviving triangle `0-2-5` even
after deleting edge `0-3`.
-/

@[expose] public section

noncomputable section

namespace SchrijverCritical
open Matrix

/-- A positive-weight summand of a convex combination of PSD matrices annihilates each
vector on which the combined quadratic form vanishes. -/
theorem inherit_kernel {n k : ℕ} (X : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (a : Fin k → ℝ) (ha : ∀ j, 0 ≤ a j) (hX : ∀ j, IsSymmPosSemidef (X j))
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : ∀ u v, B u v = ∑ j, a j * X j u v)
    (p : Fin k) (hp : 0 < a p) (z : Fin n → ℝ)
    (hz : ∑ u, ∑ v, z u * B u v * z v = 0) : (X p) *ᵥ z = 0 := by
  have split : ∑ j, a j * (∑ u, ∑ v, z u * X j u v * z v) = 0 := by
    rw [← hz]
    calc
      _ = ∑ j, ∑ u, ∑ v, a j * (z u * X j u v * z v) := by simp only [Finset.mul_sum]
      _ = ∑ u, ∑ j, ∑ v, a j * (z u * X j u v * z v) := Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ j, a j * (z u * X j u v * z v) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        simp_rw [hB, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
          Finset.sum_congr rfl fun j _ => by ring
  have hg := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (ha j) ((hX j).2 z))).mp split p (Finset.mem_univ _)
  have hq := (mul_eq_zero.mp hg).resolve_left hp.ne'
  have hpsd : (X p).PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, fun y => ?_⟩
    · ext i j
      simpa [Matrix.conjTranspose_apply] using (hX p).1 j i
    · simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using (hX p).2 y
  apply (hpsd.dotProduct_mulVec_zero_iff z).mp
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hq

def z0 : Fin 6 → ℝ := ![-1, -1, 1, 1, 0, 0]
def z1 : Fin 6 → ℝ := ![-1, -3, 2, 0, 2, 0]
def z2 : Fin 6 → ℝ := ![-1, 1, -2, 0, 0, 2]

/-- Four entries suffice: the last three give a triangle even after deletion of edge 03. -/
theorem entries_on_face (X : Matrix (Fin 6) (Fin 6) ℝ)
    (hs : ∀ i j, X i j = X j i) (ht : ∑ i, X i i = 1)
    (h01 : X 0 1 = 0) (h15 : X 1 5 = 0) (h23 : X 2 3 = 0)
    (h24 : X 2 4 = 0) (h45 : X 4 5 = 0)
    (k0 : X *ᵥ z0 = 0) (k1 : X *ᵥ z1 = 0) (k2 : X *ᵥ z2 = 0) :
    X 0 3 = 5/24 ∧ X 0 2 = 1/24 ∧ X 0 5 = 1/6 ∧ X 2 5 = 1/12 := by
  rw [Fin.sum_univ_six] at ht
  have r0 (i : Fin 6) : X i 0 * (-1 : ℝ) + X i 1 * (-1 : ℝ) + X i 2 * (1 : ℝ) + X i 3 * (1 : ℝ) = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six, z0] using congrFun k0 i
  have r1 (i : Fin 6) : X i 0 * (-1 : ℝ) + X i 1 * (-3 : ℝ) + X i 2 * (2 : ℝ) + X i 4 * (2 : ℝ) = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six, z1] using congrFun k1 i
  have r2 (i : Fin 6) : X i 0 * (-1 : ℝ) + X i 1 * (1 : ℝ) + X i 2 * (-2 : ℝ) + X i 5 * (2 : ℝ) = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six, z2] using congrFun k2 i
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-5/4 : ℝ) * (hs 1 0) + (7/4 : ℝ) * (hs 2 0) + (5/4 : ℝ) * (hs 2 1) + (-5/24 : ℝ) * (hs 3 0) + (-5/24 : ℝ) * (hs 3 1) + (5/24 : ℝ) * (hs 3 2) + (-5/48 : ℝ) * (hs 4 0) + (-5/16 : ℝ) * (hs 4 1) + (5/24 : ℝ) * (hs 4 2) + (-17/16 : ℝ) * (hs 5 0) + (-133/48 : ℝ) * (hs 5 1) + (41/24 : ℝ) * (hs 5 2) + (23/12 : ℝ) * (hs 5 4) + (-1/12 : ℝ) * h01 + (-1 : ℝ) * h15 + (-1/12 : ℝ) * h23 + (-1 : ℝ) * h24 + (23/12 : ℝ) * h45 + (5/24 : ℝ) * ht + (19/24 : ℝ) * (r0 0) + (-5/24 : ℝ) * (r0 1) + (7/24 : ℝ) * (r0 2) + (-5/24 : ℝ) * (r0 3) + (-5/96 : ℝ) * (r1 0) + (-5/32 : ℝ) * (r1 1) + (29/48 : ℝ) * (r1 2) + (-5/48 : ℝ) * (r1 4) + (-23/24 : ℝ) * (r1 5) + (-17/32 : ℝ) * (r2 0) + (-85/96 : ℝ) * (r2 1) + (41/48 : ℝ) * (r2 2) + (-5/48 : ℝ) * (r2 5)
  · linear_combination (-1/4 : ℝ) * (hs 1 0) + (-5/4 : ℝ) * (hs 2 0) + (1/4 : ℝ) * (hs 2 1) + (-1/24 : ℝ) * (hs 3 0) + (-1/24 : ℝ) * (hs 3 1) + (1/24 : ℝ) * (hs 3 2) + (-1/48 : ℝ) * (hs 4 0) + (-1/16 : ℝ) * (hs 4 1) + (1/24 : ℝ) * (hs 4 2) + (3/16 : ℝ) * (hs 5 0) + (31/48 : ℝ) * (hs 5 1) + (-11/24 : ℝ) * (hs 5 2) + (-5/12 : ℝ) * (hs 5 4) + (-5/12 : ℝ) * h01 + (1 : ℝ) * h15 + (19/12 : ℝ) * h23 + (-1 : ℝ) * h24 + (-5/12 : ℝ) * h45 + (1/24 : ℝ) * ht + (-1/24 : ℝ) * (r0 0) + (-1/24 : ℝ) * (r0 1) + (-37/24 : ℝ) * (r0 2) + (-1/24 : ℝ) * (r0 3) + (-1/96 : ℝ) * (r1 0) + (-1/32 : ℝ) * (r1 1) + (25/48 : ℝ) * (r1 2) + (-1/48 : ℝ) * (r1 4) + (5/24 : ℝ) * (r1 5) + (3/32 : ℝ) * (r2 0) + (-17/96 : ℝ) * (r2 1) + (-11/48 : ℝ) * (r2 2) + (-1/48 : ℝ) * (r2 5)
  · linear_combination (-1 : ℝ) * (hs 1 0) + (-1 : ℝ) * (hs 2 0) + (1 : ℝ) * (hs 2 1) + (-1/6 : ℝ) * (hs 3 0) + (-1/6 : ℝ) * (hs 3 1) + (1/6 : ℝ) * (hs 3 2) + (-1/12 : ℝ) * (hs 4 0) + (-1/4 : ℝ) * (hs 4 1) + (1/6 : ℝ) * (hs 4 2) + (-1/4 : ℝ) * (hs 5 0) + (-5/12 : ℝ) * (hs 5 1) + (1/6 : ℝ) * (hs 5 2) + (1/3 : ℝ) * (hs 5 4) + (-5/3 : ℝ) * h01 + (1 : ℝ) * h15 + (7/3 : ℝ) * h23 + (-2 : ℝ) * h24 + (1/3 : ℝ) * h45 + (1/6 : ℝ) * ht + (-1/6 : ℝ) * (r0 0) + (-1/6 : ℝ) * (r0 1) + (-13/6 : ℝ) * (r0 2) + (-1/6 : ℝ) * (r0 3) + (-1/24 : ℝ) * (r1 0) + (-1/8 : ℝ) * (r1 1) + (13/12 : ℝ) * (r1 2) + (-1/12 : ℝ) * (r1 4) + (-1/6 : ℝ) * (r1 5) + (3/8 : ℝ) * (r2 0) + (-17/24 : ℝ) * (r2 1) + (1/12 : ℝ) * (r2 2) + (-1/12 : ℝ) * (r2 5)
  · linear_combination (-1/2 : ℝ) * (hs 1 0) + (-1/2 : ℝ) * (hs 2 0) + (1/2 : ℝ) * (hs 2 1) + (-1/12 : ℝ) * (hs 3 0) + (-1/12 : ℝ) * (hs 3 1) + (1/12 : ℝ) * (hs 3 2) + (-1/24 : ℝ) * (hs 4 0) + (-1/8 : ℝ) * (hs 4 1) + (1/12 : ℝ) * (hs 4 2) + (3/8 : ℝ) * (hs 5 0) + (31/24 : ℝ) * (hs 5 1) + (-11/12 : ℝ) * (hs 5 2) + (-5/6 : ℝ) * (hs 5 4) + (-5/6 : ℝ) * h01 + (2 : ℝ) * h15 + (7/6 : ℝ) * h23 + (-1 : ℝ) * h24 + (-5/6 : ℝ) * h45 + (1/12 : ℝ) * ht + (-1/12 : ℝ) * (r0 0) + (-1/12 : ℝ) * (r0 1) + (-13/12 : ℝ) * (r0 2) + (-1/12 : ℝ) * (r0 3) + (-1/48 : ℝ) * (r1 0) + (-1/16 : ℝ) * (r1 1) + (13/24 : ℝ) * (r1 2) + (-1/24 : ℝ) * (r1 4) + (5/12 : ℝ) * (r1 5) + (3/16 : ℝ) * (r2 0) + (-17/48 : ℝ) * (r2 1) + (1/24 : ℝ) * (r2 2) + (-1/24 : ℝ) * (r2 5)

/-- The complement of the path 0–1–5–4–2–3 refutes the critical-support
convex decomposition conjecture with the feasibility definitions in `Challenge`. -/
theorem verified_disproof : ¬ TargetConjecture := by
  intro hdecompose
  obtain ⟨G, hG⟩ := witness_graph_exists
  let u : Fin 6 → ℝ := fun i =>
    if i = 0 then (2 : ℝ) else if i = 3 then 2 else if i = 4 then 1 else if i = 5 then 1 else 0
  let v : Fin 6 → ℝ := fun i =>
    if i = 0 then (-1 : ℝ) else if i = 1 then 3 else if i = 3 then 2 else if i = 4 then 4 else if i = 5 then -2 else 0
  let w : Fin 6 → ℝ := fun i =>
    if i = 0 then (1 : ℝ) else if i = 1 then 1 else if i = 2 then 2 else if i = 5 then 2 else 0
  let B : Matrix (Fin 6) (Fin 6) ℝ := fun i j =>
    (1 / 18 : ℝ) * (u i * u j) + (1 / 144 : ℝ) * (v i * v j) + (1 / 48 : ℝ) * (w i * w j)
  have hB_psd : IsSymmPosSemidef B :=
    rank_three_symm_pos_semidef (1 / 18 : ℝ) (1 / 144 : ℝ) (1 / 48 : ℝ)
      (by norm_num) (by norm_num) (by norm_num) u v w
  obtain ⟨hB_nn, hB_tr, hB_obj, hB_supp_iff, _⟩ :=
    witness_matrix_arithmetic G hG u v w rfl rfl rfl B rfl
  have hB_zero : ∀ i j : Fin 6, i ≠ j → ¬ G.Adj i j → B i j = 0 := by
    intro i j hij hna
    by_contra hnz
    exact hna ((hB_supp_iff i j hij).mp hnz)
  have hB_feas : IsSchrijverFeasible G B :=
    ⟨hB_psd, hB_nn, hB_tr, hB_zero⟩
  let c : Fin 6 → Fin 3 := fun i =>
    if i = 0 ∨ i = 1 then (0 : Fin 3) else if i = 2 ∨ i = 3 then 1 else 2
  have hc : ∀ i j : Fin 6, G.Adj i j → c i ≠ c j :=
    witness_graph_three_coloring G hG
  let y1 : Fin 6 → ℝ := fun i => if c i = 0 then (1 : ℝ) else if c i = 1 then -1 else 0
  let y2 : Fin 6 → ℝ := fun i => if c i = 1 then (1 : ℝ) else if c i = 2 then -1 else 0
  let y3 : Fin 6 → ℝ := fun i => if c i = 2 then (1 : ℝ) else if c i = 0 then -1 else 0
  have hG_ub : ∀ X : Matrix (Fin 6) (Fin 6) ℝ, IsSchrijverFeasible G X → schrijverObj X ≤ 3 :=
    fun X hX => (three_coloring_schrijver_bound G c hc X hX y1 y2 y3
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).1
  have hB_opt : IsOptimalSchrijver G B := by
    refine ⟨hB_feas, fun X hX => ?_⟩
    rw [hB_obj]
    exact hG_ub X hX
  obtain ⟨k, X, a, hopt, ha, htotal, hmix, hcritical⟩ := hdecompose 6 G B hB_opt
  have hpos : ∃ p, 0 < a p := by
    by_contra! h
    have hz : ∀ p, a p = 0 := fun p => le_antisymm (h p) (ha p)
    simp [hz] at htotal
  obtain ⟨p, hp⟩ := hpos
  have inherit := inherit_kernel X a ha (fun i => (hopt i).1.1) B hmix p hp
  have k0 := inherit z0 (by
    simp +decide [Fin.sum_univ_six, z0, B, u, v, w, Matrix.cons_val]
    norm_num)
  have k1 := inherit z1 (by
    simp +decide [Fin.sum_univ_six, z1, B, u, v, w, Matrix.cons_val]
    norm_num)
  have k2 := inherit z2 (by
    simp +decide [Fin.sum_univ_six, z2, B, u, v, w, Matrix.cons_val]
    norm_num)
  obtain ⟨h03, h02, h05, h25⟩ := entries_on_face (X p) (hopt p).1.1.1 (hopt p).1.2.2.1
    ((hopt p).1.2.2.2 0 1 (by decide) (by rw [hG]; decide))
    ((hopt p).1.2.2.2 1 5 (by decide) (by rw [hG]; decide))
    ((hopt p).1.2.2.2 2 3 (by decide) (by rw [hG]; decide))
    ((hopt p).1.2.2.2 2 4 (by decide) (by rw [hG]; decide))
    ((hopt p).1.2.2.2 4 5 (by decide) (by rw [hG]; decide)) k0 k1 k2
  let H := edgeSupportGraph (X p)
  have adj (i j : Fin 6) (hne : i ≠ j) (h : X p i j ≠ 0) : H.Adj i j := by
    rw [show H = edgeSupportGraph (X p) from rfl, edgeSupportGraph, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl h⟩
  obtain ⟨_, val, hGV, _, strict⟩ := hcritical p
  obtain ⟨bound, hbound, hupper⟩ := strict 0 3 (adj 0 3 (by decide) (by rw [h03]; norm_num))
  have del := (deleteEdge_adj_and_feasible H 0 3).1
  obtain ⟨T, hf, _⟩ := triangle_schrijver_feasible (deleteEdge H 0 3) 0 2 5
    (del 0 2 (adj 0 2 (by decide) (by rw [h02]; norm_num)) (by decide))
    (del 0 5 (adj 0 5 (by decide) (by rw [h05]; norm_num)) (by decide))
    (del 2 5 (adj 2 5 (by decide) (by rw [h25]; norm_num)) (by decide))
  linarith [hGV.2 3 hG_ub, hupper T hf]

end SchrijverCritical

end

end
