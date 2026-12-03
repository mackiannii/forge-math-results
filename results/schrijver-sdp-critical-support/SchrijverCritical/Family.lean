module

public import SchrijverCritical.Defs
public import SchrijverCritical.Partial
public import SchrijverCritical.Full
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Infinite Obstruction Family Over All 3-Colorable Graphs Containing `overline{P_6}`

Proves `SchrijverCritical.family_obstruction`: every 3-colorable finite graph `K`
containing the 6-vertex, 10-edge witness `overline{P_6}` as a subgraph admits an
optimal Schrijver matrix of objective value `3` with no critical-support convex
decomposition.
-/

@[expose] public section

noncomputable section

namespace SchrijverCritical
open Matrix

private def extend {n m : ℕ} (e : Fin n ↪ Fin m) (x : Fin n → ℝ) : Fin m → ℝ :=
  Function.extend e x 0

private theorem extend_in {n m : ℕ} (e : Fin n ↪ Fin m) (x : Fin n → ℝ) (i : Fin n) :
    extend e x (e i) = x i := e.injective.extend_apply x 0 i

private theorem extend_out {n m : ℕ} (e : Fin n ↪ Fin m) (x : Fin n → ℝ) (i : Fin m)
    (hi : i ∉ Set.range e) : extend e x i = 0 := Function.extend_apply' (f := (e : Fin n → Fin m)) x (0 : Fin m → ℝ) i hi

private def pad {n m : ℕ} (e : Fin n ↪ Fin m) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := fun u v => extend e (fun i => extend e (X i) v) u

private theorem pad_in {n m : ℕ} (e : Fin n ↪ Fin m) (X : Matrix (Fin n) (Fin n) ℝ) (i j) :
    pad e X (e i) (e j) = X i j := by simp only [pad, extend_in]

private theorem pad_out {n m : ℕ} (e : Fin n ↪ Fin m) (X : Matrix (Fin n) (Fin n) ℝ) (i j)
    (h : i ∉ Set.range e ∨ j ∉ Set.range e) : pad e X i j = 0 := by
  rcases h with hi | hj
  · exact extend_out e _ _ hi
  · by_cases hi : i ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      rw [pad, extend_in, extend_out _ _ _ hj]
    · exact extend_out e _ _ hi

private theorem sum2 {n m : ℕ} (e : Fin n ↪ Fin m) (F : Fin m → Fin m → ℝ)
    (hf : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → F i j = 0) :
    (∑ i, ∑ j, F (e i) (e j)) = ∑ u, ∑ v, F u v := by
  apply Fintype.sum_of_injective e e.injective
  · intro u hu
    exact Finset.sum_eq_zero fun j _ => hf u j (Or.inl hu)
  · intro i
    exact Fintype.sum_of_injective e e.injective _ _ (fun j hj => hf (e i) j (Or.inr hj)) (fun _ => rfl)

private theorem restrict_psd {n m : ℕ} (e : Fin n ↪ Fin m) (Y : Matrix (Fin m) (Fin m) ℝ)
    (hY : IsSymmPosSemidef Y) : IsSymmPosSemidef (fun i j => Y (e i) (e j)) := by
  refine ⟨fun i j => hY.1 _ _, fun x => ?_⟩
  have heq := sum2 e (fun u v => extend e x u * Y u v * extend e x v) (by
    intro i j h
    dsimp only
    rcases h with hi | hj
    · rw [extend_out _ _ _ hi, zero_mul, zero_mul]
    · rw [extend_out _ _ _ hj, mul_zero])
  have hn := hY.2 (extend e x)
  dsimp only at heq
  rw [← heq] at hn
  simpa only [extend_in] using hn

private theorem pad_feasible {n m : ℕ} (e : Fin n ↪ Fin m) (G : SimpleGraph (Fin n))
    (K : SimpleGraph (Fin m)) (he : ∀ i j, G.Adj i j → K.Adj (e i) (e j))
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : IsSchrijverFeasible G X) :
    IsSchrijverFeasible K (pad e X) ∧ schrijverObj (pad e X) = schrijverObj X := by
  have pairs {P : Fin m → Fin m → Prop} (hin : ∀ a b, P (e a) (e b))
      (hout : ∀ u v, u ∉ Set.range e ∨ v ∉ Set.range e → P u v) (u v) : P u v := by
    by_cases hu : u ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hu
      by_cases hv : v ∈ Set.range e
      · obtain ⟨b, rfl⟩ := hv
        exact hin a b
      · exact hout _ _ (Or.inr hv)
    · exact hout _ _ (Or.inl hu)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · apply pairs
    · intro a b; simpa only [pad_in] using hX.1.1 a b
    · intro u v h; rw [pad_out e X u v h, pad_out e X v u h.symm]
  · intro y
    have heq := sum2 e (fun u v => y u * pad e X u v * y v) (by
      intro i j h; dsimp only; rw [pad_out e X i j h, mul_zero, zero_mul])
    rw [← heq]; simpa only [pad_in] using hX.1.2 (fun i => y (e i))
  · apply pairs
    · intro a b; simpa only [pad_in] using hX.2.1 a b
    · intro u v h; rw [pad_out e X u v h]
  · rw [← hX.2.2.1]
    exact (Fintype.sum_of_injective e e.injective _ _ (fun i hi => pad_out e X i i (Or.inl hi))
      (fun i => (pad_in e X i i).symm)).symm
  · apply pairs
    · intro a b hn hna; rw [pad_in]
      exact hX.2.2.2 a b (fun h => hn (congrArg e h)) (fun h => hna (he a b h))
    · intro i j h _ _; exact pad_out e X i j h
  · unfold schrijverObj
    rw [← sum2 e _ (pad_out e X)]
    simp only [pad_in]

/-- Every 3-colorable graph containing the complement of `P₆` has a Schrijver
optimizer of value 3 which admits no critical-support decomposition. The copy
can have extra edges. The remaining vertices and edges are arbitrary. -/
theorem family_obstruction {m : ℕ} (K : SimpleGraph (Fin m)) (e : Fin 6 ↪ Fin m)
    (contains : ∀ i j, witnessEdge i j → K.Adj (e i) (e j))
    (c : Fin m → Fin 3) (hc : ∀ i j, K.Adj i j → c i ≠ c j) :
    ∃ B, IsOptimalSchrijver K B ∧ schrijverObj B = 3 ∧ ¬ CriticalDecomposition K B := by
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
  obtain ⟨hf, hobj⟩ := pad_feasible e G K (fun i j h => contains i j ((hG i j).mp h)) B hB_feas
  have objective : schrijverObj (pad e B) = 3 := hobj.trans hB_obj
  let y1 := fun i => if c i = 0 then (1:ℝ) else if c i = 1 then -1 else 0
  let y2 := fun i => if c i = 1 then (1:ℝ) else if c i = 2 then -1 else 0
  let y3 := fun i => if c i = 2 then (1:ℝ) else if c i = 0 then -1 else 0
  have upper : ∀ X, IsSchrijverFeasible K X → schrijverObj X ≤ 3 := fun X hX =>
    (three_coloring_schrijver_bound K c hc X hX y1 y2 y3 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).1
  refine ⟨pad e B, ⟨hf, fun X hX => objective.symm ▸ upper X hX⟩, objective, ?_⟩
  rintro ⟨k, X, a, hopt, ha, htotal, hmix, hcritical⟩
  have hpos : ∃ p, 0 < a p := by
    by_contra! h
    have hz : ∀ p, a p = 0 := fun p => le_antisymm (h p) (ha p)
    simp [hz] at htotal
  obtain ⟨p, hp⟩ := hpos
  let Y : Fin k → Matrix (Fin 6) (Fin 6) ℝ := fun i u v => X i (e u) (e v)
  have zero (u v) (hz : pad e B u v = 0) : X p u v = 0 := by
    rw [hmix] at hz
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (ha i) ((hopt i).1.2.1 u v))).mp hz p (Finset.mem_univ _))).resolve_left hp.ne'
  have tr : ∑ i, Y p i i = 1 := by
    rw [← (hopt p).1.2.2.1]
    exact Fintype.sum_of_injective e e.injective _ _ (fun i hi => zero i i (pad_out e B i i (Or.inl hi))) (fun _ => rfl)
  have missing (i j) (hn : i ≠ j) (h : ¬ G.Adj i j) : Y p i j = 0 :=
    zero (e i) (e j) ((pad_in e B i j).trans (hB_zero i j hn h))
  have restrictPSD (i) : IsSymmPosSemidef (Y i) := restrict_psd e (X i) (hopt i).1.1
  have mix6 (u v) : B u v = ∑ i, a i * Y i u v := (pad_in e B u v).symm.trans (hmix (e u) (e v))
  have inherit := inherit_kernel Y a ha restrictPSD B mix6 p hp
  have k0 := inherit z0 (by
    simp +decide [Fin.sum_univ_six, z0, B, u, v, w, Matrix.cons_val]
    norm_num)
  have k1 := inherit z1 (by
    simp +decide [Fin.sum_univ_six, z1, B, u, v, w, Matrix.cons_val]
    norm_num)
  have k2 := inherit z2 (by
    simp +decide [Fin.sum_univ_six, z2, B, u, v, w, Matrix.cons_val]
    norm_num)
  obtain ⟨h03, h02, h05, h25⟩ := entries_on_face (Y p) (restrictPSD p).1 tr
    (missing 0 1 (by decide) (by rw [hG]; decide)) (missing 1 5 (by decide) (by rw [hG]; decide))
    (missing 2 3 (by decide) (by rw [hG]; decide)) (missing 2 4 (by decide) (by rw [hG]; decide))
    (missing 4 5 (by decide) (by rw [hG]; decide)) k0 k1 k2
  let H := edgeSupportGraph (X p)
  have adj (i j : Fin 6) (hne : i ≠ j) (h : Y p i j ≠ 0) : H.Adj (e i) (e j) := by
    rw [show H = edgeSupportGraph (X p) from rfl, edgeSupportGraph, SimpleGraph.fromRel_adj]
    exact ⟨e.injective.ne hne, Or.inl h⟩
  obtain ⟨_, val, hGV, _, strict⟩ := hcritical p
  obtain ⟨bound, hbound, hupper⟩ := strict _ _ (adj 0 3 (by decide) (by rw [h03]; norm_num))
  have del := (deleteEdge_adj_and_feasible H (e 0) (e 3)).1
  obtain ⟨T, ht, _⟩ := triangle_schrijver_feasible (deleteEdge H (e 0) (e 3)) (e 0) (e 2) (e 5)
    (del _ _ (adj 0 2 (by decide) (by rw [h02]; norm_num)) (by simp +decide))
    (del _ _ (adj 0 5 (by decide) (by rw [h05]; norm_num)) (by simp +decide))
    (del _ _ (adj 2 5 (by decide) (by rw [h25]; norm_num)) (by simp +decide))
  linarith [hGV.2 3 upper, hupper T ht]

end SchrijverCritical

end

end
