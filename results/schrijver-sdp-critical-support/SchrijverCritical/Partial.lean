module

public import SchrijverCritical.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# 6-Vertex 10-Edge Witness, CP Face Identity, and Partial Breakthrough

Constructs the 6-vertex, 10-edge witness `overline{P_6}` and rank-3 matrix `B`,
proves the 3-coloring upper bound `σ(G) ≤ 3`, proves the completely positive
optimal-face identity `SchrijverCritical.cp_optimal_eq_13_14`, and proves
`SchrijverCritical.verified_partial : PartialBreakthrough`.
-/

@[expose] public section

noncomputable section

namespace SchrijverCritical

theorem witness_graph_exists :
  ∃ G : SimpleGraph (Fin 6),
    ∀ i j : Fin 6,
      G.Adj i j ↔ i ≠ j ∧
        ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
           (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨
           (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
           (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
           (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)) := by
  let bad : Fin 6 → Fin 6 → Prop := fun i j =>
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
    (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
    (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)
  have hsymm : ∀ i j, bad i j → bad j i := by
    intro i j h
    dsimp only [bad] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals simp [bad]
  refine ⟨SimpleGraph.fromRel (fun i j => ¬ bad i j), ?_⟩
  intro i j
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, fun hb => h (hsymm i j hb)⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

theorem rank_three_symm_pos_semidef {n : ℕ} (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (u v w : Fin n → ℝ) :
    IsSymmPosSemidef
      (fun i j : Fin n => a * (u i * u j) + b * (v i * v j) + c * (w i * w j)) := by
  refine ⟨fun i j => by ring, fun x => ?_⟩
  have h_eq : (∑ i : Fin n, ∑ j : Fin n,
        x i * (a * (u i * u j) + b * (v i * v j) + c * (w i * w j)) * x j) =
      a * (∑ i : Fin n, x i * u i) ^ 2 +
      b * (∑ i : Fin n, x i * v i) ^ 2 +
      c * (∑ i : Fin n, x i * w i) ^ 2 := by
    have h1 : ∀ y : Fin n → ℝ,
        (∑ i : Fin n, ∑ j : Fin n, x i * (y i * y j) * x j) =
        (∑ i : Fin n, x i * y i) ^ 2 := fun y => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ i : Fin n, ∑ j : Fin n,
          x i * (a * (u i * u j) + b * (v i * v j) + c * (w i * w j)) * x j) =
        a * (∑ i : Fin n, ∑ j : Fin n, x i * (u i * u j) * x j) +
        b * (∑ i : Fin n, ∑ j : Fin n, x i * (v i * v j) * x j) +
        c * (∑ i : Fin n, ∑ j : Fin n, x i * (w i * w j) * x j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h2, h1 u, h1 v, h1 w]
  rw [h_eq]
  positivity

theorem edgeSupportGraph_eq_of_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j : Fin n, i ≠ j → (B i j ≠ 0 ↔ G.Adj i j)) :
    edgeSupportGraph B = G := by
  ext i j
  unfold edgeSupportGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, hnz⟩
    rcases hnz with hnz | hnz
    · exact (h i j hne).mp hnz
    · exact G.symm ((h j i hne.symm).mp hnz)
  · intro hadj
    exact ⟨G.ne_of_adj hadj, Or.inl ((h i j (G.ne_of_adj hadj)).mpr hadj)⟩

theorem witness_matrix_arithmetic
    (G : SimpleGraph (Fin 6))
    (hG : ∀ i j : Fin 6,
      G.Adj i j ↔ i ≠ j ∧
        ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
           (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨
           (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
           (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
           (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)))
    (u v w : Fin 6 → ℝ)
    (hu : u = fun i : Fin 6 => if i = 0 then (2 : ℝ) else if i = 3 then 2 else if i = 4 then 1 else if i = 5 then 1 else 0)
    (hv : v = fun i : Fin 6 => if i = 0 then (-1 : ℝ) else if i = 1 then 3 else if i = 3 then 2 else if i = 4 then 4 else if i = 5 then -2 else 0)
    (hw : w = fun i : Fin 6 => if i = 0 then (1 : ℝ) else if i = 1 then 1 else if i = 2 then 2 else if i = 5 then 2 else 0)
    (B : Matrix (Fin 6) (Fin 6) ℝ)
    (hB : B = fun i j : Fin 6 => (1 / 18 : ℝ) * (u i * u j) + (1 / 144 : ℝ) * (v i * v j) + (1 / 48 : ℝ) * (w i * w j)) :
    (∀ i j : Fin 6, 0 ≤ B i j) ∧
    (∑ i : Fin 6, B i i = 1) ∧
    (schrijverObj B = 3) ∧
    (∀ i j : Fin 6, i ≠ j → (B i j ≠ 0 ↔ G.Adj i j)) ∧
    B 1 3 ≠ B 1 4 := by
  have hfin : ∀ P : Fin 6 → Prop, P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → ∀ i, P i := by
    intro P h0 h1 h2 h3 h4 h5 ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4
    | 5, _ => exact h5
    | n + 6, h => omega
  have hu' : u 0 = 2 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 2 ∧ u 4 = 1 ∧ u 5 = 1 := by
    simp +decide [hu]
  have hv' : v 0 = -1 ∧ v 1 = 3 ∧ v 2 = 0 ∧ v 3 = 2 ∧ v 4 = 4 ∧ v 5 = -2 := by
    simp +decide [hv]
  have hw' : w 0 = 1 ∧ w 1 = 1 ∧ w 2 = 2 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 2 := by
    simp +decide [hw]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply hfin <;> apply hfin <;> simp only [hB, hu', hv', hw'] <;> norm_num
  · simp only [hB, Fin.sum_univ_six, hu', hv', hw']
    norm_num
  · simp only [schrijverObj, hB, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Fin.sum_univ_six, hu', hv', hw']
    norm_num
  · simp_rw [hG]
    apply hfin <;> apply hfin <;> intro hne
    all_goals
      first
      | exact absurd rfl hne
      | (refine iff_of_true ?_ (by decide); simp only [hB, hu', hv', hw']; norm_num)
      | (refine iff_of_false ?_ (by decide); exact fun h => h (by simp only [hB, hu', hv', hw']; norm_num))
  · simp only [hB, hu', hv', hw']
    norm_num

theorem three_coloring_quad_identity {n : ℕ}
    (c : Fin n → Fin 3)
    (X : Matrix (Fin n) (Fin n) ℝ)
    (y1 y2 y3 : Fin n → ℝ)
    (hy1 : ∀ i, y1 i = if c i = 0 then (1 : ℝ) else if c i = 1 then -1 else 0)
    (hy2 : ∀ i, y2 i = if c i = 1 then (1 : ℝ) else if c i = 2 then -1 else 0)
    (hy3 : ∀ i, y3 i = if c i = 2 then (1 : ℝ) else if c i = 0 then -1 else 0) :
    (∑ i : Fin n, ∑ j : Fin n, y1 i * X i j * y1 j) +
    (∑ i : Fin n, ∑ j : Fin n, y2 i * X i j * y2 j) +
    (∑ i : Fin n, ∑ j : Fin n, y3 i * X i j * y3 j) =
    3 * (∑ i : Fin n, ∑ j : Fin n, if c i = c j then X i j else 0) -
    schrijverObj X := by
  unfold schrijverObj
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hy1 i, hy1 j, hy2 i, hy2 j, hy3 i, hy3 j]
  have hfin : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rcases hfin (c i) with hi | hi | hi <;> rcases hfin (c j) with hj | hj | hj <;>
    simp [hi, hj, h01, h02, h12, h01.symm, h02.symm, h12.symm] <;> ring

theorem three_coloring_schrijver_bound {n : ℕ}
    (G : SimpleGraph (Fin n))
    (c : Fin n → Fin 3)
    (hc : ∀ i j : Fin n, G.Adj i j → c i ≠ c j)
    (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : IsSchrijverFeasible G X)
    (y1 y2 y3 : Fin n → ℝ)
    (hy1 : ∀ i, y1 i = if c i = 0 then (1 : ℝ) else if c i = 1 then -1 else 0)
    (hy2 : ∀ i, y2 i = if c i = 1 then (1 : ℝ) else if c i = 2 then -1 else 0)
    (hy3 : ∀ i, y3 i = if c i = 2 then (1 : ℝ) else if c i = 0 then -1 else 0) :
    schrijverObj X ≤ 3 ∧
    (schrijverObj X = 3 →
      (∑ i : Fin n, ∑ j : Fin n, y1 i * X i j * y1 j) = 0 ∧
      (∑ i : Fin n, ∑ j : Fin n, y2 i * X i j * y2 j) = 0 ∧
      (∑ i : Fin n, ∑ j : Fin n, y3 i * X i j * y3 j) = 0) := by
  rcases hX with ⟨⟨_, hpsd⟩, _, htr, hzero⟩
  have h012 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have hne : (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 := by decide
  have hprod : ∀ i j : Fin n,
      y1 i * y1 j + y2 i * y2 j + y3 i * y3 j = if c i = c j then 2 else -1 := by
    intro i j
    simp only [hy1, hy2, hy3]
    rcases h012 (c i) with hi | hi | hi <;> rcases h012 (c j) with hj | hj | hj <;>
      simp [hi, hj, hne.1, hne.2.1, hne.2.2, hne.1.symm, hne.2.1.symm, hne.2.2.symm] <;>
      norm_num
  have hpt : ∀ i j : Fin n,
      y1 i * X i j * y1 j + y2 i * X i j * y2 j + y3 i * X i j * y3 j + X i j =
        if i = j then 3 * X i i else 0 := by
    intro i j
    have hmul : y1 i * X i j * y1 j + y2 i * X i j * y2 j + y3 i * X i j * y3 j + X i j =
        (y1 i * y1 j + y2 i * y2 j + y3 i * y3 j + 1) * X i j := by ring
    rw [hmul, hprod i j]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]; ring
    · rw [if_neg hij]
      by_cases hcij : c i = c j
      · rw [hzero i j hij (fun hadj => hc i j hadj hcij), mul_zero]
      · rw [if_neg hcij]; ring
  have hdiag : ∀ i : Fin n, (∑ j : Fin n, if i = j then 3 * X i i else 0) = 3 * X i i := by
    intro i; simp
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, y1 i * X i j * y1 j) +
      (∑ i : Fin n, ∑ j : Fin n, y2 i * X i j * y2 j) +
      (∑ i : Fin n, ∑ j : Fin n, y3 i * X i j * y3 j) +
      schrijverObj X = 3 := by
    unfold schrijverObj
    simp_rw [← Finset.sum_add_distrib, hpt, hdiag]
    rw [← Finset.mul_sum, htr, mul_one]
  have h1 := hpsd y1
  have h2 := hpsd y2
  have h3 := hpsd y3
  refine ⟨by linarith, fun hobj => ⟨by linarith, by linarith, by linarith⟩⟩

theorem witness_graph_three_coloring
    (G : SimpleGraph (Fin 6))
    (hG : ∀ i j : Fin 6,
      G.Adj i j ↔ i ≠ j ∧
        ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
           (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨
           (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
           (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
           (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4))) :
    ∀ i j : Fin 6, G.Adj i j →
      (if i = 0 ∨ i = 1 then (0 : Fin 3) else if i = 2 ∨ i = 3 then 1 else 2) ≠
      (if j = 0 ∨ j = 1 then (0 : Fin 3) else if j = 2 ∨ j = 3 then 1 else 2) := by
  intro i j hij
  have h := (hG i j).mp hij
  revert h
  fin_cases i <;> fin_cases j <;> decide

theorem triangle_schrijver_feasible {n : ℕ}
    (H : SimpleGraph (Fin n)) (a b c : Fin n)
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ,
      IsSchrijverFeasible H T ∧ schrijverObj T = 3 := by
  let u : Fin n → ℝ := fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = c then 1 else 0)
  let T : Matrix (Fin n) (Fin n) ℝ := fun i j => (1 / 3 : ℝ) * (u i * u j)
  have hu_nn : ∀ i, 0 ≤ u i := fun i => by dsimp [u]; split_ifs <;> norm_num
  have hu_sq : ∀ i, u i * u i = u i := fun i => by
    dsimp [u]
    by_cases h1 : i = a
    · subst h1; simp [hab.ne, hac.ne]
    · by_cases h2 : i = b
      · subst h2; simp [hab.ne.symm, hbc.ne]
      · by_cases h3 : i = c
        · subst h3; simp [hac.ne.symm, hbc.ne.symm]
        · simp [h1, h2, h3]
  have hu_sum : ∑ i : Fin n, u i = 3 := by
    have h1 : ∀ d : Fin n, (∑ i : Fin n, if i = d then (1 : ℝ) else 0) = 1 := fun d => by simp
    simp only [u, Finset.sum_add_distrib, h1]; norm_num
  refine ⟨T, ⟨⟨fun i j => by dsimp [T]; ring, fun x => ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · have hq : ∑ i : Fin n, ∑ j : Fin n, x i * T i j * x j =
        (1 / 3 : ℝ) * (∑ i : Fin n, x i * u i) ^ 2 := by
      rw [sq, Finset.sum_mul]; simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [T]; ring
    rw [hq]; exact mul_nonneg (by norm_num) (sq_nonneg _)
  · exact fun i j => mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (mul_nonneg (hu_nn i) (hu_nn j))
  · have htr : ∑ i : Fin n, T i i = (1 / 3 : ℝ) * ∑ i : Fin n, u i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by dsimp [T]; rw [hu_sq i]
    rw [htr, hu_sum]; norm_num
  · intro i j hij hnadj
    by_cases hi : i = a ∨ i = b ∨ i = c
    · by_cases hj : j = a ∨ j = b ∨ j = c
      · exfalso; apply hnadj
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          first | exact (hij rfl).elim | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
      · simp only [not_or] at hj; dsimp [T]; rw [show u j = 0 by simp [u, hj.1, hj.2.1, hj.2.2]]; ring
    · simp only [not_or] at hi; dsimp [T]; rw [show u i = 0 by simp [u, hi.1, hi.2.1, hi.2.2]]; ring
  · unfold schrijverObj
    have hobj : ∑ i : Fin n, ∑ j : Fin n, T i j = (1 / 3 : ℝ) * ((∑ i : Fin n, u i) * ∑ j : Fin n, u j) := by
      rw [Finset.sum_mul]; simp only [T, Finset.mul_sum]
    rw [hobj, hu_sum]; norm_num

theorem deleteEdge_adj_and_feasible {n : ℕ}
    (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (∀ i j : Fin n, G.Adj i j → ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) →
      (deleteEdge G u v).Adj i j) ∧
    (∀ X : Matrix (Fin n) (Fin n) ℝ,
      IsSchrijverFeasible (deleteEdge G u v) X → IsSchrijverFeasible G X) := by
  constructor
  · intro i j hij hnot
    dsimp [deleteEdge]
    rw [SimpleGraph.fromRel_adj]
    refine ⟨hij.ne, Or.inl ⟨hij, ?_, ?_⟩⟩
    · intro h
      exact hnot (Or.inl h)
    · intro h
      exact hnot (Or.inr h)
  · rintro X ⟨hpsd, hnonneg, htr, hzero⟩
    refine ⟨hpsd, hnonneg, htr, ?_⟩
    intro i j hij hnotG
    apply hzero i j hij
    intro hdel
    dsimp [deleteEdge] at hdel
    rw [SimpleGraph.fromRel_adj] at hdel
    rcases hdel with ⟨_, ⟨hG, _, _⟩ | ⟨hG, _, _⟩⟩
    · exact hnotG hG
    · exact hnotG hG.symm

theorem not_isSigmaCritical_of_deleteEdge_eq {n : ℕ}
    (G : SimpleGraph (Fin n)) (u v : Fin n) (val : ℝ)
    (huv : G.Adj u v)
    (hG : IsSchrijverValue G val)
    (hdel : IsSchrijverValue (deleteEdge G u v) val)
    (hX : ∃ X : Matrix (Fin n) (Fin n) ℝ,
      IsSchrijverFeasible (deleteEdge G u v) X ∧ schrijverObj X = val) :
    ¬ IsSigmaCritical G G := by
  intro hcrit
  rcases hcrit with ⟨_, v', hv'G, _, hdrop⟩
  obtain ⟨c, hc_lt, hc_ub⟩ := hdrop u v huv
  obtain ⟨X, hXfeas, hXobj⟩ := hX
  have h1 : v' ≤ val := hv'G.2 val hG.1
  have h2 : val ≤ schrijverObj X := le_of_eq hXobj.symm
  have h3 : schrijverObj X ≤ val := hdel.1 X hXfeas
  have h4 : val ≤ c := hdel.2 c hc_ub
  exact lt_irrefl v' (lt_of_le_of_lt (le_trans h1 (le_trans h2 (le_trans h3 h4))) hc_lt)

theorem cp_quad_zero_imp_orthog {n k : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin k → Fin n → ℝ)
    (hX : ∀ i j : Fin n, X i j = ∑ l : Fin k, x l i * x l j)
    (y : Fin n → ℝ)
    (hy : ∑ i : Fin n, ∑ j : Fin n, y i * X i j * y j = 0) :
    ∀ l : Fin k, ∑ i : Fin n, y i * x l i = 0 := by
  have hsum : ∑ l : Fin k, (∑ i : Fin n, y i * x l i) ^ 2 = 0 := by
    calc
      ∑ l : Fin k, (∑ i : Fin n, y i * x l i) ^ 2
        = ∑ l : Fin k, (∑ i : Fin n, y i * x l i) * (∑ j : Fin n, y j * x l j) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [sq]
      _ = ∑ l : Fin k, ∑ i : Fin n, ∑ j : Fin n, y i * (x l i * x l j) * y j := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ i : Fin n, ∑ l : Fin k, ∑ j : Fin n, y i * (x l i * x l j) * y j := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin k, y i * (x l i * x l j) * y j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, y i * X i j * y j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hX i j, Finset.mul_sum, Finset.sum_mul]
      _ = 0 := hy
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).mp hsum
  intro l
  exact sq_eq_zero_iff.mp (hall l (Finset.mem_univ l))

theorem cp_vector_equal_prod (v : Fin 6 → ℝ)
    (h01 : v 0 * v 1 = 0)
    (h15 : v 1 * v 5 = 0)
    (h24 : v 2 * v 4 = 0)
    (hs1 : v 0 + v 1 = v 2 + v 3)
    (hs2 : v 2 + v 3 = v 4 + v 5) :
    v 1 * v 3 = v 1 * v 4 := by
  rcases mul_eq_zero.mp h01 with h0 | h1
  · rcases mul_eq_zero.mp h15 with h1 | h5
    · simp [h1]
    · rcases mul_eq_zero.mp h24 with h2 | h4
      · have h34 : v 3 = v 4 := by linarith
        rw [h34]
      · have h14 : v 1 = 0 := by linarith
        simp [h14]
  · simp [h1]

/-- Every completely positive optimal matrix for the 6-vertex, 10-edge witness `overline{P_6}`
satisfies `X 1 3 = X 1 4`. -/
theorem cp_optimal_eq_13_14
    (G : SimpleGraph (Fin 6))
    (hG : ∀ i j : Fin 6,
      G.Adj i j ↔ i ≠ j ∧
        ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
           (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨
           (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
           (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
           (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)))
    (X : Matrix (Fin 6) (Fin 6) ℝ)
    (hXf : IsSchrijverFeasible G X)
    (hXo : schrijverObj X = 3)
    (k : ℕ) (x : Fin k → Fin 6 → ℝ)
    (hx_nn : ∀ l i, 0 ≤ x l i)
    (hX_cp : ∀ i j, X i j = ∑ l : Fin k, x l i * x l j) :
    X 1 3 = X 1 4 := by
  rcases hXf with ⟨_, _, htr, hzero⟩
  have hpair : ∀ i j : Fin 6, i ≠ j → ¬ G.Adj i j → ∀ l, x l i = 0 ∨ x l j = 0 := fun i j hij hna l => by
    have hsum : ∑ m : Fin k, x m i * x m j = 0 := by rw [← hX_cp, hzero i j hij hna]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun m _ => mul_nonneg (hx_nn m i) (hx_nn m j)] at hsum
    exact mul_eq_zero.mp (hsum l (Finset.mem_univ l))
  have h01 := hpair 0 1 (by decide) (by rw [hG]; decide)
  have h15 := hpair 1 5 (by decide) (by rw [hG]; decide)
  have h23 := hpair 2 3 (by decide) (by rw [hG]; decide)
  have h24 := hpair 2 4 (by decide) (by rw [hG]; decide)
  have hsum_tr : ∑ l : Fin k, ∑ i : Fin 6, (x l i) ^ 2 = 1 := by rw [Finset.sum_comm]; simp_rw [sq, ← hX_cp]; exact htr
  have hsum_obj : ∑ l : Fin k, (∑ i : Fin 6, x l i) ^ 2 = 3 := by
    calc ∑ l : Fin k, (∑ i : Fin 6, x l i) ^ 2 = ∑ l : Fin k, ∑ i : Fin 6, ∑ j : Fin 6, x l i * x l j :=
          Finset.sum_congr rfl fun l _ => by rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = ∑ i : Fin 6, ∑ l : Fin k, ∑ j : Fin 6, x l i * x l j := Finset.sum_comm
      _ = ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin k, x l i * x l j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = 3 := by simp_rw [← hX_cp]; exact hXo
  have h3_nn : ∀ a b c : ℝ, 0 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) - (a + b + c) ^ 2 := fun a b c => by
    have : 3 * (a ^ 2 + b ^ 2 + c ^ 2) - (a + b + c) ^ 2 = (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by ring
    linarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hgap_nn : ∀ l : Fin k, 0 ≤ 3 * (∑ i : Fin 6, (x l i) ^ 2) - (∑ i : Fin 6, x l i) ^ 2 := fun l => by
    simp only [Fin.sum_univ_six]; by_cases h1 : x l 1 = 0
    · by_cases h2 : x l 2 = 0
      · rcases hpair 4 5 (by decide) (by rw [hG]; decide) l with h4 | h5
        · rw [h1, h2, h4]; simpa [add_assoc] using h3_nn (x l 0) (x l 3) (x l 5)
        · rw [h1, h2, h5]; simpa [add_assoc] using h3_nn (x l 0) (x l 3) (x l 4)
      · rw [h1, (h23 l).resolve_left h2, (h24 l).resolve_left h2]; simpa [add_assoc] using h3_nn (x l 0) (x l 2) (x l 5)
    · by_cases h2 : x l 2 = 0
      · rw [(h01 l).resolve_right h1, h2, (h15 l).resolve_left h1]; simpa [add_assoc] using h3_nn (x l 1) (x l 3) (x l 4)
      · rw [(h01 l).resolve_right h1, (h23 l).resolve_left h2, (h24 l).resolve_left h2, (h15 l).resolve_left h1]; simpa [add_assoc] using h3_nn (x l 1) (x l 2) 0
  have hgap : ∑ l : Fin k, (3 * (∑ i : Fin 6, (x l i) ^ 2) - (∑ i : Fin 6, x l i) ^ 2) = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_tr, hsum_obj]; norm_num
  rw [Finset.sum_eq_zero_iff_of_nonneg fun l _ => hgap_nn l] at hgap; rw [hX_cp, hX_cp]; refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : x l 1 = 0
  · simp [h1]
  · by_cases h2 : x l 2 = 0
    · have hg := hgap l (Finset.mem_univ l); rw [Fin.sum_univ_six, Fin.sum_univ_six, (h01 l).resolve_right h1, h2, (h15 l).resolve_left h1] at hg
      have : 3 * (0 ^ 2 + x l 1 ^ 2 + 0 ^ 2 + x l 3 ^ 2 + x l 4 ^ 2 + 0 ^ 2) - (0 + x l 1 + 0 + x l 3 + x l 4 + 0) ^ 2 = (x l 1 - x l 3) ^ 2 + (x l 3 - x l 4) ^ 2 + (x l 4 - x l 1) ^ 2 := by ring
      rw [sub_eq_zero.mp (sq_eq_zero_iff.mp (show (x l 3 - x l 4) ^ 2 = 0 by linarith [sq_nonneg (x l 1 - x l 3), sq_nonneg (x l 3 - x l 4), sq_nonneg (x l 4 - x l 1)]))]
    · rw [(h23 l).resolve_left h2, (h24 l).resolve_left h2]

/-- Strict partial breakthrough on the 6-vertex witness `overline{P_6}`, including
non-membership in the completely positive cone. -/
theorem verified_partial : PartialBreakthrough := by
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
  obtain ⟨hB_nn, hB_tr, hB_obj, hB_supp_iff, hB_ne⟩ :=
    witness_matrix_arithmetic G hG u v w rfl rfl rfl B rfl
  have hB_zero : ∀ i j : Fin 6, i ≠ j → ¬ G.Adj i j → B i j = 0 := by
    intro i j hij hna
    by_contra hnz
    exact hna ((hB_supp_iff i j hij).mp hnz)
  have hB_feas : IsSchrijverFeasible G B :=
    ⟨hB_psd, hB_nn, hB_tr, hB_zero⟩
  have hB_supp : edgeSupportGraph B = G :=
    edgeSupportGraph_eq_of_iff G B hB_supp_iff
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
  have hG_val : IsSchrijverValue G 3 := by
    refine ⟨hG_ub, fun m hm => ?_⟩
    have h1 := hm B hB_feas
    linarith
  have h03 : G.Adj 0 3 := by
    rw [hG]
    decide
  have h02 : G.Adj 0 2 := by
    rw [hG]
    decide
  have h05 : G.Adj 0 5 := by
    rw [hG]
    decide
  have h25 : G.Adj 2 5 := by
    rw [hG]
    decide
  obtain ⟨hdel_adj, hdel_feas⟩ := deleteEdge_adj_and_feasible G 0 3
  have hd02 : (deleteEdge G 0 3).Adj 0 2 := hdel_adj 0 2 h02 (by decide)
  have hd05 : (deleteEdge G 0 3).Adj 0 5 := hdel_adj 0 5 h05 (by decide)
  have hd25 : (deleteEdge G 0 3).Adj 2 5 := hdel_adj 2 5 h25 (by decide)
  have hT_ex : ∃ T : Matrix (Fin 6) (Fin 6) ℝ,
      IsSchrijverFeasible (deleteEdge G 0 3) T ∧ schrijverObj T = 3 :=
    triangle_schrijver_feasible (deleteEdge G 0 3) 0 2 5 hd02 hd05 hd25
  have hdel_ub : ∀ X : Matrix (Fin 6) (Fin 6) ℝ,
      IsSchrijverFeasible (deleteEdge G 0 3) X → schrijverObj X ≤ 3 :=
    fun X hX => hG_ub X (hdel_feas X hX)
  have hdel_val : IsSchrijverValue (deleteEdge G 0 3) 3 := by
    refine ⟨hdel_ub, fun m hm => ?_⟩
    obtain ⟨T, hTf, _⟩ := hT_ex
    have h1 := hm T hTf
    linarith
  have hnot_crit_G : ¬ IsSigmaCritical G G :=
    not_isSigmaCritical_of_deleteEdge_eq G 0 3 3 h03 hG_val hdel_val hT_ex
  have hnot_crit : ¬ IsSigmaCritical G (edgeSupportGraph B) := by
    rw [hB_supp]
    exact hnot_crit_G
  have hnot_cp : ¬ (∃ (k : ℕ) (x : Fin k → Fin 6 → ℝ),
      (∀ l i, 0 ≤ x l i) ∧
      ∀ i j, B i j = ∑ l : Fin k, x l i * x l j) := by
    rintro ⟨k, x, hx_nn, hB_cp⟩
    exact hB_ne (cp_optimal_eq_13_14 G hG B hB_feas hB_obj k x hx_nn hB_cp)
  exact ⟨G, B, hB_opt, hB_obj, hB_supp, h03, hG_val, hdel_val, hnot_crit, hnot_cp⟩

end SchrijverCritical

end

end
