module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Weight
public import Gluing

/-!
# Solution: Unconditional Infinite Families of Sharp Width-4 Projective-Line Extremizers

Proves all three target theorems in `InfiniteGeometricExtremizers`:
1. `exists_sharp_width_four_projective_line`: for every `m ≥ 1` and `d ∈ {2, 3, 4}`,
   constructs a `4`-uniform family `A` and `d`-set `D` on `17^m + 1 + d` colors with
   exact ratio `indexedWeight 4 (D :: A) / indexedWeight 4 A = d / (d + 3)`.
2. `exists_exact_4_7_family`: special case `d = 4` attaining exact ratio `4 / 7` on
   `17^m + 5` colors for every `m ≥ 1`.
3. `refutes_conjecture_8_3_width_four_infinitely_many`: infinitely many width-`4`
   counterexamples to Conjecture 8.3 (`< 1 - exp (-1)`).
-/

@[expose] public section

namespace InfiniteGeometricExtremizers

/-- The color set (union of all lists) of a finite indexed family of finite sets. -/
def indexedColors {γ : Type} [DecidableEq γ] (A : List (Finset γ)) : Finset γ :=
  A.foldr (· ∪ ·) ∅

/-- A hitting set of a finite indexed family `A` is a subset of its color set
meeting every list in `A`. -/
def indexedHits {γ : Type} [DecidableEq γ] (A : List (Finset γ)) (T : Finset γ) : Prop :=
  T ⊆ indexedColors A ∧ ∀ L ∈ A, (T ∩ L).Nonempty

/-- An inclusion-minimal hitting set of `A`. -/
def indexedMinHit {γ : Type} [DecidableEq γ] (A : List (Finset γ)) (T : Finset γ) : Prop :=
  indexedHits A T ∧ ∀ S ⊆ T, indexedHits A S → S = T

/-- For `s ≥ 1`, the hitting-set weight `W_s(A) = ∑_{T ∈ H(A)} s^{-|T|}`. -/
noncomputable def indexedWeight {γ : Type} [DecidableEq γ] (s : ℕ) (A : List (Finset γ)) : ℝ :=
  open Classical in
  ∑ T ∈ ((indexedColors A).powerset.filter fun T => indexedMinHit A T), ((s : ℝ) ^ T.card)⁻¹

private lemma indexedWeight_eq_weight {γ : Type} [Fintype γ] [DecidableEq γ]
    (s : ℕ) (A : List (Finset γ)) :
    indexedWeight s A = (Sharp.weight s A.toFinset : ℝ) :=
  Sharp.weight_eq_indexed A rfl (indexedMinHit A) (fun _ => Iff.rfl) s

theorem exists_sharp_width_four_projective_line
    (m d : ℕ) (hm : 1 ≤ m) (hd2 : 2 ≤ d) (hd4 : d ≤ 4) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : List (Finset V)) (D : Finset V),
      Fintype.card V = 17 ^ m + 1 + d ∧
      (∀ L ∈ A, L.card = 4) ∧
      D.card = d ∧
      0 < indexedWeight 4 A ∧
      indexedWeight 4 (D :: A) / indexedWeight 4 A = (d : ℝ) / (d + 3 : ℕ) := by
  letI : Fintype (CircleDesign.Pt m) := CircleDesign.ptFintype m
  letI : DecidableEq (CircleDesign.Pt m) := Classical.decEq (CircleDesign.Pt m)
  obtain ⟨A₀, D, hA₀, hD, hwpos, hratio⟩ :=
    Gluing.exists_sharp_data_ratio m d hm (by omega) (by omega)
  refine ⟨CircleDesign.Pt m ⊕ Fin d, inferInstance, inferInstance, A₀.toList, D, ?_, ?_, hD, ?_, ?_⟩
  · rw [Fintype.card_sum, CircleDesign.pt_card m hm, Fintype.card_fin]
  · intro L hL
    exact hA₀ L (Finset.mem_toList.mp hL)
  · rw [indexedWeight_eq_weight]
    simp only [Finset.toList_toFinset]
    exact_mod_cast hwpos
  · rw [indexedWeight_eq_weight, indexedWeight_eq_weight]
    simp only [List.toFinset_cons, Finset.toList_toFinset]
    have hcast : ((Sharp.weight 4 (insert D A₀) / Sharp.weight 4 A₀ : ℚ) : ℝ) =
        (((d : ℚ) / (3 + d : ℕ) : ℚ) : ℝ) := congrArg Rat.cast hratio
    push_cast at hcast ⊢
    rwa [add_comm (3 : ℝ) (d : ℝ)] at hcast

theorem exists_exact_4_7_family (m : ℕ) (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : List (Finset V)) (D : Finset V),
      Fintype.card V = 17 ^ m + 5 ∧
      (∀ L ∈ A, L.card = 4) ∧
      D.card = 4 ∧
      0 < indexedWeight 4 A ∧
      indexedWeight 4 (D :: A) / indexedWeight 4 A = (4 : ℝ) / 7 := by
  obtain ⟨V, fV, dV, A, D, hcard, hA, hD, hwpos, hratio⟩ :=
    exists_sharp_width_four_projective_line m 4 hm (by decide) (by decide)
  refine ⟨V, fV, dV, A, D, by simpa [Nat.add_assoc] using hcard, hA, hD, hwpos, ?_⟩
  simpa using hratio

theorem refutes_conjecture_8_3_width_four_infinitely_many (m : ℕ) (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : List (Finset V)) (D : Finset V),
      Fintype.card V = 17 ^ m + 5 ∧
      (∀ L ∈ A, L.card = 4) ∧
      D.card = 4 ∧
      0 < indexedWeight 4 A ∧
      indexedWeight 4 (D :: A) < (1 - Real.exp (-1)) * indexedWeight 4 A := by
  obtain ⟨V, fV, dV, A, D, hcard, hA, hD, hwpos, hratio⟩ := exists_exact_4_7_family m hm
  letI := fV
  letI := dV
  refine ⟨V, fV, dV, A, D, hcard, hA, hD, hwpos, ?_⟩
  have hexp_ge : (5 : ℝ) / 2 ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    exact hsum
  have hexp_neg : Real.exp (-1) < (3 : ℝ) / 7 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hlt : (4 : ℝ) / 7 < 1 - Real.exp (-1) := by linarith
  have hdiv : indexedWeight 4 (D :: A) / indexedWeight 4 A < 1 - Real.exp (-1) := by
    rw [hratio]
    exact hlt
  exact (div_lt_iff₀ hwpos).mp hdiv

end InfiniteGeometricExtremizers
