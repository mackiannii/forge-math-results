module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Complex.Exponential

/-!
# Challenge: Exact `3/5` Sharpness of Allagan et al. Lemma 7.9 at `s = d = 3`

Formal specification of the hitting-set weight functional `W_s(A)` and the adjoining-one-list
problem from Allagan, Bobga, Pereyra, Ngwane, and Gao,
*Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs* (arXiv:2612.00371v1).

Main claimed results:
1. `AllaganSharpness35.exists_exact_sharpness_3_5`: There exists a `3`-uniform family `A` on
   `Fin 7` and a `3`-element set `D` attaining `W_3(A) = 10/27`, `W_3(A⁺) = 2/9`, and exact
   ratio `W_3(A⁺) = (3/5) * W_3(A)`, matching Lemma 7.9 (`t / (1 + t - 1/s)`) with equality.
2. `AllaganSharpness35.exact_sharpness_3_5` and `AllaganSharpness35.allagan_sharpness_3_5`:
   The explicit `10`-list `1`-factorization family `A10` on `Fin 7` with `D3 = {0, 1, 2}`
   achieves these exact values.
3. `AllaganSharpness35.refutes_sharp_adjunction_conjecture`: Direct corollary `¬ SharpAdjunctionConjecture`
   (prior refutation of Conjecture 8.3 at ratio `5/8` due to the Omega Institute, PR #38249).
-/

@[expose] public section

namespace AllaganSharpness35

/-- The color set (union of all lists) of a finite indexed family of finite lists. -/
def colorSet {α : Type} [DecidableEq α] (A : List (Finset α)) : Finset α :=
  A.foldr (· ∪ ·) ∅

/-- A hitting set of a finite indexed family `A` is a subset of its color set
meeting every list in `A`. -/
def IsHittingSet {α : Type} [DecidableEq α] (A : List (Finset α)) (T : Finset α) : Prop :=
  T ⊆ colorSet A ∧ ∀ L ∈ A, (T ∩ L).Nonempty

/-- An inclusion-minimal hitting set of `A`. -/
def IsMinimalHittingSet {α : Type} [DecidableEq α] (A : List (Finset α)) (T : Finset α) : Prop :=
  IsHittingSet A T ∧ ∀ S : Finset α, S ⊆ T → IsHittingSet A S → S = T

/-- The family `H(A)` of all inclusion-minimal hitting sets of `A`. -/
noncomputable def minimalHittingSets {α : Type} [DecidableEq α]
    (A : List (Finset α)) : Finset (Finset α) :=
  let P := (colorSet A).powerset
  let h := IsMinimalHittingSet A
  open Classical in
  P.filter h

/-- For `s ≥ 1`, the hitting-set weight `W_s(A) = ∑_{T ∈ H(A)} s^{-|T|}`. -/
noncomputable def weight {α : Type} [DecidableEq α] (s : ℕ) (A : List (Finset α)) : ℝ :=
  ∑ T ∈ minimalHittingSets A, ((s : ℝ) ^ T.card)⁻¹

/-- The family `A⁺` obtained by adjoining a list `D` to a finite indexed family `A`. -/
def adjoin {α : Type} (A : List (Finset α)) (D : Finset α) : List (Finset α) :=
  A ++ [D]

/-- Conjecture 8.3 (Sharp adjunction, Allagan et al., arXiv:2612.00371v1):
For any finite `s`-uniform family `A` and any `d`-set `D` (`0 ≤ d ≤ s`, `s ≥ 1`),
setting `t = d / s`, `W_s(A⁺) ≥ (1 - e^{-t}) W_s(A)`. -/
def SharpAdjunctionConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (s d : ℕ), 1 ≤ s → d ≤ s →
    ∀ (A : List (Finset α)), (∀ L ∈ A, L.card = s) →
      ∀ (D : Finset α), D.card = d →
        let t : ℝ := (d : ℝ) / (s : ℝ)
        weight s (adjoin A D) ≥ (1 - Real.exp (-t)) * weight s A

/-- The explicit self-dual `10`-list `3`-uniform family `A10` on `Fin 7 = {0,1,2} ⊔ {3,4,5,6}`
consisting of all `4` triples in `{3,4,5,6}` plus the `1`-factorization of `K_4` paired with
`{0,1,2}`. -/
def A10 : List (Finset (Fin 7)) :=
  [ {3, 4, 5}, {3, 4, 6}, {3, 5, 6}, {4, 5, 6},
    {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5} ]

/-- The adjoined `3`-element color set `D3 = {0, 1, 2}`. -/
def D3 : Finset (Fin 7) := {0, 1, 2}

theorem exact_sharpness_3_5 :
    weight 3 (adjoin A10 D3) = ((3 : ℝ) / 5) * weight 3 A10 := by
  sorry

theorem refutes_sharp_adjunction_conjecture : ¬ SharpAdjunctionConjecture := by
  sorry

theorem allagan_sharpness_3_5 :
    (∀ L ∈ A10, L.card = 3) ∧
    D3.card = 3 ∧
    weight 3 A10 = (10 : ℝ) / 27 ∧
    weight 3 (adjoin A10 D3) = (2 : ℝ) / 9 ∧
    weight 3 (adjoin A10 D3) = ((3 : ℝ) / 5) * weight 3 A10 ∧
    ¬ SharpAdjunctionConjecture := by
  sorry

theorem exists_exact_sharpness_3_5 :
    ∃ (A : List (Finset (Fin 7))) (D : Finset (Fin 7)),
      (∀ L ∈ A, L.card = 3) ∧
      D.card = 3 ∧
      weight 3 A = (10 : ℝ) / 27 ∧
      weight 3 (adjoin A D) = (2 : ℝ) / 9 ∧
      weight 3 (adjoin A D) = ((3 : ℝ) / 5) * weight 3 A := by
  sorry

end AllaganSharpness35
