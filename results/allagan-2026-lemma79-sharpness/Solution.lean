module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Solution: Exact `3/5` Sharpness of Allagan et al. Lemma 7.9 at `s = d = 3`

Standalone kernel-verified Lean 4.28.0 proof establishing that the self-dual `10`-list
`3`-uniform family `A10` on `Fin 7` with adjoined list `D3 = {0, 1, 2}` achieves:
- `weight 3 A10 = 10 / 27`,
- `weight 3 (adjoin A10 D3) = 2 / 9`,
- `weight 3 (adjoin A10 D3) = (3 / 5) * weight 3 A10`,
matching the unconditional Lemma 7.9 lower bound `t / (1 + t - 1 / s) = 3 / 5` of
Allagan et al. (`arXiv:2612.00371v1`) with exact equality, and implying
`¬ SharpAdjunctionConjecture` (prior refutation at ratio `5/8` due to the Omega Institute,
`trureturing` PR #38249).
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

/-- The exact family of `10` minimal hitting sets of `A10`. -/
private def M_A : Finset (Finset (Fin 7)) :=
  { {3, 4, 5}, {3, 4, 6}, {3, 5, 6}, {4, 5, 6},
    {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5} }

/-- The exact family of `6` minimal hitting sets of `adjoin A10 D3`. -/
private def M_AD : Finset (Finset (Fin 7)) :=
  { {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5} }

private lemma triple_card (a b c : Fin 7) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset (Fin 7)).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hbc]
  · simp [hab, hac]

theorem A10_uniform : ∀ L ∈ A10, L.card = 3 := by
  intro L hL
  simp only [A10, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact triple_card _ _ _ (by decide) (by decide) (by decide)

theorem D3_card : D3.card = 3 :=
  triple_card 0 1 2 (by decide) (by decide) (by decide)

private lemma colorSet_A10 : colorSet A10 = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true, colorSet, A10, List.foldr_cons, List.foldr_nil,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
  revert x
  decide

private lemma colorSet_adjoin : colorSet (adjoin A10 D3) = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true, colorSet, adjoin, A10, D3, List.cons_append, List.nil_append,
    List.foldr_cons, List.foldr_nil, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty, or_false]
  revert x
  decide

private lemma triple_isMinimalHittingSet (a b c : Fin 7)
    (hhit : ∀ L ∈ A10, a ∈ L ∨ b ∈ L ∨ c ∈ L)
    (La Lb Lc : Finset (Fin 7))
    (hLa : La ∈ A10) (hLb : Lb ∈ A10) (hLc : Lc ∈ A10)
    (ha : b ∉ La ∧ c ∉ La) (hb : a ∉ Lb ∧ c ∉ Lb) (hc : a ∉ Lc ∧ b ∉ Lc) :
    IsMinimalHittingSet A10 {a, b, c} := by
  refine ⟨⟨by rw [colorSet_A10]; exact Finset.subset_univ _, fun L hL => ?_⟩, ?_⟩
  · rcases hhit L hL with h1 | h2 | h3
    · exact ⟨a, Finset.mem_inter.mpr ⟨by simp, h1⟩⟩
    · exact ⟨b, Finset.mem_inter.mpr ⟨by simp, h2⟩⟩
    · exact ⟨c, Finset.mem_inter.mpr ⟨by simp, h3⟩⟩
  · intro S hST hS
    apply Finset.Subset.antisymm hST
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxa | hxb | hxc
    · rw [hxa]
      obtain ⟨y, hy⟩ := hS.2 La hLa
      have hyS : y ∈ S := (Finset.mem_inter.mp hy).1
      have hyL : y ∈ La := (Finset.mem_inter.mp hy).2
      have hyT : y ∈ ({a, b, c} : Finset (Fin 7)) := hST hyS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
      rcases hyT with hya | hyb | hyc
      · exact hya ▸ hyS
      · exact (ha.1 (hyb ▸ hyL)).elim
      · exact (ha.2 (hyc ▸ hyL)).elim
    · rw [hxb]
      obtain ⟨y, hy⟩ := hS.2 Lb hLb
      have hyS : y ∈ S := (Finset.mem_inter.mp hy).1
      have hyL : y ∈ Lb := (Finset.mem_inter.mp hy).2
      have hyT : y ∈ ({a, b, c} : Finset (Fin 7)) := hST hyS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
      rcases hyT with hya | hyb | hyc
      · exact (hb.1 (hya ▸ hyL)).elim
      · exact hyb ▸ hyS
      · exact (hb.2 (hyc ▸ hyL)).elim
    · rw [hxc]
      obtain ⟨y, hy⟩ := hS.2 Lc hLc
      have hyS : y ∈ S := (Finset.mem_inter.mp hy).1
      have hyL : y ∈ Lc := (Finset.mem_inter.mp hy).2
      have hyT : y ∈ ({a, b, c} : Finset (Fin 7)) := hST hyS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
      rcases hyT with hya | hyb | hyc
      · exact (hc.1 (hya ▸ hyL)).elim
      · exact (hc.2 (hyb ▸ hyL)).elim
      · exact hyc ▸ hyS

private lemma M_A_minimal (T : Finset (Fin 7)) (hT : T ∈ M_A) :
    IsMinimalHittingSet A10 T := by
  simp only [M_A, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine triple_isMinimalHittingSet 3 4 5 ?_ {2, 3, 6} {1, 4, 6} {0, 5, 6}
      (by simp [A10]) (by simp [A10]) (by simp [A10]) (by simp) (by simp) (by simp)
    intro L hL; simp only [A10, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · refine triple_isMinimalHittingSet 3 4 6 ?_ {1, 3, 5} {2, 4, 5} {0, 5, 6}
      (by simp [A10]) (by simp [A10]) (by simp [A10]) (by simp) (by simp) (by simp)
    intro L hL; simp only [A10, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · refine triple_isMinimalHittingSet 3 5 6 ?_ {0, 3, 4} {2, 4, 5} {1, 4, 6}
      (by simp [A10]) (by simp [A10]) (by simp [A10]) (by simp) (by simp) (by simp)
    intro L hL; simp only [A10, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · refine triple_isMinimalHittingSet 4 5 6 ?_ {0, 3, 4} {1, 3, 5} {2, 3, 6}
      (by simp [A10]) (by simp [A10]) (by simp [A10]) (by simp) (by simp) (by simp)
    intro L hL; simp only [A10, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · refine triple_isMinimalHittingSet 0 3 4 ?_ {0, 5, 6} {3, 5, 6} {4, 5, 6}
      (by simp [A10]) (by simp [A10]) (by simp [A10]) (by simp) (by simp) (by simp)
    intro L hL; simp only [A10, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · refine triple_isMinimalHittingSet 0 5 6 ?_ {0, 3, 4} {3, 4, 5} {3, 4, 6}
      (by simp [A10]) (by simp [A10]) (by simp [A10]) (by simp) (by simp) (by simp)
    intro L hL; simp only [A10, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · refine triple_isMinimalHittingSet 1 3 5 ?_ {1, 4, 6} {3, 4, 6} {4, 5, 6}
      (by simp [A10]) (by simp [A10]) (by simp [A10]) (by simp) (by simp) (by simp)
    intro L hL; simp only [A10, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · refine triple_isMinimalHittingSet 1 4 6 ?_ {1, 3, 5} {3, 4, 5} {3, 5, 6}
      (by simp [A10]) (by simp [A10]) (by simp [A10]) (by simp) (by simp) (by simp)
    intro L hL; simp only [A10, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · refine triple_isMinimalHittingSet 2 3 6 ?_ {2, 4, 5} {3, 4, 5} {4, 5, 6}
      (by simp [A10]) (by simp [A10]) (by simp [A10]) (by simp) (by simp) (by simp)
    intro L hL; simp only [A10, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · refine triple_isMinimalHittingSet 2 4 5 ?_ {2, 3, 6} {3, 4, 6} {3, 5, 6}
      (by simp [A10]) (by simp [A10]) (by simp [A10]) (by simp) (by simp) (by simp)
    intro L hL; simp only [A10, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma hittingSet_A10_contains_M_A (T : Finset (Fin 7)) (hT : IsHittingSet A10 T) :
    ∃ U ∈ M_A, U ⊆ T := by
  have hit : ∀ L ∈ A10, ∃ x ∈ L, x ∈ T := by
    intro L hL
    obtain ⟨x, hx⟩ := hT.2 L hL
    exact ⟨x, (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩
  have hsub : ∀ a b c : Fin 7, a ∈ T → b ∈ T → c ∈ T → ({a, b, c} : Finset (Fin 7)) ⊆ T := by
    intro a b c ha hb hc x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  by_cases h3 : (3 : Fin 7) ∈ T <;>
  by_cases h4 : (4 : Fin 7) ∈ T <;>
  by_cases h5 : (5 : Fin 7) ∈ T <;>
  by_cases h6 : (6 : Fin 7) ∈ T
  · exact ⟨{3, 4, 5}, by simp [M_A], hsub 3 4 5 h3 h4 h5⟩
  · exact ⟨{3, 4, 5}, by simp [M_A], hsub 3 4 5 h3 h4 h5⟩
  · exact ⟨{3, 4, 6}, by simp [M_A], hsub 3 4 6 h3 h4 h6⟩
  · have h0 : (0 : Fin 7) ∈ T := by
      obtain ⟨x, hxL, hxT⟩ := hit {0, 5, 6} (by simp [A10])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
      rcases hxL with rfl | rfl | rfl
      · exact hxT
      · exact (h5 hxT).elim
      · exact (h6 hxT).elim
    exact ⟨{0, 3, 4}, by simp [M_A], hsub 0 3 4 h0 h3 h4⟩
  · exact ⟨{3, 5, 6}, by simp [M_A], hsub 3 5 6 h3 h5 h6⟩
  · have h1 : (1 : Fin 7) ∈ T := by
      obtain ⟨x, hxL, hxT⟩ := hit {1, 4, 6} (by simp [A10])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
      rcases hxL with rfl | rfl | rfl
      · exact hxT
      · exact (h4 hxT).elim
      · exact (h6 hxT).elim
    exact ⟨{1, 3, 5}, by simp [M_A], hsub 1 3 5 h1 h3 h5⟩
  · have h2 : (2 : Fin 7) ∈ T := by
      obtain ⟨x, hxL, hxT⟩ := hit {2, 4, 5} (by simp [A10])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
      rcases hxL with rfl | rfl | rfl
      · exact hxT
      · exact (h4 hxT).elim
      · exact (h5 hxT).elim
    exact ⟨{2, 3, 6}, by simp [M_A], hsub 2 3 6 h2 h3 h6⟩
  · exfalso
    obtain ⟨x, hxL, hxT⟩ := hit {4, 5, 6} (by simp [A10])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
    rcases hxL with rfl | rfl | rfl
    · exact h4 hxT
    · exact h5 hxT
    · exact h6 hxT
  · exact ⟨{4, 5, 6}, by simp [M_A], hsub 4 5 6 h4 h5 h6⟩
  · have h2 : (2 : Fin 7) ∈ T := by
      obtain ⟨x, hxL, hxT⟩ := hit {2, 3, 6} (by simp [A10])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
      rcases hxL with rfl | rfl | rfl
      · exact hxT
      · exact (h3 hxT).elim
      · exact (h6 hxT).elim
    exact ⟨{2, 4, 5}, by simp [M_A], hsub 2 4 5 h2 h4 h5⟩
  · have h1 : (1 : Fin 7) ∈ T := by
      obtain ⟨x, hxL, hxT⟩ := hit {1, 3, 5} (by simp [A10])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
      rcases hxL with rfl | rfl | rfl
      · exact hxT
      · exact (h3 hxT).elim
      · exact (h5 hxT).elim
    exact ⟨{1, 4, 6}, by simp [M_A], hsub 1 4 6 h1 h4 h6⟩
  · exfalso
    obtain ⟨x, hxL, hxT⟩ := hit {3, 5, 6} (by simp [A10])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
    rcases hxL with rfl | rfl | rfl
    · exact h3 hxT
    · exact h5 hxT
    · exact h6 hxT
  · have h0 : (0 : Fin 7) ∈ T := by
      obtain ⟨x, hxL, hxT⟩ := hit {0, 3, 4} (by simp [A10])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
      rcases hxL with rfl | rfl | rfl
      · exact hxT
      · exact (h3 hxT).elim
      · exact (h4 hxT).elim
    exact ⟨{0, 5, 6}, by simp [M_A], hsub 0 5 6 h0 h5 h6⟩
  · exfalso
    obtain ⟨x, hxL, hxT⟩ := hit {3, 4, 6} (by simp [A10])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
    rcases hxL with rfl | rfl | rfl
    · exact h3 hxT
    · exact h4 hxT
    · exact h6 hxT
  · exfalso
    obtain ⟨x, hxL, hxT⟩ := hit {3, 4, 5} (by simp [A10])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
    rcases hxL with rfl | rfl | rfl
    · exact h3 hxT
    · exact h4 hxT
    · exact h5 hxT
  · exfalso
    obtain ⟨x, hxL, hxT⟩ := hit {3, 4, 5} (by simp [A10])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
    rcases hxL with rfl | rfl | rfl
    · exact h3 hxT
    · exact h4 hxT
    · exact h5 hxT

private theorem minimalHittingSets_A10 : minimalHittingSets A10 = M_A := by
  ext T
  simp only [minimalHittingSets, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨_, hmin⟩
    obtain ⟨U, hUM, hUT⟩ := hittingSet_A10_contains_M_A T hmin.1
    have hEq : U = T := hmin.2 U hUT (M_A_minimal U hUM).1
    exact hEq ▸ hUM
  · intro hT
    exact ⟨by rw [colorSet_A10]; exact Finset.subset_univ T, M_A_minimal T hT⟩

private lemma M_AD_sub_M_A_and_hits_D3 (T : Finset (Fin 7)) (hT : T ∈ M_AD) :
    T ∈ M_A ∧ (T ∩ D3).Nonempty := by
  simp only [M_AD, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp [M_A], ⟨0, by simp [D3]⟩⟩
  · exact ⟨by simp [M_A], ⟨0, by simp [D3]⟩⟩
  · exact ⟨by simp [M_A], ⟨1, by simp [D3]⟩⟩
  · exact ⟨by simp [M_A], ⟨1, by simp [D3]⟩⟩
  · exact ⟨by simp [M_A], ⟨2, by simp [D3]⟩⟩
  · exact ⟨by simp [M_A], ⟨2, by simp [D3]⟩⟩

private lemma M_AD_minimal (T : Finset (Fin 7)) (hT : T ∈ M_AD) :
    IsMinimalHittingSet (adjoin A10 D3) T := by
  have ⟨hTA, hTD⟩ := M_AD_sub_M_A_and_hits_D3 T hT
  have hminA := M_A_minimal T hTA
  refine ⟨⟨by rw [colorSet_adjoin]; exact Finset.subset_univ T, ?_⟩, ?_⟩
  · intro L hL
    simp only [adjoin, List.mem_append, List.mem_singleton] at hL
    rcases hL with hLA | rfl
    · exact hminA.1.2 L hLA
    · exact hTD
  · intro S hST hS
    refine hminA.2 S hST ⟨by rw [colorSet_A10]; exact Finset.subset_univ S, ?_⟩
    intro L hLA
    exact hS.2 L (by simp [adjoin, hLA])

private lemma hittingSet_adjoin_contains_M_AD (T : Finset (Fin 7))
    (hT : IsHittingSet (adjoin A10 D3) T) : ∃ V ∈ M_AD, V ⊆ T := by
  have hTA : IsHittingSet A10 T :=
    ⟨by rw [colorSet_A10]; exact Finset.subset_univ T,
     fun L hLA => hT.2 L (by simp [adjoin, hLA])⟩
  obtain ⟨U, hUM, hUT⟩ := hittingSet_A10_contains_M_A T hTA
  obtain ⟨d, hd⟩ := hT.2 D3 (by simp [adjoin])
  have hdT : d ∈ T := (Finset.mem_inter.mp hd).1
  have hdD : d ∈ D3 := (Finset.mem_inter.mp hd).2
  have hsub : ∀ a b c : Fin 7, a ∈ T → b ∈ T → c ∈ T → ({a, b, c} : Finset (Fin 7)) ⊆ T := by
    intro a b c ha hb hc x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by
    simpa [D3] using hdD
  simp only [M_A, Finset.mem_insert, Finset.mem_singleton] at hUM
  rcases hUM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h3 : (3 : Fin 7) ∈ T := hUT (by simp)
    have h4 : (4 : Fin 7) ∈ T := hUT (by simp)
    have h5 : (5 : Fin 7) ∈ T := hUT (by simp)
    rcases hd_cases with rfl | rfl | rfl
    · exact ⟨{0, 3, 4}, by simp [M_AD], hsub 0 3 4 hdT h3 h4⟩
    · exact ⟨{1, 3, 5}, by simp [M_AD], hsub 1 3 5 hdT h3 h5⟩
    · exact ⟨{2, 4, 5}, by simp [M_AD], hsub 2 4 5 hdT h4 h5⟩
  · have h3 : (3 : Fin 7) ∈ T := hUT (by simp)
    have h4 : (4 : Fin 7) ∈ T := hUT (by simp)
    have h6 : (6 : Fin 7) ∈ T := hUT (by simp)
    rcases hd_cases with rfl | rfl | rfl
    · exact ⟨{0, 3, 4}, by simp [M_AD], hsub 0 3 4 hdT h3 h4⟩
    · exact ⟨{1, 4, 6}, by simp [M_AD], hsub 1 4 6 hdT h4 h6⟩
    · exact ⟨{2, 3, 6}, by simp [M_AD], hsub 2 3 6 hdT h3 h6⟩
  · have h3 : (3 : Fin 7) ∈ T := hUT (by simp)
    have h5 : (5 : Fin 7) ∈ T := hUT (by simp)
    have h6 : (6 : Fin 7) ∈ T := hUT (by simp)
    rcases hd_cases with rfl | rfl | rfl
    · exact ⟨{0, 5, 6}, by simp [M_AD], hsub 0 5 6 hdT h5 h6⟩
    · exact ⟨{1, 3, 5}, by simp [M_AD], hsub 1 3 5 hdT h3 h5⟩
    · exact ⟨{2, 3, 6}, by simp [M_AD], hsub 2 3 6 hdT h3 h6⟩
  · have h4 : (4 : Fin 7) ∈ T := hUT (by simp)
    have h5 : (5 : Fin 7) ∈ T := hUT (by simp)
    have h6 : (6 : Fin 7) ∈ T := hUT (by simp)
    rcases hd_cases with rfl | rfl | rfl
    · exact ⟨{0, 5, 6}, by simp [M_AD], hsub 0 5 6 hdT h5 h6⟩
    · exact ⟨{1, 4, 6}, by simp [M_AD], hsub 1 4 6 hdT h4 h6⟩
    · exact ⟨{2, 4, 5}, by simp [M_AD], hsub 2 4 5 hdT h4 h5⟩
  · exact ⟨{0, 3, 4}, by simp [M_AD], hUT⟩
  · exact ⟨{0, 5, 6}, by simp [M_AD], hUT⟩
  · exact ⟨{1, 3, 5}, by simp [M_AD], hUT⟩
  · exact ⟨{1, 4, 6}, by simp [M_AD], hUT⟩
  · exact ⟨{2, 3, 6}, by simp [M_AD], hUT⟩
  · exact ⟨{2, 4, 5}, by simp [M_AD], hUT⟩

private theorem minimalHittingSets_adjoin : minimalHittingSets (adjoin A10 D3) = M_AD := by
  ext T
  simp only [minimalHittingSets, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨_, hmin⟩
    obtain ⟨V, hVM, hVT⟩ := hittingSet_adjoin_contains_M_AD T hmin.1
    have hEq : V = T := hmin.2 V hVT (M_AD_minimal V hVM).1
    exact hEq ▸ hVM
  · intro hT
    exact ⟨by rw [colorSet_adjoin]; exact Finset.subset_univ T, M_AD_minimal T hT⟩

private lemma M_A_card : M_A.card = 10 := by
  simp only [M_A]
  repeat rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.ext_iff]
    decide)]
  rw [Finset.card_singleton]

private lemma M_AD_card : M_AD.card = 6 := by
  simp only [M_AD]
  repeat rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.ext_iff]
    decide)]
  rw [Finset.card_singleton]

theorem weight_A10 : weight 3 A10 = (10 : ℝ) / 27 := by
  unfold weight
  rw [minimalHittingSets_A10]
  have hcard : ∀ T ∈ M_A, T.card = 3 := by
    intro T hT
    simp only [M_A, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact triple_card _ _ _ (by decide) (by decide) (by decide)
  rw [Finset.sum_congr rfl fun T hT => by rw [hcard T hT]]
  rw [Finset.sum_const, M_A_card]
  norm_num

theorem weight_adjoin : weight 3 (adjoin A10 D3) = (2 : ℝ) / 9 := by
  unfold weight
  rw [minimalHittingSets_adjoin]
  have hcard : ∀ T ∈ M_AD, T.card = 3 := by
    intro T hT
    simp only [M_AD, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact triple_card _ _ _ (by decide) (by decide) (by decide)
  rw [Finset.sum_congr rfl fun T hT => by rw [hcard T hT]]
  rw [Finset.sum_const, M_AD_card]
  norm_num

/-- Exact sharpness at `s = d = 3`: achieves the Allagan et al. Lemma 7.9 lower bound `3/5`. -/
theorem exact_sharpness_3_5 :
    weight 3 (adjoin A10 D3) = ((3 : ℝ) / 5) * weight 3 A10 := by
  rw [weight_adjoin, weight_A10]
  norm_num

/-- Direct refutation of Allagan et al. Conjecture 8.3 via `3 / 5 < 1 - exp (-1)`
(prior refutation at ratio `5 / 8` due to the Omega Institute, PR #38249). -/
theorem refutes_sharp_adjunction_conjecture : ¬ SharpAdjunctionConjecture := by
  intro hconj
  have hspec := hconj (Fin 7) 3 3 (by decide) (by decide) A10 A10_uniform D3 D3_card
  dsimp only at hspec
  rw [show (((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 1 by norm_num, weight_adjoin, weight_A10] at hspec
  have h6 : (7 : ℝ) / 6 < Real.exp ((1 : ℝ) / 6) := by
    have := Real.add_one_lt_exp (show ((1 : ℝ) / 6) ≠ 0 by norm_num)
    linarith
  have hpow : ((7 : ℝ) / 6) ^ 6 < Real.exp ((1 : ℝ) / 6) ^ 6 :=
    pow_lt_pow_left₀ h6 (by positivity) (by decide)
  have hexp1 : (5 : ℝ) / 2 < Real.exp 1 := by
    have hmul : Real.exp ((1 : ℝ) / 6) ^ 6 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hmul] at hpow
    linarith [show (5 : ℝ) / 2 < ((7 : ℝ) / 6) ^ 6 by norm_num]
  have hexp_neg : Real.exp (-1) < (2 : ℝ) / 5 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  linarith

/-- Bundled exact sharpness and refutation summary theorem. -/
theorem allagan_sharpness_3_5 :
    (∀ L ∈ A10, L.card = 3) ∧
    D3.card = 3 ∧
    weight 3 A10 = (10 : ℝ) / 27 ∧
    weight 3 (adjoin A10 D3) = (2 : ℝ) / 9 ∧
    weight 3 (adjoin A10 D3) = ((3 : ℝ) / 5) * weight 3 A10 ∧
    ¬ SharpAdjunctionConjecture :=
  ⟨A10_uniform, D3_card, weight_A10, weight_adjoin, exact_sharpness_3_5,
   refutes_sharp_adjunction_conjecture⟩

/-- Purely existential sharpness statement at `s = d = 3`. -/
theorem exists_exact_sharpness_3_5 :
    ∃ (A : List (Finset (Fin 7))) (D : Finset (Fin 7)),
      (∀ L ∈ A, L.card = 3) ∧
      D.card = 3 ∧
      weight 3 A = (10 : ℝ) / 27 ∧
      weight 3 (adjoin A D) = (2 : ℝ) / 9 ∧
      weight 3 (adjoin A D) = ((3 : ℝ) / 5) * weight 3 A :=
  ⟨A10, D3, A10_uniform, D3_card, weight_A10, weight_adjoin, exact_sharpness_3_5⟩

end AllaganSharpness35
