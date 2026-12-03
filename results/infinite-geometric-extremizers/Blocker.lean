module

public import Interface
public import Mathlib.Tactic.Push

/-!
# Classification of Minimal Hitting Sets

Classifies all inclusion-minimal hitting sets of `base K` (`base_iff`) and of
`insert (markers α β) (base K)` (`adjoin_iff`) under `mark_color_agree`.
-/

@[expose] public section

namespace Sharp
open Finset
variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] {r : ℕ}
variable [Fintype α]

private theorem meets_split (T : Finset (α ⊕ β)) (U : Finset α) (Z : Finset β) :
    (T ∩ U.disjSum Z).Nonempty ↔ ¬U ⊆ T.toLeftᶜ ∨ ∃ z ∈ Z, z ∈ T.toRight := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨ht, he⟩ := mem_inter.mp ha
    cases a with
    | inl a =>
      left
      intro h
      exact (mem_compl.mp (h (inl_mem_disjSum.mp he))) (mem_toLeft.mpr ht)
    | inr b => exact Or.inr ⟨b, inr_mem_disjSum.mp he, mem_toRight.mpr ht⟩
  · rintro (h | ⟨b, hb, ht⟩)
    · obtain ⟨a, ha, ht⟩ := Finset.not_subset.mp h
      exact ⟨.inl a, mem_inter.mpr ⟨mem_toLeft.mp (by simpa using ht), inl_mem_disjSum.mpr ha⟩⟩
    · exact ⟨.inr b, mem_inter.mpr ⟨mem_toRight.mp ht, inr_mem_disjSum.mpr hb⟩⟩

private theorem hits_iff (K : Data α β r) (T : Finset (α ⊕ β)) :
    Hits (base K) T ↔
    (∀ U : Finset α, U.card = r + 1 → U ∉ K.facet → ¬U ⊆ T.toLeftᶜ) ∧
    (∀ F ∈ K.facet, K.mark F ⊆ T.toLeftᶜ → K.color F ∈ T.toRight) := by
  constructor
  · intro h
    constructor
    · intro U hu hn
      have hx := h (U.disjSum (∅ : Finset β))
        (mem_union_left _ (mem_image.mpr ⟨U, by simp [hu, hn], rfl⟩))
      simpa using (meets_split T U (∅ : Finset β)).mp hx
    · intro F hf hs
      have hx := h ((K.mark F).disjSum {K.color F})
        (mem_union_right _ (mem_image.mpr ⟨F, hf, rfl⟩))
      simpa [meets_split, hs] using hx
  · rintro ⟨h0, h1⟩ L hL
    rcases mem_union.mp hL with he | hm
    · rcases mem_image.mp he with ⟨U, hU, rfl⟩
      obtain ⟨hu, hn⟩ := (mem_filter.mp hU).2
      exact (meets_split ..).mpr (Or.inl (h0 U hu hn))
    · rcases mem_image.mp hm with ⟨F, hF, rfl⟩
      apply (meets_split ..).mpr
      by_cases hi : K.mark F ⊆ T.toLeftᶜ
      · exact Or.inr ⟨_, mem_singleton_self _, h1 F hF hi⟩
      · exact Or.inl hi

private theorem old_bare (K : Data α β r) {B} (hb : B ∈ K.bare) : Hits (base K) (bareT B) := by
  apply (hits_iff ..).mpr
  simp only [bareT, toLeft_disjSum, compl_compl, toRight_disjSum]
  constructor
  · intro U hu _ hi
    have := card_le_card hi
    have := K.bare_card B hb
    omega
  · intro F hf hi
    exact (K.bare_unmarked B hb F hf hi).elim

private theorem old_hit (K : Data α β r) {F} (hf : F ∈ K.facet) : Hits (base K) (hitT K F) := by
  apply (hits_iff ..).mpr
  simp only [hitT, toLeft_disjSum, compl_compl, toRight_disjSum]
  constructor
  · intro U hu hn hi
    have heq : U = F := eq_of_subset_of_card_le hi (by rw [hu, K.facet_card F hf])
    exact hn (heq ▸ hf)
  · intro G hg hi
    rw [K.mark_color_agree F hf G hg hi]
    simp

omit [DecidableEq β] in
private theorem hit_le (K : Data α β r) {T : Finset (α ⊕ β)} {F : Finset α}
    (hF : T.toLeftᶜ ⊆ F) (hc : K.color F ∈ T.toRight) : hitT K F ⊆ T := by
  apply disjSum_subset.mpr
  constructor
  · simpa only [compl_compl] using Finset.compl_subset_compl.mpr hF
  · simpa using hc

private theorem covers_old (K : Data α β r) {T : Finset (α ⊕ β)} (h : Hits (base K) T) :
    (∃ B ∈ K.bare, bareT B ⊆ T) ∨ ∃ F ∈ K.facet, hitT K F ⊆ T := by
  obtain ⟨h0, h1⟩ := (hits_iff K T).mp h
  let X := T.toLeftᶜ
  have hbound : X.card ≤ r + 1 := by
    by_contra! hbad
    obtain ⟨U, hU, hu, hnot⟩ := K.no_large X hbad
    exact h0 U hu hnot hU
  by_cases hsmall : X.card ≤ r
  · rcases K.small X hsmall with ⟨B, hb, hx⟩ | ⟨F, hf, he⟩
    · left
      refine ⟨B, hb, disjSum_subset.mpr ⟨?_, empty_subset _⟩⟩
      simpa only [X, compl_compl] using Finset.compl_subset_compl.mpr hx
    · right
      exact ⟨F, hf, hit_le K (show X ⊆ F by rw [he]; exact K.mark_sub F hf)
        (h1 F hf (show K.mark F ⊆ X by rw [he]))⟩
  · have hx : X.card = r + 1 := by omega
    have hf : X ∈ K.facet := by
      by_contra hn
      exact h0 X hx hn Subset.rfl
    exact Or.inr ⟨X, hf, hit_le K Subset.rfl (h1 X hf (K.mark_sub X hf))⟩

private theorem adjoin_hits [Fintype β] (K : Data α β r) (T : Finset (α ⊕ β)) :
    Hits (insert (markers α β) (base K)) T ↔ Hits (base K) T ∧ T.toRight.Nonempty := by
  simp [Hits, markers, and_comm, Finset.Nonempty]

private theorem uniform_minimal (A : Finset (Finset γ)) (P : Finset γ → Prop) (n : ℕ)
    (hs : ∀ S, P S → Hits A S ∧ S.card = n)
    (hc : ∀ S, Hits A S → ∃ U ⊆ S, P U) (T) : MinHit A T ↔ P T := by
  constructor
  · rintro ⟨hh, hm⟩
    obtain ⟨U, hi, hU⟩ := hc T hh
    simpa only [hm U hi (hs U hU).1] using hU
  · intro hT
    refine ⟨(hs T hT).1, ?_⟩
    intro S hi hS
    obtain ⟨U, hu, hU⟩ := hc S hS
    have hcard := card_le_card hu
    rw [(hs U hU).2, ← (hs T hT).2] at hcard
    exact eq_of_subset_of_card_le hi hcard

theorem base_iff (K : Data α β r) (T : Finset (α ⊕ β)) :
    MinHit (base K) T ↔ (∃ B ∈ K.bare, T = bareT B) ∨ ∃ F ∈ K.facet, T = hitT K F := by
  apply uniform_minimal _ _ (Fintype.card α - r)
  · rintro S (⟨B, hB, rfl⟩ | ⟨F, hF, rfl⟩)
    · exact ⟨old_bare K hB, by simp [bareT, card_compl, K.bare_card B hB]⟩
    · refine ⟨old_hit K hF, ?_⟩
      have h := F.card_le_univ
      rw [K.facet_card F hF] at h
      simp [hitT, card_compl, K.facet_card F hF]; omega
  · intro S hS
    rcases covers_old K hS with ⟨B, hB, hi⟩ | ⟨F, hF, hi⟩
    · exact ⟨_, hi, Or.inl ⟨B, hB, rfl⟩⟩
    · exact ⟨_, hi, Or.inr ⟨F, hF, rfl⟩⟩

theorem adjoin_iff [Fintype β] (K : Data α β r) (T : Finset (α ⊕ β)) :
    MinHit (insert (markers α β) (base K)) T ↔ ∃ F ∈ K.facet, T = hitT K F := by
  apply uniform_minimal _ _ (Fintype.card α - r)
  · rintro S ⟨F, hF, rfl⟩
    refine ⟨(adjoin_hits ..).mpr ⟨old_hit K hF, by simp [hitT]⟩, ?_⟩
    have h := F.card_le_univ
    rw [K.facet_card F hF] at h
    simp [hitT, card_compl, K.facet_card F hF]; omega
  · intro S hS
    obtain ⟨hh, c, hc⟩ := (adjoin_hits ..).mp hS
    rcases covers_old K hh with ⟨B, hB, hi⟩ | ⟨F, hF, hi⟩
    · obtain ⟨F, hF, hsub, hcolor⟩ := K.rainbow B hB c
      have hx : S.toLeftᶜ ⊆ B := by
        have hleft := (disjSum_subset.mp hi).1
        simpa only [compl_compl] using Finset.compl_subset_compl.mpr hleft
      exact ⟨_, hit_le K (hx.trans hsub) (hcolor ▸ hc), F, hF, rfl⟩
    · exact ⟨_, hi, F, hF, rfl⟩

end Sharp
