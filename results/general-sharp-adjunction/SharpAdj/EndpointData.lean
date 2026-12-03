module

public import SharpAdj.Blocker

@[expose] public section

namespace Sharp
open Finset

def binaryExample : Data (Fin 3) (Fin 2) 1 where
  bare := {{0}}
  facet := {{0,1},{0,2}}
  mark F := F.erase 0
  color F := if 1 ∈ F then 0 else 1
  bare_card := by decide
  facet_card := by decide
  mark_card := by decide
  mark_sub := by decide
  mark_unique := by decide
  bare_unmarked := by decide
  small := by decide
  no_large := by decide
  rainbow := by decide

variable {γ : Type} [DecidableEq γ]

def indexedColors (A : List (Finset γ)) : Finset γ := A.foldr (· ∪ ·) ∅

def indexedHits (A : List (Finset γ)) (T : Finset γ) : Prop :=
  T ⊆ indexedColors A ∧ ∀ L ∈ A, (T ∩ L).Nonempty

def indexedMinHit (A : List (Finset γ)) (T : Finset γ) : Prop :=
  indexedHits A T ∧ ∀ S ⊆ T, indexedHits A S → S=T

private theorem mem_colors (A : List (Finset γ)) (x : γ) :
    x ∈ indexedColors A ↔ ∃ U ∈ A, x ∈ U := by
  induction A with
  | nil => simp [indexedColors]
  | cons a t ih => simpa [indexedColors,List.foldr_cons] using
        (show x ∈ a ∪ indexedColors t ↔ _ by simp [ih])

private theorem restrict_colors {A : List (Finset γ)} {T : Finset γ} (h : Hits A.toFinset T) :
    Hits A.toFinset (T ∩ indexedColors A) := by
  intro U hU
  obtain ⟨x,hx⟩ := h U hU
  obtain ⟨ht,hu⟩ := mem_inter.mp hx
  exact ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨ht,(mem_colors A x).mpr ⟨U,List.mem_toFinset.mp hU,hu⟩⟩,hu⟩⟩

theorem indexed_iff (A : List (Finset γ)) (T : Finset γ) : indexedMinHit A T ↔ MinHit A.toFinset T := by
  constructor
  · rintro ⟨⟨hc,hh⟩,hm⟩
    exact ⟨fun U h => hh U (List.mem_toFinset.mp h), fun S hi hs =>
      hm S hi ⟨hi.trans hc,fun U h => hs U (List.mem_toFinset.mpr h)⟩⟩
  · rintro ⟨hh,hm⟩
    have he := hm _ inter_subset_left (restrict_colors hh)
    have hc : T ⊆ indexedColors A := by
      intro x hx
      exact (mem_inter.mp (he.symm ▸ hx : x ∈ T ∩ indexedColors A)).2
    exact ⟨⟨hc,fun U h => hh U (List.mem_toFinset.mpr h)⟩, fun S hi hs =>
      hm S hi (fun U h => hs.2 U (List.mem_toFinset.mp h))⟩

end Sharp

namespace Sharp
open Finset
variable {γ : Type} [DecidableEq γ] [Fintype γ]

theorem one_list (T : Finset γ) : MinHit {univ} T ↔ ∃ x : γ, T={x} := by
  constructor
  · rintro ⟨hh,hm⟩
    have ht : T.Nonempty := by simpa using hh univ (by simp)
    obtain ⟨x,hx⟩ := ht
    exact ⟨x,(hm {x} (singleton_subset_iff.mpr hx) (by simp [Hits])).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨by simp [Hits], ?_⟩
    intro S hi hS
    have hs : S.Nonempty := by simpa using hS univ (by simp)
    rcases hs with ⟨y,hy⟩
    have he := mem_singleton.mp (hi hy)
    exact Subset.antisymm hi (singleton_subset_iff.mpr (he ▸ hy))

theorem one_marker (c : γ) (T : Finset γ) : MinHit (insert {c} {univ}) T ↔ T={c} := by
  constructor
  · rintro ⟨hh,hm⟩
    have hc : c ∈ T := by simpa [Finset.Nonempty] using hh {c} (by simp)
    exact (hm {c} (singleton_subset_iff.mpr hc) (by simp [Hits])).symm
  · rintro rfl
    refine ⟨by simp [Hits],?_⟩
    intro S hi hs
    have hc : c ∈ S := by simpa [Finset.Nonempty] using hs {c} (by simp)
    exact Subset.antisymm hi (singleton_subset_iff.mpr hc)
end Sharp

end
