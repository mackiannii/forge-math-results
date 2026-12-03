module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sum

/-!
# Combinatorial Interface for Weighted Adjunction Extremizers

Defines the finite incidence structure `Sharp.Data α β r` (using `mark_color_agree` so a marked
`r`-face may extend to multiple facets of the same color), hitting sets `Hits` / `MinHit`,
and the explicit base and marker-adjoined hypergraph families.
-/

@[expose] public section

namespace Sharp
open Finset

/-- Finite incidence conditions on exterior sets used to construct uniform hypergraph families. -/
structure Data (α β : Type) [DecidableEq α] (r : ℕ) where
  bare : Finset (Finset α)
  facet : Finset (Finset α)
  mark : Finset α → Finset α
  color : Finset α → β
  bare_card : ∀ B ∈ bare, B.card = r
  facet_card : ∀ F ∈ facet, F.card = r + 1
  mark_card : ∀ F ∈ facet, (mark F).card = r
  mark_sub : ∀ F ∈ facet, mark F ⊆ F
  mark_color_agree : ∀ F ∈ facet, ∀ G ∈ facet, mark G ⊆ F → color G = color F
  bare_unmarked : ∀ B ∈ bare, ∀ F ∈ facet, ¬ mark F ⊆ B
  small : ∀ X : Finset α, X.card ≤ r → (∃ B ∈ bare, X ⊆ B) ∨ (∃ F ∈ facet, X = mark F)
  no_large : ∀ X : Finset α, r + 1 < X.card → ∃ U ⊆ X, U.card = r + 1 ∧ U ∉ facet
  rainbow : ∀ B ∈ bare, ∀ c : β, ∃ F ∈ facet, B ⊆ F ∧ color F = c

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] {r : ℕ}

def Hits (A : Finset (Finset γ)) (T : Finset γ) : Prop :=
  ∀ L ∈ A, (T ∩ L).Nonempty

def MinHit (A : Finset (Finset γ)) (T : Finset γ) : Prop :=
  Hits A T ∧ ∀ S ⊆ T, Hits A S → S = T

variable [Fintype α] [Fintype β]

def bareT (B : Finset α) : Finset (α ⊕ β) :=
  Bᶜ.disjSum ∅

def hitT (K : Data α β r) (F : Finset α) : Finset (α ⊕ β) :=
  Fᶜ.disjSum {K.color F}

def markers (α β : Type) [Fintype β] : Finset (α ⊕ β) :=
  (∅ : Finset α).disjSum (univ : Finset β)

def base (K : Data α β r) : Finset (Finset (α ⊕ β)) :=
  ((univ.filter fun U : Finset α => U.card = r + 1 ∧ U ∉ K.facet).image
      fun U => U.disjSum (∅ : Finset β)) ∪
  (K.facet.image fun F => (K.mark F).disjSum {K.color F})

end Sharp
