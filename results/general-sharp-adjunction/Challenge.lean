module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Real.Basic

/-!
# Challenge: Exact Optimal Weighted Adjunction Constant `d / (s + d - 1)` for All `1 ≤ d ≤ s`

Formal problem specification for the exact sharpness and complete validity classification of
the adjoining-one-list hitting-set weight inequality of Allagan, Bobga, Pereyra, Ngwane,
and Gao (*Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs*,
arXiv:2612.00371v1, Lemma 7.9 and Conjecture 8.3).

Explicit published mathematical inputs (passed as theorem premises, NOT axioms):
1. `Sharp.Tile.CompleteDesignExistence`: The complete-host, multiplicity-one hypergraph
   decomposition theorem (Glock, Kühn, Lo, and Osthus, *Mem. AMS* 284 (2023), Theorem 1.1).
2. `lower : Sharp.BoundAt s d ((d : ℝ) / (s + d - 1))`: The universal lower bound of
   Allagan et al., Lemma 7.9.
-/

@[expose] public section

namespace Sharp.Tile

/-- The divisibility of the complete host. Testing all common divisors of the `i`-degrees
is equivalent to testing their gcd. -/
def HostDivisible {γ : Type} [DecidableEq γ] (H : Finset (Finset γ)) (r N : ℕ) : Prop :=
  ∀ i < r, ∀ b : ℕ, (∀ S : Finset γ, S.card = i → b ∣ (H.filter (fun E => S ⊆ E)).card) →
    b ∣ (N - i).choose (r - i)

/-- Complete-host case of the Glock–Kühn–Lo–Osthus existence theorem. A proposition,
not an axiom. An edge belongs to a copy precisely if it is the image of a pattern edge. -/
def CompleteDesignExistence : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (r : ℕ) (H : Finset (Finset γ)),
    2 ≤ r → r < Fintype.card γ → H.Nonempty → (∀ E ∈ H, E.card = r) →
    ∃ B, ∀ N ≥ B, HostDivisible H r N → ∃ k, ∃ e : Fin k → γ ↪ Fin N,
      ∀ R : Finset (Fin N), R.card = r → ∃! j, ∃ E ∈ H, E.map (e j) = R

end Sharp.Tile

namespace Sharp

open Finset

variable {γ : Type} [DecidableEq γ]

def indexedColors (A : List (Finset γ)) : Finset γ := A.foldr (· ∪ ·) ∅

def indexedHits (A : List (Finset γ)) (T : Finset γ) : Prop :=
  T ⊆ indexedColors A ∧ ∀ L ∈ A, (T ∩ L).Nonempty

def indexedMinHit (A : List (Finset γ)) (T : Finset γ) : Prop :=
  indexedHits A T ∧ ∀ S ⊆ T, indexedHits A S → S = T

/-- The real weight with indexed lists and the explicit union-of-colors convention. -/
noncomputable def indexedWeight (s : ℕ) (A : List (Finset γ)) : ℝ := by
  classical
  exact ∑ T ∈ ((indexedColors A).powerset.filter fun T => indexedMinHit A T), ((s : ℝ) ^ T.card)⁻¹

/-- A factor works for every indexed family of uniform lists at these integer parameters. -/
def BoundAt (s d : ℕ) (b : ℝ) : Prop :=
  ∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : List (Finset V)) (D : Finset V),
    (∀ L ∈ A, L.card = s) → D.card = d → b * indexedWeight s A ≤ indexedWeight s (D :: A)

/-- The sharp factor is strictly smaller than the proposed exponential factor exactly at `d ≥ 3`. -/
theorem factor_dichotomy (s d : ℕ) (hd : 0 < d) (hds : d ≤ s) :
    ((d : ℝ) / (s + d - 1) < 1 - Real.exp (-(d / s : ℝ)) ↔ 3 ≤ d) ∧
    (1 - Real.exp (-(d / s : ℝ)) < (d : ℝ) / (s + d - 1) ↔ d ≤ 2) := by
  sorry

/-- Universal attainment of `d / (s + d - 1)` for every `1 ≤ d ≤ s`, conditional on the
complete-host case of GKLO as an explicit mathematical premise. -/
theorem theorem_from_GKLO (design : Tile.CompleteDesignExistence) (s d : ℕ) (hd : 1 ≤ d) (hs : d ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : List (Finset V)) (D : Finset V),
      (∀ L ∈ A, L.card = s) ∧ D.card = d ∧ 0 < indexedWeight s A ∧
      indexedWeight s (D :: A) / indexedWeight s A = (d : ℝ) / (s + d - 1 : ℕ) := by
  sorry

/-- Counterexamples to Allagan et al. Conjecture 8.3 at every integer pair with `3 ≤ d ≤ s`,
conditional on the hypergraph design existence input to `theorem_from_GKLO`. -/
theorem indexed_counterexamples (design : Tile.CompleteDesignExistence) (s d : ℕ) (hd : 3 ≤ d) (hds : d ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : List (Finset V)) (D : Finset V),
      (∀ L ∈ A, L.card = s) ∧ D.card = d ∧ 0 < indexedWeight s A ∧
      indexedWeight s (D :: A) < (1 - Real.exp (-(d / s : ℝ))) * indexedWeight s A := by
  sorry

/-- Complete validity classification of Conjecture 8.3: the exponential lower bound
`1 - exp(-d/s)` holds universally at `(s, d)` if and only if `d ≤ 2`. -/
theorem exponential_bound_iff (design : Tile.CompleteDesignExistence) (s d : ℕ) (hd : 0 < d) (hds : d ≤ s)
    (lower : BoundAt s d ((d : ℝ) / (s + d - 1))) : BoundAt s d (1 - Real.exp (-(d / s : ℝ))) ↔ d ≤ 2 := by
  sorry

/-- The factor `d / (s + d - 1)` is the greatest uniformly valid adjunction constant. -/
theorem best_constant (design : Tile.CompleteDesignExistence) (s d : ℕ) (hd : 1 ≤ d) (hds : d ≤ s)
    (lower : BoundAt s d ((d : ℝ) / (s + d - 1 : ℕ))) :
    IsGreatest {b : ℝ | BoundAt s d b} ((d : ℝ) / (s + d - 1 : ℕ)) := by
  sorry

end Sharp
