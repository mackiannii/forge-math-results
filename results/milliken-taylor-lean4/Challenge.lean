module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset

/-!
# Challenge: Infinite Milliken–Taylor Theorem (Standalone Reusable Formalization)

Classical Ramsey-theoretic generalization of both Ramsey's theorem and Hindman's finite-unions
theorem (K. Milliken, *J. Combin. Theory Ser. A* 18, 1975, 276–290; A. D. Taylor, *J. Combin.
Theory Ser. A* 21, 1976, 137–146):

1. `MillikenTaylor.milliken_taylor_canonical`: For every `r : ℕ` and finite coloring `χ` of
   ordered `r`-tuples of nonempty finite subsets of `ℕ`, there exists an infinite strictly
   ordered sequence `B : ℕ → Finset ℕ` of nonempty finite sets such that all ordered `r`-tuples
   of nonempty finite unions from `B` receive the same color.
2. `MillikenTaylor.milliken_taylor`: Relative block-subsequence refinement form: given any
   strictly ordered infinite sequence `B : ℕ → Finset ℕ` of nonempty finite sets and a finite
   coloring `χ` of ordered `r`-tuples (`r ≥ 1`), there exists an infinite ordered block
   subsequence `B'` of finite unions from `B` on which all ordered `r`-tuples of finite unions
   are monochromatic.
-/

@[expose] public section

namespace MillikenTaylor

theorem milliken_taylor_canonical (r : ℕ) (C : Type) [Fintype C]
    (χ : (Fin r → Finset ℕ) → C) :
    ∃ (B : ℕ → Finset ℕ) (c : C),
      (∀ i, (B i).Nonempty) ∧
      (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y) ∧
      (∀ (A : Fin r → Finset ℕ),
        (∀ t, ∃ S : Finset ℕ, S.Nonempty ∧ A t = S.biUnion B) →
        (∀ t₁ t₂, t₁ < t₂ → ∀ x ∈ A t₁, ∀ y ∈ A t₂, x < y) →
        χ A = c) := by
  sorry

theorem milliken_taylor (r : ℕ) (hr : 1 ≤ r) (C : Type) [Fintype C]
    (B : ℕ → Finset ℕ)
    (hB_ne : ∀ i, (B i).Nonempty)
    (hB_ord : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y)
    (χ : (Fin r → Finset ℕ) → C) :
    ∃ (B' : ℕ → Finset ℕ) (c : C),
      (∀ i, (B' i).Nonempty) ∧
      (∀ i j, i < j → ∀ x ∈ B' i, ∀ y ∈ B' j, x < y) ∧
      (∀ i, ∃ S : Finset ℕ, S.Nonempty ∧ B' i = S.biUnion B) ∧
      (∀ (A : Fin r → Finset ℕ),
        (∀ t, ∃ S : Finset ℕ, S.Nonempty ∧ A t = S.biUnion B') →
        (∀ t₁ t₂, t₁ < t₂ → ∀ x ∈ A t₁, ∀ y ∈ A t₂, x < y) →
        χ A = c) := by
  sorry

end MillikenTaylor
