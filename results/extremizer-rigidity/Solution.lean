module

public import Defs
public import BranchingBound
public import Lemma79
public import MinimumPalette
public import SteinerConverse
public import PrimeObstruction
public import Mathlib.Tactic.NormNum

/-!
# Solution: Complete Unconditional Formalization of Extremizer Rigidity

Exports all verified theorems matching `Challenge.lean` (`0 sorry`, standard axioms only):
1. `branching_tree_extension_bound` (Allagan et al., Theorem 2.2 eq. (4))
2. `lemma79_lower_bound` (Allagan et al., Lemma 7.9)
3. `equality_iff_local_exchange` & `equality_implies_card_balance` (Theorem 1)
4. `minimum_palette_lower_bound` (Theorem 2)
5. `minimum_palette_iff_steiner_partition` (Theorem 3)
6. `steiner_minimum_palette_forces_prime`, `composite_palette_strict_lower_bound`, and
   `equality_palette_ge_7_at_4_4` (Theorem 4 and corollaries)
-/

@[expose] public section

namespace ExtremizerRigidity

theorem composite_palette_strict_lower_bound {α : Type} [DecidableEq α]
    (s : ℕ) (hs : 2 ≤ s) (hcomp : ¬ Nat.Prime s)
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s)
    (D : Finset α) (hD : D.card = s) (hpos : 0 < weight s A)
    (heq : weight s (insert D A) = ((s : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) * weight s A) :
    2 * s - 1 ≤ (colorSet A \ D).card := by
  have hsd_eq : s + s - 1 = 2 * s - 1 := by omega
  have heq' : weight s (insert D A) = ((s : ℝ) / ((s + s - 1 : ℕ) : ℝ)) * weight s A := by
    rwa [hsd_eq]
  have hlb := minimum_palette_lower_bound s s hs le_rfl A hA D hD hpos heq'
  by_contra hlt
  have hEcard : (colorSet A \ D).card = s + s - 2 := by omega
  have hE2 : (colorSet A \ D).card = 2 * s - 2 := by omega
  obtain ⟨_, ⟨ℬ, hS, _, _⟩⟩ :=
    minimum_palette_equality_forces_steiner_partition hs le_rfl hA hD hpos hEcard heq'
  have hprime := steiner_minimum_palette_forces_prime s hs (colorSet A \ D) hE2
    (ℬ ⟨0, by omega⟩) (hS ⟨0, by omega⟩)
  exact hcomp hprime

theorem equality_palette_ge_7_at_4_4 {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = 4)
    (D : Finset α) (hD : D.card = 4) (hpos : 0 < weight 4 A)
    (heq : weight 4 (insert D A) = ((4 : ℝ) / (7 : ℝ)) * weight 4 A) :
    7 ≤ (colorSet A \ D).card := by
  have heq' : weight 4 (insert D A) = ((4 : ℝ) / ((2 * 4 - 1 : ℕ) : ℝ)) * weight 4 A := by
    norm_num at heq ⊢
    exact heq
  have h := composite_palette_strict_lower_bound 4 (by omega) (by decide) A hA D hD hpos heq'
  omega

end ExtremizerRigidity
