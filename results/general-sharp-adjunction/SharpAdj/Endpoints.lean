module

public import SharpAdj.Weight
public import SharpAdj.EndpointData
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

noncomputable section
namespace Sharp
open Finset
variable {γ : Type} [DecidableEq γ] [Fintype γ]

/-- The real weight with indexed lists and the explicit union-of-colors convention. -/
def indexedWeight (s : ℕ) (A : List (Finset γ)) : ℝ := by
  classical
  exact ∑ T ∈ ((indexedColors A).powerset.filter fun T => indexedMinHit A T), ((s : ℝ)^T.card)⁻¹

theorem indexed_weight_eq (s : ℕ) (A : List (Finset γ)) : indexedWeight s A = (weight s A.toFinset : ℝ) := by
  classical
  have sets : ((indexedColors A).powerset.filter fun T => indexedMinHit A T) =
      (univ.filter fun T => MinHit A.toFinset T) := by
    ext T
    simp only [mem_filter,mem_powerset,mem_univ,true_and]
    exact ⟨fun h => (indexed_iff A T).mp h.2, fun h =>
      ⟨((indexed_iff A T).mpr h).1.1,(indexed_iff A T).mpr h⟩⟩
  simp [indexedWeight,weight,sets]

/-- One nonempty list already gives the exact endpoint for a one-color adjunction. -/
theorem singleton_endpoint (s : ℕ) (hs : 0 < s) :
    ∃ (A : Finset (Finset (Fin s))) (D : Finset (Fin s)),
      (∀ U ∈ A, U.card = s) ∧ D.card = 1 ∧ weight s A = 1 ∧ weight s (insert D A) = (s : ℚ)⁻¹ := by
  classical
  let c : Fin s := ⟨0,hs⟩
  refine ⟨{univ},{c},by simp,by simp,?_,?_⟩
  · have hset : (univ.filter fun T : Finset (Fin s) => MinHit {univ} T) =
        univ.image (fun i : Fin s => ({i} : Finset (Fin s))) := by
      ext T; simp [one_list,eq_comm]
    rw [weight,hset,sum_image]
    · have hq : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
      simp [hq]
    · intro a _ b _ heq
      simpa using heq
  · have hset : (univ.filter fun T : Finset (Fin s) => MinHit (insert {c} {univ}) T) = {{c}} := by
      ext T; simp [one_marker]
    simp [weight,hset]

theorem binary_endpoint : ∃ (A : Finset (Finset (Fin 3 ⊕ Fin 2))) (D : Finset (Fin 3 ⊕ Fin 2)),
    (∀ U ∈ A, U.card=2) ∧ D.card=2 ∧ 0 < weight 2 A ∧ weight 2 (insert D A) / weight 2 A = 2/3 := by
  refine ⟨base binaryExample,markers _ _,uniform_base _,by simp [markers],?_⟩
  exact ratio_from_counts binaryExample (base_iff _) (adjoin_iff _) (by decide) (by decide) (by decide)

end Sharp

end
