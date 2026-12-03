module

public import SharpAdj.Blocker
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/- Exact weights of the minimal transversals in the adjunction construction. -/

noncomputable section
namespace Sharp
open Finset
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] {r : ℕ}

/-- Rational form of the weighted sum over all inclusion-minimal hitting sets. -/
def weight (s : ℕ) (A : Finset (Finset γ)) : ℚ := by
  classical
  exact ∑ T ∈ (univ.filter fun T => MinHit A T), ((s : ℚ) ^ T.card)⁻¹

omit [Fintype β] in
theorem uniform_base (K : Data α β r) : ∀ L ∈ base K, L.card = r+1 := by
  intro L h
  rcases mem_union.mp h with h | h
  · obtain ⟨U, hU, rfl⟩ := mem_image.mp h
    simpa using (mem_filter.mp hU).2.1
  · obtain ⟨F, hF, rfl⟩ := mem_image.mp h
    simp [K.mark_card F hF]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem card_markers : (markers α β).card = Fintype.card β := by simp [markers]

theorem weighted_counts (K : Data α β r)
    (hbase : ∀ T, MinHit (base K) T ↔ (∃ B ∈ K.bare, T = bareT B) ∨ ∃ F ∈ K.facet, T = hitT K F)
    (hplus : ∀ T, MinHit (insert (markers α β) (base K)) T ↔ ∃ F ∈ K.facet, T = hitT K F) :
    let w := (((r+1 : ℕ) : ℚ) ^ (Fintype.card α-r))⁻¹
    weight (r+1) (base K) = (K.bare.card + K.facet.card : ℕ) * w ∧
    weight (r+1) (insert (markers α β) (base K)) = (K.facet.card : ℚ) * w := by
  classical
  dsimp only
  let b := K.bare.image (bareT (β := β))
  let f := K.facet.image (hitT K)
  have binj : Function.Injective (bareT (α := α) (β := β)) := by
    intro X Y h
    exact compl_injective (by simpa only [bareT,toLeft_disjSum] using congrArg Finset.toLeft h)
  have finj : Function.Injective (hitT K) := by
    intro X Y h
    exact compl_injective (by simpa [hitT] using congrArg Finset.toLeft h)
  have dis : Disjoint b f := by
    apply Finset.disjoint_left.mpr
    intro T h1 h2
    obtain ⟨B, _, rfl⟩ := mem_image.mp h1
    obtain ⟨F, _, he⟩ := mem_image.mp h2
    have := congrArg Finset.toRight he
    simp only [bareT,hitT,toRight_disjSum,Finset.singleton_ne_empty] at this
  have bf : (univ.filter fun T => MinHit (base K) T) = b ∪ f := by
    ext T
    simp [b,f,hbase,eq_comm]
  have ff : (univ.filter fun T => MinHit (insert (markers α β) (base K)) T) = f := by
    ext T
    simp [f,hplus,eq_comm]
  have cb : ∀ T ∈ b, T.card = Fintype.card α-r := by
    intro T ht
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ht
    simp [bareT,Finset.card_compl,K.bare_card B hB]
  have cf : ∀ T ∈ f, T.card = Fintype.card α-r := by
    intro T ht
    obtain ⟨F,hF,rfl⟩ := mem_image.mp ht
    have hh := Finset.card_le_univ F
    simp only [hitT,card_disjSum,card_compl,card_singleton,K.facet_card F hF]
    rw [K.facet_card F hF] at hh
    omega
  have constSum (a : Finset (Finset (α ⊕ β)))
      (h : ∀ T ∈ a, T.card = Fintype.card α-r) :
      ∑ T ∈ a, (((r+1 : ℕ) : ℚ) ^ T.card)⁻¹ =
        (a.card : ℚ) * (((r+1 : ℕ) : ℚ) ^ (Fintype.card α-r))⁻¹ := by
    calc
      _ = ∑ _T ∈ a, (((r+1 : ℕ) : ℚ) ^ (Fintype.card α-r))⁻¹ :=
        sum_congr rfl fun T hT => by rw [h T hT]
      _ = _ := by simp
  constructor
  · rw [weight,bf,sum_union dis,constSum b cb,constSum f cf, ← add_mul]
    simp [b,f,card_image_of_injective,binj,finj]
  · rw [weight,ff,constSum f cf]
    simp [f,card_image_of_injective,finj]

theorem ratio_from_counts (K : Data α β r)
    (hbase : ∀ T, MinHit (base K) T ↔ (∃ B ∈ K.bare, T = bareT B) ∨ ∃ F ∈ K.facet, T = hitT K F)
    (hplus : ∀ T, MinHit (insert (markers α β) (base K)) T ↔ ∃ F ∈ K.facet, T = hitT K F)
    (hcnt : Fintype.card β * K.bare.card = r * K.facet.card)
    (hpos : 0 < K.facet.card) (hd : 0 < Fintype.card β) :
    0 < weight (r+1) (base K) ∧
    weight (r+1) (insert (markers α β) (base K)) / weight (r+1) (base K) =
      (Fintype.card β : ℚ) / (r + Fintype.card β : ℕ) := by
  obtain ⟨ho,hn⟩ := weighted_counts K hbase hplus
  rw [ho,hn]
  push_cast
  have h : (Fintype.card β : ℚ) * K.bare.card = (r : ℚ) * K.facet.card := by exact_mod_cast hcnt
  have h₁ : (0 : ℚ) < K.facet.card := by exact_mod_cast hpos
  have h₂ : (0 : ℚ) < Fintype.card β := by exact_mod_cast hd
  constructor
  · apply mul_pos
    · exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) h₁
    · apply inv_pos.mpr
      exact pow_pos (by positivity) _
  · field_simp
    nlinarith
end Sharp

end
