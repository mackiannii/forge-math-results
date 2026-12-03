module

public import Blocker
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Exact Hitting-Set Weights and Indexed List Equivalence

Computes the exact rational weights of `base K` and `insert (markers α β) (base K)`,
deduces the exact ratio `|β| / (r + |β|)`, and relates list-based `indexedWeight` to
`Finset`-based `weight`.
-/

@[expose] public section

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
theorem uniform_base (K : Data α β r) : ∀ L ∈ base K, L.card = r + 1 := by
  intro L h
  rcases mem_union.mp h with h | h
  · obtain ⟨U, hU, rfl⟩ := mem_image.mp h
    simpa using (mem_filter.mp hU).2.1
  · obtain ⟨F, hF, rfl⟩ := mem_image.mp h
    simp [K.mark_card F hF]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem card_markers : (markers α β).card = Fintype.card β := by
  simp [markers]

theorem weighted_counts (K : Data α β r)
    (hbase : ∀ T, MinHit (base K) T ↔ (∃ B ∈ K.bare, T = bareT B) ∨ ∃ F ∈ K.facet, T = hitT K F)
    (hplus : ∀ T, MinHit (insert (markers α β) (base K)) T ↔ ∃ F ∈ K.facet, T = hitT K F) :
    let w := (((r + 1 : ℕ) : ℚ) ^ (Fintype.card α - r))⁻¹
    weight (r + 1) (base K) = (K.bare.card + K.facet.card : ℕ) * w ∧
    weight (r + 1) (insert (markers α β) (base K)) = (K.facet.card : ℚ) * w := by
  classical
  dsimp only
  let b := K.bare.image (bareT (β := β))
  let f := K.facet.image (hitT K)
  have binj : Function.Injective (bareT (α := α) (β := β)) := by
    intro X Y h
    exact compl_injective (by simpa only [bareT, toLeft_disjSum] using congrArg Finset.toLeft h)
  have finj : Function.Injective (hitT K) := by
    intro X Y h
    exact compl_injective (by simpa [hitT] using congrArg Finset.toLeft h)
  have dis : Disjoint b f := by
    apply Finset.disjoint_left.mpr
    intro T h1 h2
    obtain ⟨B, _, rfl⟩ := mem_image.mp h1
    obtain ⟨F, _, he⟩ := mem_image.mp h2
    have := congrArg Finset.toRight he
    simp only [bareT, hitT, toRight_disjSum, Finset.singleton_ne_empty] at this
  have bf : (univ.filter fun T => MinHit (base K) T) = b ∪ f := by
    ext T
    simp [b, f, hbase, eq_comm]
  have ff : (univ.filter fun T => MinHit (insert (markers α β) (base K)) T) = f := by
    ext T
    simp [f, hplus, eq_comm]
  have cb : ∀ T ∈ b, T.card = Fintype.card α - r := by
    intro T ht
    obtain ⟨B, hB, rfl⟩ := mem_image.mp ht
    simp [bareT, Finset.card_compl, K.bare_card B hB]
  have cf : ∀ T ∈ f, T.card = Fintype.card α - r := by
    intro T ht
    obtain ⟨F, hF, rfl⟩ := mem_image.mp ht
    have hh := Finset.card_le_univ F
    simp only [hitT, card_disjSum, card_compl, card_singleton, K.facet_card F hF]
    rw [K.facet_card F hF] at hh
    omega
  have constSum (a : Finset (Finset (α ⊕ β)))
      (h : ∀ T ∈ a, T.card = Fintype.card α - r) :
      ∑ T ∈ a, (((r + 1 : ℕ) : ℚ) ^ T.card)⁻¹ =
        (a.card : ℚ) * (((r + 1 : ℕ) : ℚ) ^ (Fintype.card α - r))⁻¹ := by
    calc
      _ = ∑ _T ∈ a, (((r + 1 : ℕ) : ℚ) ^ (Fintype.card α - r))⁻¹ :=
        sum_congr rfl fun T hT => by rw [h T hT]
      _ = _ := by simp
  constructor
  · rw [weight, bf, sum_union dis, constSum b cb, constSum f cf, ← add_mul]
    simp [b, f, card_image_of_injective, binj, finj]
  · rw [weight, ff, constSum f cf]
    simp [f, card_image_of_injective, finj]

theorem ratio_from_counts (K : Data α β r)
    (hbase : ∀ T, MinHit (base K) T ↔ (∃ B ∈ K.bare, T = bareT B) ∨ ∃ F ∈ K.facet, T = hitT K F)
    (hplus : ∀ T, MinHit (insert (markers α β) (base K)) T ↔ ∃ F ∈ K.facet, T = hitT K F)
    (hcnt : Fintype.card β * K.bare.card = r * K.facet.card)
    (hpos : 0 < K.facet.card) (hd : 0 < Fintype.card β) :
    0 < weight (r + 1) (base K) ∧
    weight (r + 1) (insert (markers α β) (base K)) / weight (r + 1) (base K) =
      (Fintype.card β : ℚ) / (r + Fintype.card β : ℕ) := by
  obtain ⟨ho, hn⟩ := weighted_counts K hbase hplus
  rw [ho, hn]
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

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Fintype γ] in
private theorem mem_foldr_union (A : List (Finset γ)) (x : γ) :
    x ∈ A.foldr (· ∪ ·) ∅ ↔ ∃ U ∈ A, x ∈ U := by
  induction A with
  | nil => simp
  | cons a t ih => simpa [List.foldr_cons] using (show x ∈ a ∪ t.foldr (· ∪ ·) ∅ ↔ _ by simp [ih])

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Fintype γ] in
private theorem restrict_foldr_union {A : List (Finset γ)} {T : Finset γ} (h : Hits A.toFinset T) :
    Hits A.toFinset (T ∩ A.foldr (· ∪ ·) ∅) := by
  intro U hU
  obtain ⟨x, hx⟩ := h U hU
  obtain ⟨ht, hu⟩ := mem_inter.mp hx
  exact ⟨x, mem_inter.mpr ⟨mem_inter.mpr
    ⟨ht, (mem_foldr_union A x).mpr ⟨U, List.mem_toFinset.mp hU, hu⟩⟩, hu⟩⟩

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem weight_eq_indexed (A : List (Finset γ)) {colors : Finset γ}
    (hcol : colors = A.foldr (· ∪ ·) ∅)
    (P : Finset γ → Prop)
    (hP : ∀ T, P T ↔ (T ⊆ colors ∧ ∀ L ∈ A, (T ∩ L).Nonempty) ∧
      ∀ S ⊆ T, (S ⊆ colors ∧ ∀ L ∈ A, (S ∩ L).Nonempty) → S = T)
    (s : ℕ) :
    (open Classical in ∑ T ∈ (colors.powerset.filter P), ((s : ℝ) ^ T.card)⁻¹) =
      (weight s A.toFinset : ℝ) := by
  classical
  have hiff : ∀ T, P T ↔ MinHit A.toFinset T := by
    intro T
    rw [hP T, hcol]
    constructor
    · rintro ⟨⟨hc, hh⟩, hm⟩
      exact ⟨fun U h => hh U (List.mem_toFinset.mp h), fun S hi hs =>
        hm S hi ⟨hi.trans hc, fun U h => hs U (List.mem_toFinset.mpr h)⟩⟩
    · rintro ⟨hh, hm⟩
      have he := hm _ inter_subset_left (restrict_foldr_union hh)
      have hc : T ⊆ A.foldr (· ∪ ·) ∅ := by
        intro x hx
        exact (mem_inter.mp (he.symm ▸ hx : x ∈ T ∩ A.foldr (· ∪ ·) ∅)).2
      exact ⟨⟨hc, fun U h => hh U (List.mem_toFinset.mpr h)⟩, fun S hi hs =>
        hm S hi (fun U h => hs.2 U (List.mem_toFinset.mp h))⟩
  have sets : (colors.powerset.filter P) = (univ.filter fun T => MinHit A.toFinset T) := by
    ext T
    simp only [mem_filter, mem_powerset, mem_univ, true_and]
    constructor
    · intro h
      exact (hiff T).mp h.2
    · intro h
      have hp := (hiff T).mpr h
      exact ⟨hcol ▸ ((hP T).mp hp).1.1, hp⟩
  have hcast :
      (∑ T ∈ (colors.powerset.filter P), ((s : ℝ) ^ T.card)⁻¹) =
        ((∑ T ∈ (univ.filter fun T => MinHit A.toFinset T), ((s : ℚ) ^ T.card)⁻¹ : ℚ) : ℝ) := by
    rw [sets]
    push_cast
    rfl
  rw [hcast]
  rfl

end Sharp
