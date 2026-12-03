module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Projective-Line Circle Design `S(3, q + 1, q^m + 1)`

Constructs the classical circle design `S(3, q + 1, q^m + 1)` on `P¹(GF(q^m))` (modeled
via `OnePoint (GaloisField q m)`) as the `GL₂(GF(q^m))`-orbit of `P¹(GF(q))`, proving
sharp `3`-transitivity of `PGL₂` on `(∞, 0, 1)` and unique circle determination for every
triple (cf. Michael Huber 2005, *The Classification of Flag-Transitive Steiner 3-Designs*,
Main Theorem (2), and classical projective geometry).
-/

@[expose] public section

namespace InfiniteGeometricExtremizers.CircleDesign
open Finset OnePoint Projectivization Matrix
open scoped LinearAlgebra.Projectivization

section ProjectiveLine3Transitive

variable {F : Type*} [Field F] [DecidableEq F]

private lemma prod_ne_zero_of_mk {a b : F} (h : (a, b) ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra h0
  push_neg at h0
  exact h (Prod.ext h0.1 h0.2)

private lemma mk_eq_of_det_zero {v₀ v₁ : F × F} (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0)
    (hdet : v₀.1 * v₁.2 - v₁.1 * v₀.2 = 0) :
    mk F v₀ hv₀ = mk F v₁ hv₁ := by
  rw [mk_eq_mk_iff']
  rcases eq_or_ne v₀.1 0 with ha0 | ha0
  · have hb0 : v₀.2 ≠ 0 := (prod_ne_zero_of_mk hv₀).resolve_left (not_not.mpr ha0)
    have ha1 : v₁.1 = 0 := by
      have : v₁.1 * v₀.2 = 0 := by linear_combination -hdet + v₁.2 * ha0
      exact (mul_eq_zero.mp this).resolve_right hb0
    refine ⟨v₀.2 / v₁.2, ?_⟩
    have hb1 : v₁.2 ≠ 0 := fun h => hv₁ (Prod.ext ha1 h)
    ext <;> simp [ha0, ha1, div_mul_cancel₀ _ hb1]
  · refine ⟨v₀.1 / v₁.1, ?_⟩
    have ha1 : v₁.1 ≠ 0 := by
      intro ha1
      have : v₀.1 * v₁.2 = 0 := by linear_combination hdet + v₀.2 * ha1
      have hb1 := (mul_eq_zero.mp this).resolve_left ha0
      exact hv₁ (Prod.ext ha1 hb1)
    ext
    · simp [div_mul_cancel₀ _ ha1]
    · dsimp
      have hmul : v₀.1 * v₁.2 = v₁.1 * v₀.2 := sub_eq_zero.mp hdet
      field_simp [ha1]
      linear_combination hmul

private lemma three_transitive_aux (x₀ x₁ x₂ : OnePoint F)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    ∃ g : GL (Fin 2) F, g • (∞ : OnePoint F) = x₀ ∧
      g • ((0 : F) : OnePoint F) = x₁ ∧ g • ((1 : F) : OnePoint F) = x₂ := by
  let P₀ := equivProjectivization F x₀
  let P₁ := equivProjectivization F x₁
  let P₂ := equivProjectivization F x₂
  have hP01 : P₀ ≠ P₁ := fun h => h01 ((equivProjectivization F).injective h)
  have hP02 : P₀ ≠ P₂ := fun h => h02 ((equivProjectivization F).injective h)
  have hP12 : P₁ ≠ P₂ := fun h => h12 ((equivProjectivization F).injective h)
  let v₀ := P₀.rep
  let v₁ := P₁.rep
  let v₂ := P₂.rep
  have hv₀ : v₀ ≠ 0 := P₀.rep_nonzero
  have hv₁ : v₁ ≠ 0 := P₁.rep_nonzero
  have hv₂ : v₂ ≠ 0 := P₂.rep_nonzero
  have hmk₀ : mk F v₀ hv₀ = P₀ := P₀.mk_rep
  have hmk₁ : mk F v₁ hv₁ = P₁ := P₁.mk_rep
  have hmk₂ : mk F v₂ hv₂ = P₂ := P₂.mk_rep
  let a₀ := v₀.1; let b₀ := v₀.2
  let a₁ := v₁.1; let b₁ := v₁.2
  let a₂ := v₂.1; let b₂ := v₂.2
  let Δ := a₀ * b₁ - a₁ * b₀
  have hΔ : Δ ≠ 0 := fun h => hP01 (hmk₀ ▸ hmk₁ ▸ mk_eq_of_det_zero hv₀ hv₁ h)
  let c₀ := (a₂ * b₁ - a₁ * b₂) / Δ
  let c₁ := (a₀ * b₂ - a₂ * b₀) / Δ
  have ha2 : c₀ * a₀ + c₁ * a₁ = a₂ := by
    dsimp [c₀, c₁]
    field_simp [hΔ]
    dsimp [Δ]
    ring
  have hb2 : c₀ * b₀ + c₁ * b₁ = b₂ := by
    dsimp [c₀, c₁]
    field_simp [hΔ]
    dsimp [Δ]
    ring
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    apply hP12
    rw [← hmk₁, ← hmk₂, mk_eq_mk_iff']
    have hc₁0 : c₁ ≠ 0 := by
      intro h1
      apply hv₂
      have hv1 : v₂.1 = 0 := by simpa [h0, h1] using ha2.symm
      have hv2 : v₂.2 = 0 := by simpa [h0, h1] using hb2.symm
      exact Prod.ext hv1 hv2
    have h1a : v₂.1 = c₁ * v₁.1 := by simpa [h0] using ha2.symm
    have h1b : v₂.2 = c₁ * v₁.2 := by simpa [h0] using hb2.symm
    refine ⟨c₁⁻¹, ?_⟩
    ext <;> simp [h1a, h1b, inv_mul_cancel_left₀ hc₁0]
  have hc₁ : c₁ ≠ 0 := by
    intro h1
    apply hP02
    rw [← hmk₀, ← hmk₂, mk_eq_mk_iff']
    have h0a : v₂.1 = c₀ * v₀.1 := by simpa [h1] using ha2.symm
    have h0b : v₂.2 = c₀ * v₀.2 := by simpa [h1] using hb2.symm
    refine ⟨c₀⁻¹, ?_⟩
    ext <;> simp [h0a, h0b, inv_mul_cancel_left₀ hc₀]
  let M : Matrix (Fin 2) (Fin 2) F := !![c₀ * a₀, c₁ * a₁; c₀ * b₀, c₁ * b₁]
  have hdet : M.det ≠ 0 := by
    have hval : M.det = c₀ * c₁ * Δ := by
      simp [M, det_fin_two, Δ]
      ring
    rw [hval]
    exact mul_ne_zero (mul_ne_zero hc₀ hc₁) hΔ
  let g : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero M hdet
  have hact : ∀ p : OnePoint F, equivProjectivization F (g • p) = g • equivProjectivization F p :=
    fun p => Equiv.apply_symm_apply (equivProjectivization F) (g • equivProjectivization F p)
  refine ⟨g, ?_, ?_, ?_⟩
  · apply (equivProjectivization F).injective
    rw [hact, equivProjectivization_apply_infinity, Projectivization.smul_mk]
    rw [show equivProjectivization F x₀ = P₀ from rfl, ← hmk₀, mk_eq_mk_iff']
    refine ⟨c₀, ?_⟩
    ext <;> simp [g, M, Matrix.GeneralLinearGroup.fin_two_smul_prod, a₀, b₀]
  · apply (equivProjectivization F).injective
    rw [hact, equivProjectivization_apply_coe, Projectivization.smul_mk]
    rw [show equivProjectivization F x₁ = P₁ from rfl, ← hmk₁, mk_eq_mk_iff']
    refine ⟨c₁, ?_⟩
    ext <;> simp [g, M, Matrix.GeneralLinearGroup.fin_two_smul_prod, a₁, b₁]
  · apply (equivProjectivization F).injective
    rw [hact, equivProjectivization_apply_coe, Projectivization.smul_mk]
    rw [show equivProjectivization F x₂ = P₂ from rfl, ← hmk₂, mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    ext <;> simp [g, M, Matrix.GeneralLinearGroup.fin_two_smul_prod, ha2, hb2, a₂, b₂]

private lemma stabilizer_three (w : GL (Fin 2) F)
    (hinf : w • (∞ : OnePoint F) = ∞)
    (h0 : w • ((0 : F) : OnePoint F) = ((0 : F) : OnePoint F))
    (h1 : w • ((1 : F) : OnePoint F) = ((1 : F) : OnePoint F)) :
    ∀ p : OnePoint F, w • p = p := by
  have hw10 : w 1 0 = 0 := smul_infty_eq_self_iff.mp hinf
  have hdet : w 0 0 * w 1 1 ≠ 0 := by
    have h := w.det_ne_zero
    rw [det_fin_two, hw10] at h
    simpa using h
  have hw00 : w 0 0 ≠ 0 := (mul_ne_zero_iff.mp hdet).1
  have hw11 : w 1 1 ≠ 0 := (mul_ne_zero_iff.mp hdet).2
  have hw01 : w 0 1 = 0 := by
    have hs := h0
    rw [smul_some_eq_ite] at hs
    simp only [mul_zero, zero_add, hw11, ↓reduceIte, coe_eq_coe, div_eq_zero_iff,
      or_false] at hs
    exact hs
  have hwdiag : w 0 0 = w 1 1 := by
    have hs := h1
    rw [smul_some_eq_ite] at hs
    simp only [mul_one, hw10, zero_add, hw01, add_zero, hw11, ↓reduceIte, coe_eq_coe,
      div_eq_one_iff_eq hw11] at hs
    exact hs
  intro p
  cases p with
  | infty => exact hinf
  | coe t =>
    rw [smul_some_eq_ite]
    simp only [hw10, zero_mul, zero_add, hw01, add_zero, hw11, ↓reduceIte, hwdiag,
      mul_div_cancel_left₀ _ hw11]

end ProjectiveLine3Transitive

section CircleDesign17

instance factPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Points of `P¹(GF(17^m))` modeled as `OnePoint (GaloisField 17 m)`. -/
abbrev Pt (m : ℕ) : Type := OnePoint (GaloisField 17 m)

noncomputable def ptFintype (m : ℕ) : Fintype (Pt m) :=
  letI : Fintype (GaloisField 17 m) := Fintype.ofFinite _
  inferInstance

theorem pt_card (m : ℕ) (hm : 1 ≤ m) :
    @Fintype.card (Pt m) (ptFintype m) = 17 ^ m + 1 := by
  letI : Fintype (GaloisField 17 m) := Fintype.ofFinite _
  letI : Fintype (Pt m) := ptFintype m
  let e : Pt m ≃ Option (GaloisField 17 m) := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_option, ← Nat.card_eq_fintype_card,
    GaloisField.card 17 m (by omega)]

/-- The base subfield circle `P¹(ZMod 17)` inside `P¹(GF(17^m))`. -/
noncomputable def baseCircle (m : ℕ) [DecidableEq (Pt m)] : Finset (Pt m) :=
  let f : ZMod 17 →+* GaloisField 17 m := algebraMap (ZMod 17) (GaloisField 17 m)
  (Finset.univ : Finset (OnePoint (ZMod 17))).image (fun x => (OnePoint.map f x : Pt m))

theorem baseCircle_card (m : ℕ) [DecidableEq (Pt m)] : (baseCircle m).card = 18 := by
  let f : ZMod 17 →+* GaloisField 17 m := algebraMap (ZMod 17) (GaloisField 17 m)
  have hinj : Function.Injective (OnePoint.map f) := Option.map_injective f.injective
  let e : OnePoint (ZMod 17) ≃ Option (ZMod 17) := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  rw [baseCircle, card_image_of_injective _ hinj, card_univ,
    Fintype.card_congr e, Fintype.card_option, ZMod.card]

/-- Image of `baseCircle m` under `g : GL₂(GF(17^m))`. -/
noncomputable def circleOf (m : ℕ) [DecidableEq (Pt m)]
    (g : GL (Fin 2) (GaloisField 17 m)) :
    Finset (Pt m) :=
  letI : DecidableEq (GaloisField 17 m) := Classical.decEq _
  (baseCircle m).image (fun p => g • p)

/-- The finite collection of all `PGL₂(GF(17^m))`-images of `P¹(ZMod 17)`. -/
noncomputable def circles (m : ℕ) [DecidableEq (Pt m)] : Finset (Finset (Pt m)) :=
  letI : Fintype (GaloisField 17 m) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 17 m) := Classical.decEq _
  letI : Finite (GL (Fin 2) (GaloisField 17 m)) :=
    Finite.of_injective Units.val Units.val_injective
  letI : Fintype (GL (Fin 2) (GaloisField 17 m)) := Fintype.ofFinite _
  (Finset.univ : Finset (GL (Fin 2) (GaloisField 17 m))).image (circleOf m)

theorem circle_card (m : ℕ) [DecidableEq (Pt m)] {C : Finset (Pt m)} (hC : C ∈ circles m) :
    C.card = 18 := by
  letI : Fintype (GaloisField 17 m) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 17 m) := Classical.decEq _
  letI : Finite (GL (Fin 2) (GaloisField 17 m)) :=
    Finite.of_injective Units.val Units.val_injective
  letI : Fintype (GL (Fin 2) (GaloisField 17 m)) := Fintype.ofFinite _
  rw [circles, mem_image] at hC
  obtain ⟨g, _, rfl⟩ := hC
  rw [circleOf, card_image_of_injective _ (MulAction.injective g), baseCircle_card]

theorem circles_nonempty (m : ℕ) [DecidableEq (Pt m)] : (circles m).Nonempty := by
  letI : Fintype (GaloisField 17 m) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 17 m) := Classical.decEq _
  letI : Finite (GL (Fin 2) (GaloisField 17 m)) :=
    Finite.of_injective Units.val Units.val_injective
  letI : Fintype (GL (Fin 2) (GaloisField 17 m)) := Fintype.ofFinite _
  exact ⟨circleOf m 1, mem_image_of_mem _ (mem_univ _)⟩

theorem exists_unique_circle (m : ℕ) [DecidableEq (Pt m)] {T : Finset (Pt m)} (hT : T.card = 3) :
    ∃! C ∈ circles m, T ⊆ C := by
  letI : Fintype (GaloisField 17 m) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 17 m) := Classical.decEq _
  letI : Finite (GL (Fin 2) (GaloisField 17 m)) :=
    Finite.of_injective Units.val Units.val_injective
  letI : Fintype (GL (Fin 2) (GaloisField 17 m)) := Fintype.ofFinite _
  let f : ZMod 17 →+* GaloisField 17 m := algebraMap (ZMod 17) (GaloisField 17 m)
  obtain ⟨x₀, x₁, x₂, h01, h02, h12, rfl⟩ := card_eq_three.mp hT
  obtain ⟨g, hg0, hg1, hg2⟩ := three_transitive_aux x₀ x₁ x₂ h01 h02 h12
  refine ⟨circleOf m g, ⟨mem_image_of_mem _ (mem_univ _), ?_⟩, ?_⟩
  · have hbase0 : (∞ : Pt m) ∈ baseCircle m := by
      rw [baseCircle, mem_image]
      exact ⟨∞, mem_univ _, OnePoint.map_infty f⟩
    have hbase1 : ((0 : GaloisField 17 m) : Pt m) ∈ baseCircle m := by
      rw [baseCircle, mem_image]
      refine ⟨((0 : ZMod 17) : OnePoint (ZMod 17)), mem_univ _, ?_⟩
      rw [OnePoint.map_some, map_zero]
    have hbase2 : ((1 : GaloisField 17 m) : Pt m) ∈ baseCircle m := by
      rw [baseCircle, mem_image]
      refine ⟨((1 : ZMod 17) : OnePoint (ZMod 17)), mem_univ _, ?_⟩
      rw [OnePoint.map_some, map_one]
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rw [circleOf, mem_image]
    rcases hp with h | h | h
    · rw [h]; exact ⟨∞, hbase0, hg0⟩
    · rw [h]; exact ⟨_, hbase1, hg1⟩
    · rw [h]; exact ⟨_, hbase2, hg2⟩
  · rintro C ⟨hC, hsub⟩
    rw [circles, mem_image] at hC
    obtain ⟨u, _, rfl⟩ := hC
    have hx0 : x₀ ∈ circleOf m u := hsub (mem_insert_self _ _)
    have hx1 : x₁ ∈ circleOf m u := hsub (mem_insert_of_mem (mem_insert_self _ _))
    have hx2 : x₂ ∈ circleOf m u := hsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    rw [circleOf, mem_image] at hx0 hx1 hx2
    obtain ⟨p₀, hp₀, hu₀⟩ := hx0
    obtain ⟨p₁, hp₁, hu₁⟩ := hx1
    obtain ⟨p₂, hp₂, hu₂⟩ := hx2
    rw [baseCircle, mem_image] at hp₀ hp₁ hp₂
    obtain ⟨y₀, _, rfl⟩ := hp₀
    obtain ⟨y₁, _, rfl⟩ := hp₁
    obtain ⟨y₂, _, rfl⟩ := hp₂
    have hy01 : y₀ ≠ y₁ := fun h => h01 (by rw [← hu₀, ← hu₁, h])
    have hy02 : y₀ ≠ y₂ := fun h => h02 (by rw [← hu₀, ← hu₂, h])
    have hy12 : y₁ ≠ y₂ := fun h => h12 (by rw [← hu₁, ← hu₂, h])
    obtain ⟨h, hh0, hh1, hh2⟩ := three_transitive_aux y₀ y₁ y₂ hy01 hy02 hy12
    let hL : GL (Fin 2) (GaloisField 17 m) := GeneralLinearGroup.map f h
    have hcirc : circleOf m hL = baseCircle m := by
      have hsubL : circleOf m hL ⊆ baseCircle m := by
        intro q hq
        rw [circleOf, mem_image] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        rw [baseCircle, mem_image] at hp ⊢
        obtain ⟨y, _, rfl⟩ := hp
        exact ⟨h • y, mem_univ _, OnePoint.map_smul f h y⟩
      exact eq_of_subset_of_card_le hsubL (by
        rw [circleOf, card_image_of_injective _ (MulAction.injective hL), baseCircle_card])
    let w : GL (Fin 2) (GaloisField 17 m) := g⁻¹ * u * hL
    have hw_inf : w • (∞ : Pt m) = ∞ := by
      dsimp only [w]
      rw [SemigroupAction.mul_smul, SemigroupAction.mul_smul]
      have hs : hL • (∞ : Pt m) = OnePoint.map f y₀ := by
        calc hL • (∞ : Pt m)
            = hL • OnePoint.map f ∞ := by rw [OnePoint.map_infty]
          _ = OnePoint.map f (h • ∞) := (OnePoint.map_smul f h ∞).symm
          _ = OnePoint.map f y₀ := by rw [hh0]
      rw [hs, hu₀, ← hg0, inv_smul_smul]
    have hw_0 : w • ((0 : GaloisField 17 m) : Pt m) = ((0 : GaloisField 17 m) : Pt m) := by
      dsimp only [w]
      rw [SemigroupAction.mul_smul, SemigroupAction.mul_smul]
      have hs : hL • ((0 : GaloisField 17 m) : Pt m) = OnePoint.map f y₁ := by
        have h0eq : ((0 : GaloisField 17 m) : Pt m) = OnePoint.map f ((0 : ZMod 17) : OnePoint (ZMod 17)) := by
          rw [OnePoint.map_some, map_zero]
        calc hL • ((0 : GaloisField 17 m) : Pt m)
            = hL • OnePoint.map f ((0 : ZMod 17) : OnePoint (ZMod 17)) := by rw [h0eq]
          _ = OnePoint.map f (h • ((0 : ZMod 17) : OnePoint (ZMod 17))) := (OnePoint.map_smul f h _).symm
          _ = OnePoint.map f y₁ := by rw [hh1]
      rw [hs, hu₁, ← hg1, inv_smul_smul]
    have hw_1 : w • ((1 : GaloisField 17 m) : Pt m) = ((1 : GaloisField 17 m) : Pt m) := by
      dsimp only [w]
      rw [SemigroupAction.mul_smul, SemigroupAction.mul_smul]
      have hs : hL • ((1 : GaloisField 17 m) : Pt m) = OnePoint.map f y₂ := by
        have h1eq : ((1 : GaloisField 17 m) : Pt m) = OnePoint.map f ((1 : ZMod 17) : OnePoint (ZMod 17)) := by
          rw [OnePoint.map_some, map_one]
        calc hL • ((1 : GaloisField 17 m) : Pt m)
            = hL • OnePoint.map f ((1 : ZMod 17) : OnePoint (ZMod 17)) := by rw [h1eq]
          _ = OnePoint.map f (h • ((1 : ZMod 17) : OnePoint (ZMod 17))) := (OnePoint.map_smul f h _).symm
          _ = OnePoint.map f y₂ := by rw [hh2]
      rw [hs, hu₂, ← hg2, inv_smul_smul]
    have hw_id := stabilizer_three w hw_inf hw_0 hw_1
    have hu_eq : ∀ p : Pt m, u • (hL • p) = g • p := by
      intro p
      have := congrArg (g • ·) (hw_id p)
      dsimp only [w] at this
      rwa [SemigroupAction.mul_smul, SemigroupAction.mul_smul, smul_inv_smul] at this
    ext q
    rw [circleOf, ← hcirc, circleOf, circleOf]
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, (hu_eq p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hL • p, ⟨p, hp, rfl⟩, hu_eq p⟩

end CircleDesign17

end InfiniteGeometricExtremizers.CircleDesign
