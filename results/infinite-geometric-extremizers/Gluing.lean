module

public import Interface
public import Blocker
public import Weight
public import Template18
public import CircleDesign
public import Mathlib.Tactic.NormNum

/-!
# Gluing the 18-Point Template onto `P¹(GF(17^m))`

Transports the `18`-point local template (`Template18`) onto every circle of
`S(3, 18, 17^m + 1)` (`CircleDesign`) via `Classical.choice` bijections, constructs the
global `Sharp.Data (Pt m) (Fin d) 3` incidence structure for `1 ≤ d ≤ 7`, and establishes
exact `d / (d + 3)` adjunction sharpness on `base K`.
-/

@[expose] public section

namespace InfiniteGeometricExtremizers.Gluing
open Finset InfiniteGeometricExtremizers.Local18 InfiniteGeometricExtremizers.CircleDesign

/-- Choice bijection between the `18`-point local template `V18` and any circle `C`. -/
noncomputable def circleEquiv (m : ℕ) [DecidableEq (Pt m)]
    (C : Finset (Pt m)) (hC : C ∈ circles m) : V18 ≃ ↥C :=
  letI : Fintype ↥C := inferInstance
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, circle_card m hC]
    decide)

/-- Embed a local subset of `V18` into a circle `C` of `P¹(GF(17^m))`. -/
noncomputable def ofLocal (m : ℕ) [DecidableEq (Pt m)]
    (C : Finset (Pt m)) (S : Finset V18) : Finset (Pt m) :=
  if hC : C ∈ circles m then
    S.image (fun v => (circleEquiv m C hC v).1)
  else ∅

private lemma ofLocal_sub {m : ℕ} [DecidableEq (Pt m)] {C : Finset (Pt m)}
    (hC : C ∈ circles m) (S : Finset V18) : ofLocal m C S ⊆ C := by
  rw [ofLocal, dif_pos hC]
  intro x hx
  obtain ⟨v, _, rfl⟩ := mem_image.mp hx
  exact (circleEquiv m C hC v).2

private lemma ofLocal_inj {m : ℕ} [DecidableEq (Pt m)] {C : Finset (Pt m)}
    (hC : C ∈ circles m) : Function.Injective (ofLocal m C) := by
  intro S₁ S₂ heq
  have hf : Function.Injective (fun v : V18 => (circleEquiv m C hC v).1) :=
    fun v₁ v₂ h => (circleEquiv m C hC).injective (Subtype.ext h)
  ext v
  have hv : (circleEquiv m C hC v).1 ∈ ofLocal m C S₁ ↔
      (circleEquiv m C hC v).1 ∈ ofLocal m C S₂ := by rw [heq]
  simpa only [ofLocal, dif_pos hC, mem_image, hf.eq_iff, exists_eq_right] using hv

private lemma ofLocal_card {m : ℕ} [DecidableEq (Pt m)] {C : Finset (Pt m)}
    (hC : C ∈ circles m) (S : Finset V18) : (ofLocal m C S).card = S.card := by
  rw [ofLocal, dif_pos hC, card_image_of_injective]
  intro v₁ v₂ h
  exact (circleEquiv m C hC).injective (Subtype.ext h)

private lemma ofLocal_subset_iff {m : ℕ} [DecidableEq (Pt m)] {C : Finset (Pt m)}
    (hC : C ∈ circles m) {S₁ S₂ : Finset V18} :
    ofLocal m C S₁ ⊆ ofLocal m C S₂ ↔ S₁ ⊆ S₂ := by
  simp only [ofLocal, dif_pos hC]
  rw [image_subset_image_iff]
  intro v₁ v₂ h
  exact (circleEquiv m C hC).injective (Subtype.ext h)

private lemma exists_preimage_of_sub {m : ℕ} [DecidableEq (Pt m)] {C : Finset (Pt m)}
    (hC : C ∈ circles m) {X : Finset (Pt m)} (hXC : X ⊆ C) :
    ∃ S : Finset V18, ofLocal m C S = X := by
  let S : Finset V18 := (C.attach.filter (fun p => p.1 ∈ X)).image (circleEquiv m C hC).symm
  refine ⟨S, ?_⟩
  rw [ofLocal, dif_pos hC]
  ext x
  simp only [S, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨v, ⟨y, hyC, hyX, rfl⟩, rfl⟩
    simpa using hyX
  · intro hxX
    have hxC := hXC hxX
    exact ⟨(circleEquiv m C hC).symm ⟨x, hxC⟩, ⟨x, hxC, hxX, rfl⟩, by simp⟩

private lemma unique_circle_of_sub {m : ℕ} [DecidableEq (Pt m)] {C₁ C₂ : Finset (Pt m)}
    (h₁ : C₁ ∈ circles m) (h₂ : C₂ ∈ circles m) {X : Finset (Pt m)} (hX : 3 ≤ X.card)
    (hX₁ : X ⊆ C₁) (hX₂ : X ⊆ C₂) : C₁ = C₂ := by
  obtain ⟨T, hTX, hT3⟩ := exists_subset_card_eq hX
  exact (exists_unique_circle m hT3).unique ⟨h₁, hTX.trans hX₁⟩ ⟨h₂, hTX.trans hX₂⟩

private lemma ofLocal_eq_ofLocal {m : ℕ} [DecidableEq (Pt m)] {C₁ C₂ : Finset (Pt m)}
    (h₁ : C₁ ∈ circles m) (h₂ : C₂ ∈ circles m) {S₁ S₂ : Finset V18}
    (hcard : 3 ≤ S₁.card) (heq : ofLocal m C₁ S₁ = ofLocal m C₂ S₂) :
    C₁ = C₂ ∧ S₁ = S₂ := by
  have hC : C₁ = C₂ := unique_circle_of_sub h₁ h₂
    (by rw [ofLocal_card h₁]; exact hcard)
    (ofLocal_sub h₁ S₁) (heq ▸ ofLocal_sub h₂ S₂)
  subst hC
  exact ⟨rfl, ofLocal_inj h₁ heq⟩

/-- Global bare triples across all projective-line circles. -/
noncomputable def globalBare (m : ℕ) [DecidableEq (Pt m)] : Finset (Finset (Pt m)) :=
  (circles m).biUnion fun C => localBare.image (ofLocal m C)

/-- Global facets across all projective-line circles. -/
noncomputable def globalFacet (m d : ℕ) [DecidableEq (Pt m)] (hd7 : d ≤ 7) :
    Finset (Finset (Pt m)) :=
  (circles m).biUnion fun C => (localFacet d hd7).image (ofLocal m C)

/-- Global mark of a facet `F` (the local mark inside its unique defining circle). -/
noncomputable def globalMark (m d : ℕ) [DecidableEq (Pt m)] (hd7 : d ≤ 7)
    (F : Finset (Pt m)) : Finset (Pt m) :=
  open Classical in
  if h : ∃ p : {C : Finset (Pt m) // C ∈ circles m} × Finset V18,
      p.2 ∈ localFacet d hd7 ∧ ofLocal m p.1.1 p.2 = F then
    ofLocal m h.choose.1.1 (localMark h.choose.2)
  else ∅

/-- Global color of a facet `F`. -/
noncomputable def globalColor (m d : ℕ) [DecidableEq (Pt m)] (hd0 : 0 < d) (hd7 : d ≤ 7)
    (F : Finset (Pt m)) : Fin d :=
  open Classical in
  if h : ∃ p : {C : Finset (Pt m) // C ∈ circles m} × Finset V18,
      p.2 ∈ localFacet d hd7 ∧ ofLocal m p.1.1 p.2 = F then
    localColor d hd0 h.choose.2
  else ⟨0, hd0⟩

private lemma globalMark_ofLocal {m d : ℕ} [DecidableEq (Pt m)] (hd7 : d ≤ 7)
    {C : Finset (Pt m)} (hC : C ∈ circles m) {f : Finset V18} (hf : f ∈ localFacet d hd7) :
    globalMark m d hd7 (ofLocal m C f) = ofLocal m C (localMark f) := by
  classical
  rw [globalMark]
  have hex : ∃ p : {C : Finset (Pt m) // C ∈ circles m} × Finset V18,
      p.2 ∈ localFacet d hd7 ∧ ofLocal m p.1.1 p.2 = ofLocal m C f :=
    ⟨(⟨C, hC⟩, f), hf, rfl⟩
  rw [dif_pos hex]
  obtain ⟨hf', heq'⟩ := hex.choose_spec
  have h3 : 3 ≤ hex.choose.2.card := by rw [localFacet_mem_card hf']; omega
  obtain ⟨hCeq, hfeq⟩ := ofLocal_eq_ofLocal hex.choose.1.2 hC h3 heq'
  rw [hCeq, hfeq]

private lemma globalColor_ofLocal {m d : ℕ} [DecidableEq (Pt m)] (hd0 : 0 < d) (hd7 : d ≤ 7)
    {C : Finset (Pt m)} (hC : C ∈ circles m) {f : Finset V18} (hf : f ∈ localFacet d hd7) :
    globalColor m d hd0 hd7 (ofLocal m C f) = localColor d hd0 f := by
  classical
  rw [globalColor]
  have hex : ∃ p : {C : Finset (Pt m) // C ∈ circles m} × Finset V18,
      p.2 ∈ localFacet d hd7 ∧ ofLocal m p.1.1 p.2 = ofLocal m C f :=
    ⟨(⟨C, hC⟩, f), hf, rfl⟩
  rw [dif_pos hex]
  obtain ⟨hf', heq'⟩ := hex.choose_spec
  have h3 : 3 ≤ hex.choose.2.card := by rw [localFacet_mem_card hf']; omega
  obtain ⟨_, hfeq⟩ := ofLocal_eq_ofLocal hex.choose.1.2 hC h3 heq'
  rw [hfeq]

/-- Construct the `Sharp.Data` incidence structure on `P¹(GF(17^m))` for width `4` (`r = 3`). -/
noncomputable def globalData (m d : ℕ) [DecidableEq (Pt m)]
    (hm : 1 ≤ m) (hd0 : 0 < d) (hd7 : d ≤ 7) :
    Sharp.Data (Pt m) (Fin d) 3 :=
  letI : Fintype (Pt m) := ptFintype m
  { bare := globalBare m
    facet := globalFacet m d hd7
    mark := globalMark m d hd7
    color := globalColor m d hd0 hd7
    bare_card := by
      intro B hB
      rw [globalBare, mem_biUnion] at hB
      obtain ⟨C, hC, hBC⟩ := hB
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hBC
      rw [ofLocal_card hC, (mem_localBare_iff.mp hb).1]
    facet_card := by
      intro F hF
      rw [globalFacet, mem_biUnion] at hF
      obtain ⟨C, hC, hFC⟩ := hF
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hFC
      rw [ofLocal_card hC, localFacet_mem_card hf]
    mark_card := by
      intro F hF
      rw [globalFacet, mem_biUnion] at hF
      obtain ⟨C, hC, hFC⟩ := hF
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hFC
      rw [globalMark_ofLocal hd7 hC hf, ofLocal_card hC, localMark_card hf]
    mark_sub := by
      intro F hF
      rw [globalFacet, mem_biUnion] at hF
      obtain ⟨C, hC, hFC⟩ := hF
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hFC
      rw [globalMark_ofLocal hd7 hC hf, ofLocal_subset_iff hC]
      exact localMark_sub hf
    mark_color_agree := by
      intro F hF G hG hsub
      rw [globalFacet, mem_biUnion] at hF hG
      obtain ⟨CF, hCF, hFC⟩ := hF
      obtain ⟨fF, hfF, rfl⟩ := mem_image.mp hFC
      obtain ⟨CG, hCG, hGC⟩ := hG
      obtain ⟨fG, hfG, rfl⟩ := mem_image.mp hGC
      rw [globalMark_ofLocal hd7 hCG hfG] at hsub
      have hCeq : CG = CF := unique_circle_of_sub hCG hCF
        (by rw [ofLocal_card hCG, localMark_card hfG])
        (ofLocal_sub hCG _) (hsub.trans (ofLocal_sub hCF _))
      subst hCeq
      rw [ofLocal_subset_iff hCG] at hsub
      rw [globalColor_ofLocal hd0 hd7 hCG hfG, globalColor_ofLocal hd0 hd7 hCG hfF]
      exact local_mark_color_agree hd0 hd7 hfF hfG hsub
    bare_unmarked := by
      intro B hB F hF hsub
      rw [globalBare, mem_biUnion] at hB
      obtain ⟨CB, hCB, hBC⟩ := hB
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hBC
      rw [globalFacet, mem_biUnion] at hF
      obtain ⟨CF, hCF, hFC⟩ := hF
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hFC
      rw [globalMark_ofLocal hd7 hCF hf] at hsub
      have hCeq : CF = CB := unique_circle_of_sub hCF hCB
        (by rw [ofLocal_card hCF, localMark_card hf])
        (ofLocal_sub hCF _) (hsub.trans (ofLocal_sub hCB _))
      subst hCeq
      rw [ofLocal_subset_iff hCF] at hsub
      exact local_bare_unmarked hb hf hsub
    small := by
      intro X hX
      by_cases h3 : X.card = 3
      · obtain ⟨C, ⟨hC, hXC⟩, _⟩ := exists_unique_circle m h3
        obtain ⟨x, hx⟩ := exists_preimage_of_sub hC hXC
        have hx3 : x.card ≤ 3 := by rw [← ofLocal_card hC x, hx, h3]
        rcases local_small hd0 hd7 x hx3 with ⟨b, hb, hxb⟩ | ⟨f, hf, hxf⟩
        · left
          refine ⟨ofLocal m C b, mem_biUnion.mpr ⟨C, hC, mem_image_of_mem _ hb⟩, ?_⟩
          rw [← hx, ofLocal_subset_iff hC]
          exact hxb
        · right
          refine ⟨ofLocal m C f, mem_biUnion.mpr ⟨C, hC, mem_image_of_mem _ hf⟩, ?_⟩
          rw [globalMark_ofLocal hd7 hC hf, ← hx, hxf]
      · have h2 : X.card ≤ 2 := by omega
        have h3le : 3 ≤ Fintype.card (Pt m) := by
          rw [pt_card m hm]
          have h17 : 17 ≤ 17 ^ m := Nat.le_self_pow (by omega) 17
          omega
        obtain ⟨T, hXT, _, hT3⟩ := exists_subsuperset_card_eq (subset_univ X) (by omega : X.card ≤ 3)
          (by simpa using h3le)
        obtain ⟨C, ⟨hC, hTC⟩, _⟩ := exists_unique_circle m hT3
        obtain ⟨x, hx⟩ := exists_preimage_of_sub hC (hXT.trans hTC)
        have hx2 : x.card ≤ 2 := by rw [← ofLocal_card hC x, hx]; exact h2
        obtain ⟨b, hb, hxb⟩ := pair_extends_to_bare hx2
        left
        refine ⟨ofLocal m C b, mem_biUnion.mpr ⟨C, hC, mem_image_of_mem _ hb⟩, ?_⟩
        rw [← hx, ofLocal_subset_iff hC]
        exact hxb
    no_large := by
      intro X hX
      obtain ⟨Y, hYX, hY5⟩ := exists_subset_card_eq (by omega : 5 ≤ X.card)
      by_contra! hall
      have hY4 : ∀ U ⊆ Y, U.card = 4 → U ∈ globalFacet m d hd7 :=
        fun U hUY hU4 => hall U (hUY.trans hYX) hU4
      obtain ⟨a, haY⟩ := card_pos.mp (by omega : 0 < Y.card)
      let U₀ := Y.erase a
      have hU₀4 : U₀.card = 4 := by dsimp only [U₀]; rw [card_erase_of_mem haY, hY5]
      have hU₀ : U₀ ∈ globalFacet m d hd7 := hY4 U₀ (erase_subset _ _) hU₀4
      rw [globalFacet, mem_biUnion] at hU₀
      obtain ⟨C, hC, hU₀C⟩ := hU₀
      obtain ⟨f₀, hf₀, hf₀eq⟩ := mem_image.mp hU₀C
      have hU₀sub : U₀ ⊆ C := hf₀eq ▸ ofLocal_sub hC f₀
      have hYC : Y ⊆ C := by
        intro z hzY
        by_cases hza : z = a
        · subst hza
          obtain ⟨b, hbU₀⟩ := card_pos.mp (by omega : 0 < U₀.card)
          have hba : b ≠ z := (mem_erase.mp hbU₀).1
          have hbY : b ∈ Y := (mem_erase.mp hbU₀).2
          let Ub := Y.erase b
          have hUb4 : Ub.card = 4 := by dsimp only [Ub]; rw [card_erase_of_mem hbY, hY5]
          have hUb : Ub ∈ globalFacet m d hd7 := hY4 Ub (erase_subset _ _) hUb4
          rw [globalFacet, mem_biUnion] at hUb
          obtain ⟨Cb, hCb, hUbC⟩ := hUb
          obtain ⟨fb, _, hfbeq⟩ := mem_image.mp hUbC
          have hUbsub : Ub ⊆ Cb := hfbeq ▸ ofLocal_sub hCb fb
          let R := U₀.erase b
          have hR3 : R.card = 3 := by dsimp only [R]; rw [card_erase_of_mem hbU₀, hU₀4]
          have hRC : R ⊆ C := (erase_subset _ _).trans hU₀sub
          have hRCb : R ⊆ Cb := by
            intro w hw
            obtain ⟨hwb, hwU₀⟩ := mem_erase.mp hw
            exact hUbsub (mem_erase.mpr ⟨hwb, (mem_erase.mp hwU₀).2⟩)
          have hCeq : Cb = C := unique_circle_of_sub hCb hC hR3.ge hRCb hRC
          subst hCeq
          exact hUbsub (mem_erase.mpr ⟨hba.symm, hzY⟩)
        · exact hU₀sub (mem_erase.mpr ⟨hza, hzY⟩)
      obtain ⟨y, hy⟩ := exists_preimage_of_sub hC hYC
      have hy5 : y.card = 5 := by rw [← ofLocal_card hC y, hy, hY5]
      obtain ⟨u, huy, hu4, hunot⟩ := local_no_five hd7 hy5
      have hu4' : (ofLocal m C u).card = 4 := by rw [ofLocal_card hC, hu4]
      have husub : ofLocal m C u ⊆ Y := by rw [← hy, ofLocal_subset_iff hC]; exact huy
      have hufac := hY4 _ husub hu4'
      rw [globalFacet, mem_biUnion] at hufac
      obtain ⟨C', hC', huC'⟩ := hufac
      obtain ⟨f', hf', hfeq'⟩ := mem_image.mp huC'
      have h3 : 3 ≤ u.card := by omega
      obtain ⟨_, hueq⟩ := ofLocal_eq_ofLocal hC hC' h3 hfeq'.symm
      exact hunot (hueq ▸ hf')
    rainbow := by
      intro B hB c
      rw [globalBare, mem_biUnion] at hB
      obtain ⟨C, hC, hBC⟩ := hB
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hBC
      obtain ⟨f, hf, hbf, hfc⟩ := local_rainbow hd0 hd7 hb c
      refine ⟨ofLocal m C f, mem_biUnion.mpr ⟨C, hC, mem_image_of_mem _ hf⟩, ?_, ?_⟩
      · rw [ofLocal_subset_iff hC]; exact hbf
      · rw [globalColor_ofLocal hd0 hd7 hC hf]; exact hfc }

private lemma globalBare_card (m : ℕ) [DecidableEq (Pt m)] :
    (globalBare m).card = (circles m).card * 648 := by
  have hdisj : Set.PairwiseDisjoint (circles m : Set (Finset (Pt m)))
      (fun C => localBare.image (ofLocal m C)) := by
    intro C₁ h₁ C₂ h₂ hne
    rw [Function.onFun, disjoint_left]
    intro B hB₁ hB₂
    obtain ⟨b₁, hb₁, rfl⟩ := mem_image.mp hB₁
    obtain ⟨b₂, hb₂, heq⟩ := mem_image.mp hB₂
    have h3 : 3 ≤ b₁.card := by rw [(mem_localBare_iff.mp hb₁).1]
    exact hne (ofLocal_eq_ofLocal (mem_coe.mp h₁) (mem_coe.mp h₂) h3 heq.symm).1
  rw [globalBare, card_biUnion hdisj]
  have hterm : ∀ C ∈ circles m, (localBare.image (ofLocal m C)).card = 648 := by
    intro C hC
    rw [card_image_of_injective _ (ofLocal_inj hC), localBare_card]
  rw [sum_congr rfl hterm, sum_const]
  simp

private lemma globalFacet_card (m d : ℕ) [DecidableEq (Pt m)] (hd7 : d ≤ 7) :
    (globalFacet m d hd7).card = (circles m).card * (216 * d) := by
  have hdisj : Set.PairwiseDisjoint (circles m : Set (Finset (Pt m)))
      (fun C => (localFacet d hd7).image (ofLocal m C)) := by
    intro C₁ h₁ C₂ h₂ hne
    rw [Function.onFun, disjoint_left]
    intro F hF₁ hF₂
    obtain ⟨f₁, hf₁, rfl⟩ := mem_image.mp hF₁
    obtain ⟨f₂, hf₂, heq⟩ := mem_image.mp hF₂
    have h3 : 3 ≤ f₁.card := by rw [localFacet_mem_card hf₁]; omega
    exact hne (ofLocal_eq_ofLocal (mem_coe.mp h₁) (mem_coe.mp h₂) h3 heq.symm).1
  rw [globalFacet, card_biUnion hdisj]
  have hterm : ∀ C ∈ circles m, ((localFacet d hd7).image (ofLocal m C)).card = 216 * d := by
    intro C hC
    rw [card_image_of_injective _ (ofLocal_inj hC), localFacet_card d hd7]
  rw [sum_congr rfl hterm, sum_const]
  simp

theorem exists_sharp_data_ratio (m d : ℕ) (hm : 1 ≤ m) (hd0 : 0 < d) (hd7 : d ≤ 7) :
    letI : Fintype (Pt m) := ptFintype m
    letI : DecidableEq (Pt m) := Classical.decEq (Pt m)
    ∃ (A : Finset (Finset (Pt m ⊕ Fin d))) (D : Finset (Pt m ⊕ Fin d)),
      (∀ L ∈ A, L.card = 4) ∧
      D.card = d ∧
      0 < Sharp.weight 4 A ∧
      Sharp.weight 4 (insert D A) / Sharp.weight 4 A = (d : ℚ) / (3 + d : ℕ) := by
  letI : Fintype (Pt m) := ptFintype m
  letI : DecidableEq (Pt m) := Classical.decEq (Pt m)
  let K := globalData m d hm hd0 hd7
  have hcnt : Fintype.card (Fin d) * K.bare.card = 3 * K.facet.card := by
    dsimp only [K, globalData]
    rw [Fintype.card_fin, globalBare_card, globalFacet_card]
    ring
  have hpos : 0 < K.facet.card := by
    dsimp only [K, globalData]
    rw [globalFacet_card]
    exact Nat.mul_pos (card_pos.mpr (circles_nonempty m)) (by omega)
  have hd_pos : 0 < Fintype.card (Fin d) := by
    simpa using hd0
  obtain ⟨hwpos, hratio⟩ := Sharp.ratio_from_counts K (Sharp.base_iff K) (Sharp.adjoin_iff K)
    hcnt hpos hd_pos
  refine ⟨Sharp.base K, Sharp.markers (Pt m) (Fin d), ?_, ?_, hwpos, ?_⟩
  · intro L hL
    exact Sharp.uniform_base K L hL
  · simp [Sharp.card_markers]
  · simpa using hratio

end InfiniteGeometricExtremizers.Gluing
