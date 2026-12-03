module

public import MinimumPalette
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Converse of the Minimum-Palette Steiner Partition Theorem

Proves the sufficiency direction of Theorem 3 (`steiner_partition_imp_attains_equality`)
and combines both directions into `minimum_palette_iff_steiner_partition`.
-/

@[expose] public section

namespace ExtremizerRigidity

open Classical in
private lemma steiner_choose_identity (s : ℕ) (hs : 2 ≤ s) :
    s * Nat.choose (2 * s - 2) s = (s - 1) * Nat.choose (2 * s - 2) (s - 1) := by
  have h := @Nat.choose_mul (2 * s - 2) s (s - 1) (by omega)
  have h1 : Nat.choose s (s - 1) = s := by
    rw [Nat.choose_symm (by omega : 1 ≤ s), Nat.choose_one_right]
  have h2 : Nat.choose (2 * s - 2 - (s - 1)) (s - (s - 1)) = s - 1 := by
    rw [show 2 * s - 2 - (s - 1) = s - 1 by omega, show s - (s - 1) = 1 by omega,
      Nat.choose_one_right]
  rw [h1, h2] at h
  rw [mul_comm s _, mul_comm (s - 1) _]
  exact h

open Classical in
private theorem steiner_partition_imp_attains_equality_diag {α : Type} [DecidableEq α]
    {s : ℕ} (hd : 2 ≤ s)
    {E : Finset α} (hE2 : E.card = 2 * s - 2)
    (hpart : HasSteinerPartition E s) :
    AttainsEqualityOnPalette E s s := by
  obtain ⟨ℬ, hS, hdisj, hunion⟩ := hpart
  let f : Finset α → Fin s := fun C =>
    if h : ∃ i, C ∈ ℬ i then Classical.choose h else ⟨0, by omega⟩
  have hf_mem : ∀ C ∈ E.powersetCard (s - 1), C ∈ ℬ (f C) := by
    intro C hC
    have hmem : C ∈ Finset.univ.biUnion ℬ := hunion.symm ▸ hC
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
    have hex : ∃ i, C ∈ ℬ i := ⟨i, hi⟩
    simpa [f, hex] using Classical.choose_spec hex
  have hf_eq : ∀ {C : Finset α} {i : Fin s}, C ∈ ℬ i → f C = i := by
    intro C i hi
    have hCpow : C ∈ E.powersetCard (s - 1) :=
      Finset.mem_powersetCard.mpr ((hS i).1 C hi)
    have hmem' : C ∈ ℬ (f C) := hf_mem C hCpow
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj (f C) i hne) hmem' hi
  have hf_facet_inj : ∀ Q ∈ E.powersetCard s, Set.InjOn (fun x => f (Q.erase x)) (Q : Set α) := by
    intro Q hQ x₁ hx₁ x₂ hx₂ hfeq
    by_contra hne
    have hQE := (Finset.mem_powersetCard.mp hQ).1
    have hQc := (Finset.mem_powersetCard.mp hQ).2
    let K := (Q.erase x₁).erase x₂
    have hKE : K ⊆ E := (Finset.erase_subset x₂ _).trans ((Finset.erase_subset x₁ Q).trans hQE)
    have hx₂er : x₂ ∈ Q.erase x₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hx₂⟩
    have hKc : K.card = s - 2 := by
      dsimp only [K]
      rw [Finset.card_erase_of_mem hx₂er, Finset.card_erase_of_mem hx₁, hQc]
      omega
    have hQ₁_pow : Q.erase x₁ ∈ E.powersetCard (s - 1) := Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset x₁ Q).trans hQE, by rw [Finset.card_erase_of_mem hx₁, hQc]⟩
    have hQ₂_pow : Q.erase x₂ ∈ E.powersetCard (s - 1) := Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset x₂ Q).trans hQE, by rw [Finset.card_erase_of_mem hx₂, hQc]⟩
    let i := f (Q.erase x₁)
    have h1 : Q.erase x₁ ∈ ℬ i := hf_mem _ hQ₁_pow
    have h2 : Q.erase x₂ ∈ ℬ i := by
      dsimp only [i]
      dsimp only at hfeq
      rw [hfeq]
      exact hf_mem _ hQ₂_pow
    have hK₁ : K ⊆ Q.erase x₁ := Finset.erase_subset x₂ _
    have hK₂ : K ⊆ Q.erase x₂ := by
      intro z hz
      have hz1 := Finset.mem_erase.mp hz
      have hz2 := Finset.mem_erase.mp hz1.2
      exact Finset.mem_erase.mpr ⟨hz1.1, hz2.2⟩
    obtain ⟨_, _, huniq⟩ := (hS i).2 K hKE hKc
    have hEq := (huniq (Q.erase x₁) ⟨h1, hK₁⟩).trans (huniq (Q.erase x₂) ⟨h2, hK₂⟩).symm
    have hx₂in : x₂ ∈ Q.erase x₂ := hEq ▸ hx₂er
    exact Finset.notMem_erase x₂ Q hx₂in
  have hf_facet_surj : ∀ Q ∈ E.powersetCard s, ∀ i : Fin s, ∃ x ∈ Q, f (Q.erase x) = i := by
    intro Q hQ i
    have hQc := (Finset.mem_powersetCard.mp hQ).2
    have himg : Q.image (fun x => f (Q.erase x)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn (hf_facet_inj Q hQ), hQc, Fintype.card_fin]
    have hi_mem : i ∈ Q.image (fun x => f (Q.erase x)) := by rw [himg]; exact Finset.mem_univ i
    exact Finset.mem_image.mp hi_mem
  -- Construct A and D on α ⊕ Fin s
  let A_ext : Finset (Finset (α ⊕ Fin s)) :=
    (E.powersetCard s).image (fun L => L.image Sum.inl)
  let A_mk : Finset (Finset (α ⊕ Fin s)) :=
    (E.powersetCard (s - 1)).image (fun R => insert (Sum.inr (f (E \ R))) (R.image Sum.inl))
  let A : Finset (Finset (α ⊕ Fin s)) := A_ext ∪ A_mk
  let D : Finset (α ⊕ Fin s) := Finset.univ.image Sum.inr
  have hA_unif : ∀ L ∈ A, L.card = s := by
    intro L hL
    rcases Finset.mem_union.mp hL with hL1 | hL2
    · obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hL1
      rw [Finset.card_image_of_injective _ Sum.inl_injective, (Finset.mem_powersetCard.mp hL₀).2]
    · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hL2
      have hnot : Sum.inr (f (E \ R)) ∉ R.image Sum.inl := by
        simp only [Finset.mem_image]
        rintro ⟨_, _, h⟩
        exact nomatch h
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Sum.inl_injective,
        (Finset.mem_powersetCard.mp hR).2]
      omega
  have hD_card : D.card = s := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hcolorSet_eq : colorSet A = E.image Sum.inl ∪ D := by
    ext z
    simp only [mem_colorSet, Finset.mem_union, Finset.mem_image, D, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨L, hLA, hzL⟩
      rcases Finset.mem_union.mp hLA with hL1 | hL2
      · obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hL1
        obtain ⟨a, haL₀, rfl⟩ := Finset.mem_image.mp hzL
        exact Or.inl ⟨a, (Finset.mem_powersetCard.mp hL₀).1 haL₀, rfl⟩
      · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hL2
        rcases Finset.mem_insert.mp hzL with rfl | hzR
        · exact Or.inr ⟨_, rfl⟩
        · obtain ⟨a, haR, rfl⟩ := Finset.mem_image.mp hzR
          exact Or.inl ⟨a, (Finset.mem_powersetCard.mp hR).1 haR, rfl⟩
    · rintro (⟨e, heE, rfl⟩ | ⟨i, rfl⟩)
      · have hle : s - 1 ≤ (E.erase e).card := by
          rw [Finset.card_erase_of_mem heE, hE2]; omega
        obtain ⟨S, hSE, hSc⟩ := Finset.exists_subset_card_eq hle
        have heS : e ∉ S := fun h => Finset.notMem_erase e E (hSE h)
        have hpow : insert e S ∈ E.powersetCard s := Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨heE, hSE.trans (Finset.erase_subset e E)⟩,
           by rw [Finset.card_insert_of_notMem heS, hSc]; omega⟩
        refine ⟨(insert e S).image Sum.inl, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hpow, rfl⟩), ?_⟩
        exact Finset.mem_image.mpr ⟨e, Finset.mem_insert_self e S, rfl⟩
      · have hle : s - 2 ≤ E.card := by rw [hE2]; omega
        obtain ⟨K, hKE, hKc⟩ := Finset.exists_subset_card_eq hle
        obtain ⟨C, ⟨hCB, _⟩, _⟩ := (hS i).2 K hKE hKc
        have hCE : C ⊆ E := (hS i).1 C hCB |>.1
        have hCc : C.card = s - 1 := (hS i).1 C hCB |>.2
        have hfC : f C = i := hf_eq hCB
        let R := E \ C
        have hRpow : R ∈ E.powersetCard (s - 1) := Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hCE, hE2, hCc]; omega⟩
        have hER : E \ R = C := Finset.sdiff_sdiff_eq_self hCE
        refine ⟨insert (Sum.inr (f (E \ R))) (R.image Sum.inl),
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨R, hRpow, rfl⟩), ?_⟩
        rw [hER, hfC]
        exact Finset.mem_insert_self _ _
  have hED_eq : colorSet A \ D = E.map Function.Embedding.inl := by
    have hdisj_ED : Disjoint (E.image Sum.inl) D := by
      rw [Finset.disjoint_left]
      rintro z h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      exact nomatch h
    rw [hcolorSet_eq, Finset.union_sdiff_cancel_right hdisj_ED]
    ext z
    simp [Function.Embedding.inl]
  -- Classify hitting sets and minimal hitting sets of A
  let leftPart : Finset (α ⊕ Fin s) → Finset α := fun T => E.filter (fun a => Sum.inl a ∈ T)
  let rightPart : Finset (α ⊕ Fin s) → Finset (Fin s) := fun T => Finset.univ.filter (fun i => Sum.inr i ∈ T)
  have hT_split : ∀ T ⊆ colorSet A, T = (leftPart T).image Sum.inl ∪ (rightPart T).image Sum.inr := by
    intro T hT
    ext z
    simp only [Finset.mem_union, Finset.mem_image, leftPart, rightPart, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hz
      have hzc := hcolorSet_eq ▸ hT hz
      rcases Finset.mem_union.mp hzc with hz1 | hz2
      · obtain ⟨a, haE, rfl⟩ := Finset.mem_image.mp hz1
        exact Or.inl ⟨a, ⟨haE, hz⟩, rfl⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz2
        exact Or.inr ⟨i, hz, rfl⟩
    · rintro (⟨a, ⟨_, haT⟩, rfl⟩ | ⟨i, hiT, rfl⟩) <;> assumption
  have hhit_iff : ∀ T ⊆ colorSet A,
      IsHittingSet A T ↔ s - 1 ≤ (leftPart T).card ∧
        ((leftPart T).card = s - 1 → f (leftPart T) ∈ rightPart T) := by
    intro T hT
    set Q := leftPart T
    set K := rightPart T
    have hQE : Q ⊆ E := Finset.filter_subset _ E
    have hTeq : T = Q.image Sum.inl ∪ K.image Sum.inr := hT_split T hT
    have h_ext : (∀ L ∈ A_ext, (T ∩ L).Nonempty) ↔ s - 1 ≤ Q.card := by
      constructor
      · intro hex
        by_contra hlt
        have hle : s ≤ (E \ Q).card := by
          rw [Finset.card_sdiff_of_subset hQE, hE2]; omega
        obtain ⟨L, hLEQ, hLc⟩ := Finset.exists_subset_card_eq hle
        have hLpow : L ∈ E.powersetCard s :=
          Finset.mem_powersetCard.mpr ⟨hLEQ.trans Finset.sdiff_subset, hLc⟩
        have hLmem : L.image Sum.inl ∈ A_ext := Finset.mem_image.mpr ⟨L, hLpow, rfl⟩
        obtain ⟨w, hw⟩ := hex _ hLmem
        rw [Finset.mem_inter] at hw
        obtain ⟨a, haL, rfl⟩ := Finset.mem_image.mp hw.2
        have haT : Sum.inl a ∈ T := hw.1
        have haQ : a ∈ Q := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hLEQ haL)).1, haT⟩
        exact (Finset.mem_sdiff.mp (hLEQ haL)).2 haQ
      · intro hQcard L hL
        obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hL
        have hL₀E := (Finset.mem_powersetCard.mp hL₀).1
        have hL₀c := (Finset.mem_powersetCard.mp hL₀).2
        have hnot_sub : ¬ L₀ ⊆ E \ Q := fun hsub => by
          have := Finset.card_le_card hsub
          rw [hL₀c, Finset.card_sdiff_of_subset hQE, hE2] at this
          omega
        obtain ⟨a, haL₀, haEQ⟩ := Finset.not_subset.mp hnot_sub
        have haE : a ∈ E := hL₀E haL₀
        have haQ : a ∈ Q := by
          by_contra h
          exact haEQ (Finset.mem_sdiff.mpr ⟨haE, h⟩)
        have haT : Sum.inl a ∈ T := (Finset.mem_filter.mp haQ).2
        exact ⟨Sum.inl a, Finset.mem_inter.mpr ⟨haT, Finset.mem_image.mpr ⟨a, haL₀, rfl⟩⟩⟩
    constructor
    · intro hhit
      have hQcard : s - 1 ≤ Q.card := h_ext.mp fun L hL => hhit.2 L (Finset.mem_union_left _ hL)
      refine ⟨hQcard, fun hQeq => ?_⟩
      let R := E \ Q
      have hRpow : R ∈ E.powersetCard (s - 1) := Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hQE, hE2, hQeq]; omega⟩
      have hRmem : insert (Sum.inr (f (E \ R))) (R.image Sum.inl) ∈ A_mk :=
        Finset.mem_image.mpr ⟨R, hRpow, rfl⟩
      obtain ⟨w, hw⟩ := hhit.2 _ (Finset.mem_union_right _ hRmem)
      rw [Finset.mem_inter] at hw
      rcases Finset.mem_insert.mp hw.2 with rfl | hwR
      · rw [Finset.sdiff_sdiff_eq_self hQE] at hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1⟩
      · exfalso
        obtain ⟨a, haR, rfl⟩ := Finset.mem_image.mp hwR
        have haQ : a ∈ Q := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp haR).1, hw.1⟩
        exact (Finset.mem_sdiff.mp haR).2 haQ
    · rintro ⟨hQcard, hK⟩
      refine ⟨hT, fun L hL => ?_⟩
      rcases Finset.mem_union.mp hL with hL1 | hL2
      · exact h_ext.mpr hQcard L hL1
      · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hL2
        have hRE := (Finset.mem_powersetCard.mp hR).1
        have hRc := (Finset.mem_powersetCard.mp hR).2
        by_cases hQR : (Q ∩ R).Nonempty
        · obtain ⟨a, ha⟩ := hQR
          rw [Finset.mem_inter] at ha
          have haT : Sum.inl a ∈ T := (Finset.mem_filter.mp ha.1).2
          exact ⟨Sum.inl a, Finset.mem_inter.mpr ⟨haT, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ha.2, rfl⟩)⟩⟩
        · have hdisjQR : Disjoint Q R := Finset.disjoint_iff_inter_eq_empty.mpr
            (Finset.not_nonempty_iff_eq_empty.mp hQR)
          have hQsub : Q ⊆ E \ R := Finset.subset_sdiff.mpr ⟨hQE, hdisjQR⟩
          have hERc : (E \ R).card = s - 1 := by
            rw [Finset.card_sdiff_of_subset hRE, hE2, hRc]; omega
          have hQeq : Q = E \ R := Finset.eq_of_subset_of_card_le hQsub (by rw [hERc]; exact hQcard)
          have hf_in : f (E \ R) ∈ K := by rw [← hQeq]; exact hK (by rw [hQeq, hERc])
          have hfT : Sum.inr (f (E \ R)) ∈ T := (Finset.mem_filter.mp hf_in).2
          exact ⟨Sum.inr (f (E \ R)), Finset.mem_inter.mpr ⟨hfT, Finset.mem_insert_self _ _⟩⟩
  let H_avoid_canon : Finset (Finset (α ⊕ Fin s)) :=
    (E.powersetCard s).image (fun Q => Q.image Sum.inl)
  let H_hit_canon : Finset (Finset (α ⊕ Fin s)) :=
    (E.powersetCard (s - 1)).image (fun C => insert (Sum.inr (f C)) (C.image Sum.inl))
  have hMin_eq : minimalHittingSets A = H_avoid_canon ∪ H_hit_canon := by
    ext T
    rw [mem_minimalHittingSets, Finset.mem_union]
    constructor
    · intro hTmin
      have hTc := hTmin.1.1
      have hhit := (hhit_iff T hTc).mp hTmin.1
      set Q := leftPart T
      set K := rightPart T
      have hQE : Q ⊆ E := Finset.filter_subset _ E
      have hQ_sub_T : Q.image Sum.inl ⊆ T := by
        intro z hz
        obtain ⟨a, haQ, rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp haQ).2
      by_cases hQge : s ≤ Q.card
      · obtain ⟨Q₀, hQ₀Q, hQ₀c⟩ := Finset.exists_subset_card_eq hQge
        have hQ₀_pow : Q₀ ∈ E.powersetCard s := Finset.mem_powersetCard.mpr ⟨hQ₀Q.trans hQE, hQ₀c⟩
        have hQ₀_sub_T : Q₀.image Sum.inl ⊆ T := (Finset.image_subset_image hQ₀Q).trans hQ_sub_T
        have hQ₀_cA : Q₀.image Sum.inl ⊆ colorSet A := hQ₀_sub_T.trans hTc
        have hleft_Q₀ : leftPart (Q₀.image Sum.inl) = Q₀ := by
          ext a
          simp only [leftPart, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨_, a', ha', hEq⟩
            exact Sum.inl_injective hEq ▸ ha'
          · intro ha
            exact ⟨hQE (hQ₀Q ha), a, ha, rfl⟩
        have hQ₀_hit : IsHittingSet A (Q₀.image Sum.inl) := by
          rw [hhit_iff _ hQ₀_cA, hleft_Q₀, hQ₀c]
          exact ⟨by omega, fun _ => by omega⟩
        have hEq := hTmin.2 _ hQ₀_sub_T hQ₀_hit
        left
        rw [← hEq]
        exact Finset.mem_image.mpr ⟨Q₀, hQ₀_pow, rfl⟩
      · have hQeq : Q.card = s - 1 := by omega
        have hfK : f Q ∈ K := hhit.2 hQeq
        have hQ_pow : Q ∈ E.powersetCard (s - 1) := Finset.mem_powersetCard.mpr ⟨hQE, hQeq⟩
        let S : Finset (α ⊕ Fin s) := insert (Sum.inr (f Q)) (Q.image Sum.inl)
        have hST : S ⊆ T := Finset.insert_subset_iff.mpr
          ⟨(Finset.mem_filter.mp hfK).2, hQ_sub_T⟩
        have hSc : S ⊆ colorSet A := hST.trans hTc
        have hleft_S : leftPart S = Q := by
          ext a
          simp only [S, leftPart, Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨_, h | ⟨a', ha', hEq⟩⟩
            · exact nomatch h
            · exact Sum.inl_injective hEq ▸ ha'
          · intro ha
            exact ⟨hQE ha, Or.inr ⟨a, ha, rfl⟩⟩
        have hright_S : f Q ∈ rightPart S := by
          simp [S, rightPart]
        have hS_hit : IsHittingSet A S := by
          rw [hhit_iff _ hSc, hleft_S, hQeq]
          exact ⟨le_rfl, fun _ => hright_S⟩
        have hEq := hTmin.2 S hST hS_hit
        right
        rw [← hEq]
        exact Finset.mem_image.mpr ⟨Q, hQ_pow, rfl⟩
    · rintro (hT1 | hT2)
      · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hT1
        have hQE := (Finset.mem_powersetCard.mp hQ).1
        have hQc := (Finset.mem_powersetCard.mp hQ).2
        have hQcA : Q.image Sum.inl ⊆ colorSet A := by
          rw [hcolorSet_eq]
          exact Finset.Subset.trans (Finset.image_subset_image hQE) Finset.subset_union_left
        have hleft : leftPart (Q.image Sum.inl) = Q := by
          ext a
          simp only [leftPart, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨_, a', ha', hEq⟩; exact Sum.inl_injective hEq ▸ ha'
          · intro ha; exact ⟨hQE ha, a, ha, rfl⟩
        have hhit : IsHittingSet A (Q.image Sum.inl) := by
          rw [hhit_iff _ hQcA, hleft, hQc]
          exact ⟨by omega, fun h => by omega⟩
        refine ⟨hhit, fun S hST hShit => ?_⟩
        have hScA : S ⊆ colorSet A := hST.trans hQcA
        have hScond := (hhit_iff S hScA).mp hShit
        have hleft_sub : leftPart S ⊆ Q := by
          intro a ha
          have haS : Sum.inl a ∈ Q.image Sum.inl := hST (Finset.mem_filter.mp ha).2
          obtain ⟨a', ha'Q, hEq⟩ := Finset.mem_image.mp haS
          exact Sum.inl_injective hEq ▸ ha'Q
        have hright_empty : rightPart S = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have hiQ : Sum.inr i ∈ Q.image Sum.inl := hST (Finset.mem_filter.mp hi).2
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp hiQ
          exact nomatch h
        have hleft_eq : leftPart S = Q := by
          by_contra hne
          have hlt : (leftPart S).card < Q.card :=
            Finset.card_lt_card (lt_of_le_of_ne hleft_sub hne)
          have hcard : (leftPart S).card = s - 1 := by omega
          have hfin : f (leftPart S) ∈ rightPart S := hScond.2 hcard
          rw [hright_empty] at hfin
          exact Finset.notMem_empty _ hfin
        rw [hT_split S hScA, hleft_eq, hright_empty, Finset.image_empty, Finset.union_empty]
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hT2
        have hCE := (Finset.mem_powersetCard.mp hC).1
        have hCc := (Finset.mem_powersetCard.mp hC).2
        have hCcA : insert (Sum.inr (f C)) (C.image Sum.inl) ⊆ colorSet A := by
          rw [hcolorSet_eq]
          refine Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f C, Finset.mem_univ _, rfl⟩), ?_⟩
          exact Finset.Subset.trans (Finset.image_subset_image hCE) Finset.subset_union_left
        have hleft : leftPart (insert (Sum.inr (f C)) (C.image Sum.inl)) = C := by
          ext a
          simp only [leftPart, Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨_, h | ⟨a', ha', hEq⟩⟩
            · exact nomatch h
            · exact Sum.inl_injective hEq ▸ ha'
          · intro ha; exact ⟨hCE ha, Or.inr ⟨a, ha, rfl⟩⟩
        have hhit : IsHittingSet A (insert (Sum.inr (f C)) (C.image Sum.inl)) := by
          rw [hhit_iff _ hCcA, hleft, hCc]
          exact ⟨le_rfl, fun _ => by simp [rightPart]⟩
        refine ⟨hhit, fun S hST hShit => ?_⟩
        have hScA : S ⊆ colorSet A := hST.trans hCcA
        have hScond := (hhit_iff S hScA).mp hShit
        have hleft_sub : leftPart S ⊆ C := by
          intro a ha
          rcases Finset.mem_insert.mp (hST (Finset.mem_filter.mp ha).2) with h | h
          · exact nomatch h
          · obtain ⟨a', ha'C, hEq⟩ := Finset.mem_image.mp h
            exact Sum.inl_injective hEq ▸ ha'C
        have hleft_eq : leftPart S = C :=
          Finset.eq_of_subset_of_card_le hleft_sub (by rw [hCc]; exact hScond.1)
        have hright_sub : rightPart S ⊆ {f C} := by
          intro i hi
          rw [Finset.mem_singleton]
          rcases Finset.mem_insert.mp (hST (Finset.mem_filter.mp hi).2) with h | h
          · exact Sum.inr_injective h
          · exfalso
            obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h
            exact nomatch hEq
        have hfS : f C ∈ rightPart S := by rw [← hleft_eq]; exact hScond.2 (by rw [hleft_eq, hCc])
        have hright_eq : rightPart S = {f C} :=
          Finset.Subset.antisymm hright_sub (Finset.singleton_subset_iff.mpr hfS)
        rw [hT_split S hScA, hleft_eq, hright_eq, Finset.image_singleton, Finset.union_comm,
          Finset.singleton_union]
  -- Compute minimalHittingSets (insert D A) = H_hit_canon
  have hMin_adjoin_eq : minimalHittingSets (insert D A) = H_hit_canon := by
    ext T
    rw [mem_minimalHittingSets]
    constructor
    · intro hTmin
      have hTc : T ⊆ colorSet A := by
        have := hTmin.1.1
        rw [colorSet_insert] at this
        intro z hz
        rcases Finset.mem_union.mp (this hz) with hzD | hzc
        · rw [hcolorSet_eq]; exact Finset.mem_union_right _ hzD
        · exact hzc
      have hTAhit : IsHittingSet A T := ⟨hTc, fun L hLA => hTmin.1.2 L (Finset.mem_insert_of_mem hLA)⟩
      obtain ⟨M, hMm, hMT⟩ := exists_minimal_hittingSet hTAhit
      rw [hMin_eq, Finset.mem_union] at hMm
      rcases hMm with hM1 | hM2
      · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hM1
        obtain ⟨w, hw⟩ := hTmin.1.2 D (Finset.mem_insert_self D A)
        rw [Finset.mem_inter] at hw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw.2
        obtain ⟨x, hxQ, hfx⟩ := hf_facet_surj Q hQ i
        have hQE := (Finset.mem_powersetCard.mp hQ).1
        have hQc := (Finset.mem_powersetCard.mp hQ).2
        have hQx_pow : Q.erase x ∈ E.powersetCard (s - 1) := Finset.mem_powersetCard.mpr
          ⟨(Finset.erase_subset x Q).trans hQE, by rw [Finset.card_erase_of_mem hxQ, hQc]⟩
        let M' : Finset (α ⊕ Fin s) := insert (Sum.inr i) ((Q.erase x).image Sum.inl)
        have hM'hit_can : M' ∈ H_hit_canon := Finset.mem_image.mpr ⟨Q.erase x, hQx_pow, by simp [M', hfx]⟩
        have hM'm := hMin_eq ▸ Finset.mem_union_right H_avoid_canon hM'hit_can
        have hM'sub : M' ⊆ T := Finset.insert_subset_iff.mpr
          ⟨hw.1, (Finset.image_subset_image (Finset.erase_subset x Q)).trans hMT⟩
        have hM'D : (M' ∩ D).Nonempty :=
          ⟨Sum.inr i, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩⟩
        have hM'hit : IsHittingSet (insert D A) M' := by
          rw [isHittingSet_insert_iff]
          have hM'A := (mem_minimalHittingSets.mp hM'm).1
          exact ⟨hM'A.1.trans Finset.subset_union_right, hM'A.2, hM'D⟩
        have hEq := hTmin.2 M' hM'sub hM'hit
        exact hEq ▸ hM'hit_can
      · have hMD : (M ∩ D).Nonempty := by
          obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hM2
          exact ⟨Sum.inr (f C), Finset.mem_inter.mpr
            ⟨Finset.mem_insert_self _ _, Finset.mem_image.mpr ⟨f C, Finset.mem_univ _, rfl⟩⟩⟩
        have hMm_orig := hMin_eq ▸ Finset.mem_union_right H_avoid_canon hM2
        have hMhit : IsHittingSet (insert D A) M := by
          rw [isHittingSet_insert_iff]
          have hMA := (mem_minimalHittingSets.mp hMm_orig).1
          exact ⟨hMA.1.trans Finset.subset_union_right, hMA.2, hMD⟩
        have hEq := hTmin.2 M hMT hMhit
        exact hEq ▸ hM2
    · intro hT2
      have hTm := hMin_eq ▸ Finset.mem_union_right H_avoid_canon hT2
      have hTD : (T ∩ D).Nonempty := by
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hT2
        exact ⟨Sum.inr (f C), Finset.mem_inter.mpr
          ⟨Finset.mem_insert_self _ _, Finset.mem_image.mpr ⟨f C, Finset.mem_univ _, rfl⟩⟩⟩
      exact mem_minimalHittingSets.mp (H_hit_subset_adjoin A D (Finset.mem_filter.mpr ⟨hTm, hTD⟩))
  -- Compute exact weights
  have hdisj_canon : Disjoint H_avoid_canon H_hit_canon := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨C, _, hEq⟩ := Finset.mem_image.mp h2
    have hmem : Sum.inr (f C) ∈ Q.image Sum.inl := hEq ▸ Finset.mem_insert_self _ _
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hmem
    exact nomatch h
  have havoid_inj : Set.InjOn (fun Q : Finset α => Q.image (Sum.inl : α → α ⊕ Fin s))
      (E.powersetCard s : Set (Finset α)) := by
    intro Q₁ _ Q₂ _ hEq
    exact Finset.image_injective Sum.inl_injective hEq
  have hhit_inj : Set.InjOn
      (fun C : Finset α => insert (Sum.inr (f C)) (C.image (Sum.inl : α → α ⊕ Fin s)))
      (E.powersetCard (s - 1) : Set (Finset α)) := by
    intro C₁ _ C₂ _ hEq
    ext a
    have ha := Finset.ext_iff.mp hEq (Sum.inl a)
    simpa using ha
  have havoid_card : H_avoid_canon.card = Nat.choose (2 * s - 2) s := by
    rw [Finset.card_image_of_injOn havoid_inj, Finset.card_powersetCard, hE2]
  have hhit_card : H_hit_canon.card = Nat.choose (2 * s - 2) (s - 1) := by
    rw [Finset.card_image_of_injOn hhit_inj, Finset.card_powersetCard, hE2]
  have havoid_sum : ∑ T ∈ H_avoid_canon, ((s : ℝ) ^ T.card)⁻¹ =
      (H_avoid_canon.card : ℝ) * ((s : ℝ) ^ s)⁻¹ := by
    have hc : ∀ T ∈ H_avoid_canon, T.card = s := by
      intro T hT
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hT
      rw [Finset.card_image_of_injective _ Sum.inl_injective, (Finset.mem_powersetCard.mp hQ).2]
    rw [Finset.sum_congr rfl fun T hT => by rw [hc T hT], Finset.sum_const, nsmul_eq_mul]
  have hhit_sum : ∑ T ∈ H_hit_canon, ((s : ℝ) ^ T.card)⁻¹ =
      (H_hit_canon.card : ℝ) * ((s : ℝ) ^ s)⁻¹ := by
    have hc : ∀ T ∈ H_hit_canon, T.card = s := by
      intro T hT
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hT
      have hnot : Sum.inr (f C) ∉ C.image (Sum.inl : α → α ⊕ Fin s) := by
        simp only [Finset.mem_image]; rintro ⟨_, _, h⟩; exact nomatch h
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Sum.inl_injective,
        (Finset.mem_powersetCard.mp hC).2]
      omega
    rw [Finset.sum_congr rfl fun T hT => by rw [hc T hT], Finset.sum_const, nsmul_eq_mul]
  have hW_A : weight s A = ((H_avoid_canon.card : ℝ) + (H_hit_canon.card : ℝ)) * ((s : ℝ) ^ s)⁻¹ := by
    unfold weight
    rw [hMin_eq, Finset.sum_union hdisj_canon, havoid_sum, hhit_sum, add_mul]
  have hW_AD : weight s (insert D A) = (H_hit_canon.card : ℝ) * ((s : ℝ) ^ s)⁻¹ := by
    unfold weight
    rw [hMin_adjoin_eq, hhit_sum]
  have hcnt : s * H_avoid_canon.card = (s - 1) * H_hit_canon.card := by
    rw [havoid_card, hhit_card]
    exact steiner_choose_identity s hd
  have hcntR : (s : ℝ) * (H_avoid_canon.card : ℝ) = ((s : ℝ) - 1) * (H_hit_canon.card : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) hcnt
    push_cast at this
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at this
    exact this
  have hsd_eq : ((s + s - 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
    have hnat : s + s - 1 = (2 * s - 1) := by omega
    rw [hnat, Nat.cast_sub (by omega : 1 ≤ 2 * s)]
    push_cast; ring
  have hsdne : ((s + s - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : s + s - 1 ≠ 0)
  have hsd_eq' : ((s + s - 1 : ℕ) : ℝ) * (H_hit_canon.card : ℝ) =
      (s : ℝ) * ((H_avoid_canon.card : ℝ) + (H_hit_canon.card : ℝ)) := by
    rw [hsd_eq]
    linarith [hcntR]
  have hratio : weight s (insert D A) = ((s : ℝ) / ((s + s - 1 : ℕ) : ℝ)) * weight s A := by
    rw [hW_AD, hW_A, div_mul_eq_mul_div, eq_div_iff hsdne]
    calc
      (H_hit_canon.card : ℝ) * ((s : ℝ) ^ s)⁻¹ * ((s + s - 1 : ℕ) : ℝ)
          = (((s + s - 1 : ℕ) : ℝ) * (H_hit_canon.card : ℝ)) * ((s : ℝ) ^ s)⁻¹ := by ring
      _ = ((s : ℝ) * ((H_avoid_canon.card : ℝ) + (H_hit_canon.card : ℝ))) * ((s : ℝ) ^ s)⁻¹ := by
          rw [hsd_eq']
      _ = (s : ℝ) * (((H_avoid_canon.card : ℝ) + (H_hit_canon.card : ℝ)) * ((s : ℝ) ^ s)⁻¹) := by ring
  exact ⟨α ⊕ Fin s, inferInstance, Function.Embedding.inl, A, D, hA_unif, hD_card, hED_eq,
    weight_pos (by omega : 1 ≤ s) A hA_unif, hratio⟩

open Classical in
theorem steiner_partition_imp_attains_equality {α : Type} [DecidableEq α]
    {s d : ℕ} (hd : 2 ≤ d) (_hds : d ≤ s)
    {E : Finset α} (hE : E.card = s + d - 2)
    (hdeq : d = s) (hpart : HasSteinerPartition E s) :
    AttainsEqualityOnPalette E s d := by
  rw [hdeq] at hd hE ⊢
  have hE2 : E.card = 2 * s - 2 := by rw [hE]; omega
  exact steiner_partition_imp_attains_equality_diag hd hE2 hpart

theorem minimum_palette_iff_steiner_partition {α : Type} [DecidableEq α]
    (s d : ℕ) (hd : 2 ≤ d) (hds : d ≤ s)
    (E : Finset α) (hE : E.card = s + d - 2) :
    AttainsEqualityOnPalette E s d ↔ d = s ∧ HasSteinerPartition E s :=
  ⟨attains_equality_imp_steiner_partition hd hds hE,
   fun ⟨hdeq, hpart⟩ => steiner_partition_imp_attains_equality hd hds hE hdeq hpart⟩

end ExtremizerRigidity
