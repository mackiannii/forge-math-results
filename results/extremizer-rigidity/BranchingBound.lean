module

public import Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Branching-Tree Extension Bound and Saturation Analysis

Unconditional formalization of Theorem 2.2 eq. (4) of Allagan et al. (`arXiv:2612.00371v1`)
together with the leaf-saturation uniqueness lemma (`saturated_unique_missed`) needed for
local-exchange rigidity.
-/

@[expose] public section

namespace ExtremizerRigidity

open Classical in
lemma mem_colorSet {α : Type} [DecidableEq α] (A : Finset (Finset α)) (x : α) :
    x ∈ colorSet A ↔ ∃ L ∈ A, x ∈ L := by
  simp [colorSet]

lemma subset_colorSet_of_mem {α : Type} [DecidableEq α] {A : Finset (Finset α)} {L : Finset α}
    (hL : L ∈ A) : L ⊆ colorSet A := by
  intro x hx
  exact (mem_colorSet A x).mpr ⟨L, hL, hx⟩

lemma mem_minimalHittingSets {α : Type} [DecidableEq α] {A : Finset (Finset α)} {T : Finset α} :
    T ∈ minimalHittingSets A ↔ IsMinimalHittingSet A T := by
  unfold minimalHittingSets
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨_, hmin⟩
    exact hmin
  · intro hmin
    exact ⟨hmin.1.1, hmin⟩

lemma exists_minimal_hittingSet {α : Type} [DecidableEq α] {A : Finset (Finset α)} {S : Finset α}
    (hS : IsHittingSet A S) : ∃ T ∈ minimalHittingSets A, T ⊆ S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    by_cases hmin : IsMinimalHittingSet A S
    · exact ⟨S, mem_minimalHittingSets.mpr hmin, Finset.Subset.rfl⟩
    · simp only [IsMinimalHittingSet, hS, true_and, not_forall] at hmin
      obtain ⟨S', hS'S, hS'hit, hne⟩ := hmin
      have hss : S' ⊂ S := lt_of_le_of_ne hS'S hne
      obtain ⟨T, hTm, hTS'⟩ := ih S'.card (Finset.card_lt_card hss) hS'hit rfl
      exact ⟨T, hTm, hTS'.trans hS'S⟩

lemma isHittingSet_colorSet {α : Type} [DecidableEq α] {s : ℕ} (hs : 1 ≤ s)
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s) :
    IsHittingSet A (colorSet A) := by
  refine ⟨Finset.Subset.rfl, fun L hL => ?_⟩
  have hne : L.Nonempty := Finset.card_pos.mp (by rw [hA L hL]; omega)
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, Finset.mem_inter.mpr ⟨subset_colorSet_of_mem hL hx, hx⟩⟩

lemma weight_pos {α : Type} [DecidableEq α] {s : ℕ} (hs : 1 ≤ s)
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s) :
    0 < weight s A := by
  obtain ⟨T, hTm, _⟩ := exists_minimal_hittingSet (isHittingSet_colorSet hs A hA)
  unfold weight
  refine Finset.sum_pos (fun M _ => ?_) ⟨T, hTm⟩
  have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  positivity

open Classical in
/-- Weight of minimal hitting sets of `A` containing `C`. -/
noncomputable def extWeight {α : Type} [DecidableEq α]
    (s : ℕ) (A : Finset (Finset α)) (C : Finset α) : ℝ :=
  ∑ M ∈ (minimalHittingSets A).filter (fun M => C ⊆ M), ((s : ℝ) ^ M.card)⁻¹

open Classical in
private lemma extWeight_eq_of_isHittingSet {α : Type} [DecidableEq α]
    {s : ℕ} (hs : 1 ≤ s) {A : Finset (Finset α)} {C : Finset α}
    (hC : IsHittingSet A C) :
    extWeight s A C ≤ ((s : ℝ) ^ C.card)⁻¹ ∧
    (extWeight s A C = ((s : ℝ) ^ C.card)⁻¹ → C ∈ minimalHittingSets A) := by
  have hsub : (minimalHittingSets A).filter (fun M => C ⊆ M) ⊆ {C} := by
    intro M hM
    simp only [Finset.mem_filter, mem_minimalHittingSets, Finset.mem_singleton] at hM ⊢
    exact (hM.1.2 C hM.2 hC).symm
  have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hterm_pos : (0 : ℝ) < ((s : ℝ) ^ C.card)⁻¹ := by positivity
  by_cases hCm : C ∈ minimalHittingSets A
  · have hfilt : (minimalHittingSets A).filter (fun M => C ⊆ M) = {C} := by
      refine Finset.Subset.antisymm hsub ?_
      intro M hM
      simp only [Finset.mem_singleton] at hM
      subst hM
      simp [hCm]
    rw [extWeight, hfilt, Finset.sum_singleton]
    exact ⟨le_rfl, fun _ => hCm⟩
  · have hfilt : (minimalHittingSets A).filter (fun M => C ⊆ M) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro M hM
      have hMC : M = C := Finset.mem_singleton.mp (hsub hM)
      subst hMC
      exact hCm (Finset.mem_filter.mp hM).1
    rw [extWeight, hfilt, Finset.sum_empty]
    exact ⟨le_of_lt hterm_pos, fun h => (ne_of_lt hterm_pos h).elim⟩

open Classical in
private lemma sum_biUnion_filter_le {α : Type} [DecidableEq α]
    {s : ℕ} {A : Finset (Finset α)} {L C : Finset α}
    (hsub : (minimalHittingSets A).filter (fun M => C ⊆ M) ⊆
      L.biUnion (fun y => (minimalHittingSets A).filter (fun M => insert y C ⊆ M))) :
    extWeight s A C ≤ ∑ y ∈ L, extWeight s A (insert y C) := by
  unfold extWeight
  set f : α → Finset (Finset α) := fun y => (minimalHittingSets A).filter (fun M => insert y C ⊆ M)
  set U := L.biUnion f
  have h1 : ∑ M ∈ (minimalHittingSets A).filter (fun M => C ⊆ M), ((s : ℝ) ^ M.card)⁻¹ ≤
      ∑ M ∈ U, ((s : ℝ) ^ M.card)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : ∑ M ∈ U, ((s : ℝ) ^ M.card)⁻¹ ≤
      ∑ M ∈ U, ∑ y ∈ L, (if M ∈ f y then ((s : ℝ) ^ M.card)⁻¹ else 0) := by
    refine Finset.sum_le_sum fun M hM => ?_
    obtain ⟨y, hyL, hyf⟩ := Finset.mem_biUnion.mp hM
    calc
      ((s : ℝ) ^ M.card)⁻¹ = if M ∈ f y then ((s : ℝ) ^ M.card)⁻¹ else 0 := by simp [hyf]
      _ ≤ ∑ y' ∈ L, (if M ∈ f y' then ((s : ℝ) ^ M.card)⁻¹ else 0) :=
        Finset.single_le_sum (f := fun y' => if M ∈ f y' then ((s : ℝ) ^ M.card)⁻¹ else 0)
          (fun _ _ => by dsimp only; split_ifs <;> positivity) hyL
  have h3 : ∑ M ∈ U, ∑ y ∈ L, (if M ∈ f y then ((s : ℝ) ^ M.card)⁻¹ else 0) =
      ∑ y ∈ L, ∑ M ∈ f y, ((s : ℝ) ^ M.card)⁻¹ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hfy : f y ⊆ U := Finset.subset_biUnion_of_mem f hy
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hfy]
  exact h1.trans (h2.trans h3.le)

open Classical in
private lemma extWeight_le_sum_branch {α : Type} [DecidableEq α]
    {s : ℕ} {A : Finset (Finset α)} {C L : Finset α}
    (hL : L ∈ A) :
    extWeight s A C ≤ ∑ y ∈ L, extWeight s A (insert y C) := by
  refine sum_biUnion_filter_le ?_
  intro M hM
  simp only [Finset.mem_filter, mem_minimalHittingSets, Finset.mem_biUnion] at hM ⊢
  obtain ⟨y, hy⟩ := hM.1.1.2 L hL
  rw [Finset.mem_inter] at hy
  exact ⟨y, hy.2, hM.1, Finset.insert_subset_iff.mpr ⟨hy.1, hM.2⟩⟩

open Classical in
theorem branching_tree_extension_bound {α : Type} [DecidableEq α]
    (s : ℕ) (hs : 1 ≤ s) (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s)
    (C : Finset α) (hC : C ⊆ colorSet A) :
    ∑ M ∈ (minimalHittingSets A).filter (fun M => C ⊆ M), ((s : ℝ) ^ M.card)⁻¹ ≤
      ((s : ℝ) ^ C.card)⁻¹ := by
  change extWeight s A C ≤ ((s : ℝ) ^ C.card)⁻¹
  induction hn : (colorSet A \ C).card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    subst hn
    by_cases hhit : IsHittingSet A C
    · exact (extWeight_eq_of_isHittingSet hs hhit).1
    · simp only [IsHittingSet, hC, true_and, not_forall] at hhit
      obtain ⟨L, hLA, hCL⟩ := hhit
      have hdisj : Disjoint C L := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hCL)
      have hbranch := extWeight_le_sum_branch (s := s) (C := C) hLA
      have hle : ∑ y ∈ L, extWeight s A (insert y C) ≤
          ∑ _y ∈ L, ((s : ℝ) ^ (C.card + 1))⁻¹ := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hyU : y ∈ colorSet A := subset_colorSet_of_mem hLA hy
        have hyC : y ∉ C := Finset.disjoint_right.mp hdisj hy
        have hsub' : insert y C ⊆ colorSet A := Finset.insert_subset_iff.mpr ⟨hyU, hC⟩
        have hlt : (colorSet A \ insert y C).card < (colorSet A \ C).card := by
          have hsdiff : colorSet A \ insert y C = (colorSet A \ C).erase y := by
            ext z; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
          rw [hsdiff]
          exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hyU, hyC⟩)
        have hih := ih (colorSet A \ insert y C).card hlt (insert y C) hsub' rfl
        rwa [Finset.card_insert_of_notMem hyC] at hih
      have hspos : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      have hsum_eq : ∑ _y ∈ L, ((s : ℝ) ^ (C.card + 1))⁻¹ = ((s : ℝ) ^ C.card)⁻¹ := by
        rw [Finset.sum_const, hA L hLA, nsmul_eq_mul, pow_succ]
        field_simp [hspos]
      exact (hbranch.trans hle).trans hsum_eq.le

open Classical in
lemma saturated_branching_step {α : Type} [DecidableEq α]
    {s : ℕ} (hs : 1 ≤ s) {A : Finset (Finset α)} (hA : ∀ L ∈ A, L.card = s)
    {C P : Finset α} (hC : C ⊆ colorSet A) (hP : P ∈ A) (hdisj : Disjoint C P)
    (hsat : extWeight s A C = ((s : ℝ) ^ C.card)⁻¹) :
    ∀ y ∈ P, extWeight s A (insert y C) = ((s : ℝ) ^ (C.card + 1))⁻¹ := by
  have hbranch : extWeight s A C ≤ ∑ y ∈ P, extWeight s A (insert y C) :=
    extWeight_le_sum_branch hP
  have hle : ∀ y ∈ P, extWeight s A (insert y C) ≤ ((s : ℝ) ^ (C.card + 1))⁻¹ := by
    intro y hy
    have hyU : y ∈ colorSet A := subset_colorSet_of_mem hP hy
    have hyC : y ∉ C := Finset.disjoint_right.mp hdisj hy
    have hbound := branching_tree_extension_bound s hs A hA (insert y C)
      (Finset.insert_subset_iff.mpr ⟨hyU, hC⟩)
    change extWeight s A (insert y C) ≤ _ at hbound
    rwa [Finset.card_insert_of_notMem hyC] at hbound
  have hspos : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hsum_eq : ∑ _y ∈ P, ((s : ℝ) ^ (C.card + 1))⁻¹ = ((s : ℝ) ^ C.card)⁻¹ := by
    rw [Finset.sum_const, hA P hP, nsmul_eq_mul, pow_succ]
    field_simp [hspos]
  have hsum_top : ∑ y ∈ P, extWeight s A (insert y C) =
      ∑ _y ∈ P, ((s : ℝ) ^ (C.card + 1))⁻¹ := by
    apply le_antisymm
    · exact Finset.sum_le_sum hle
    · rw [hsum_eq, ← hsat]
      exact hbranch
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_top

open Classical in
lemma saturated_unique_missed {α : Type} [DecidableEq α]
    {s : ℕ} (hs : 1 ≤ s) {A : Finset (Finset α)} (hA : ∀ L ∈ A, L.card = s)
    {T : Finset α} (hT : T ∈ minimalHittingSets A) {c : α} (hc : c ∈ T)
    (hsat : extWeight s A (T.erase c) = ((s : ℝ) ^ (T.erase c).card)⁻¹) :
    (∃! P, P ∈ A ∧ Disjoint (T.erase c) P) ∧
    (∀ P ∈ A, Disjoint (T.erase c) P →
      (∀ y ∈ P, insert y (T.erase c) ∈ minimalHittingSets A) ∧
      (minimalHittingSets A).filter (fun M => T.erase c ⊆ M) =
        P.image (fun y => insert y (T.erase c))) := by
  set C := T.erase c
  have hTm := mem_minimalHittingSets.mp hT
  have hCsub : C ⊆ colorSet A := (Finset.erase_subset c T).trans hTm.1.1
  have hC_not_hit : ¬ IsHittingSet A C := by
    intro hChit
    have hEq := hTm.2 C (Finset.erase_subset c T) hChit
    have : c ∈ C := hEq ▸ hc
    exact Finset.notMem_erase c T this
  obtain ⟨P₀, hP₀A, hP₀disj⟩ : ∃ P ∈ A, Disjoint C P := by
    simp only [IsHittingSet, hCsub, true_and, not_forall] at hC_not_hit
    obtain ⟨P, hPA, hP⟩ := hC_not_hit
    exact ⟨P, hPA, Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hP)⟩
  have huniq : ∀ P ∈ A, Disjoint C P → ∀ P' ∈ A, Disjoint C P' → P = P' := by
    intro P hPA hPdisj P' hP'A hP'disj
    by_contra hne
    have hnotSub : ¬ P ⊆ P' := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [hA P hPA, hA P' hP'A]))
    obtain ⟨y, hyP, hyP'⟩ := Finset.not_subset.mp hnotSub
    have hcP' : c ∈ P' := by
      obtain ⟨z, hz⟩ := hTm.1.2 P' hP'A
      rw [Finset.mem_inter] at hz
      by_cases hzc : z = c
      · exact hzc ▸ hz.2
      · exfalso
        exact Finset.disjoint_left.mp hP'disj (Finset.mem_erase.mpr ⟨hzc, hz.1⟩) hz.2
    have hyc : y ≠ c := fun hyc => hyP' (hyc ▸ hcP')
    have hyC : y ∉ C := Finset.disjoint_right.mp hPdisj hyP
    have hyT : y ∉ T := by
      intro hyT
      exact hyC (Finset.mem_erase.mpr ⟨hyc, hyT⟩)
    have hsat1 := saturated_branching_step hs hA hCsub hPA hPdisj hsat y hyP
    rw [← Finset.card_insert_of_notMem hyC] at hsat1
    have hyC_sub : insert y C ⊆ colorSet A :=
      Finset.insert_subset_iff.mpr ⟨subset_colorSet_of_mem hPA hyP, hCsub⟩
    have hdisj1 : Disjoint (insert y C) P' :=
      Finset.disjoint_insert_left.mpr ⟨hyP', hP'disj⟩
    have hsat2 := saturated_branching_step hs hA hyC_sub hP'A hdisj1 hsat1 c hcP'
    have hT_eq : insert c (insert y C) = insert y T := by
      rw [Finset.insert_comm, Finset.insert_erase hc]
    have hc_not : c ∉ insert y C := by
      simp [C, hyc.symm]
    have hcard_eq : (insert y C).card + 1 = (insert y T).card := by
      rw [← Finset.card_insert_of_notMem hc_not, hT_eq]
    rw [hT_eq, hcard_eq] at hsat2
    have hhit_yT : IsHittingSet A (insert y T) := by
      refine ⟨Finset.insert_subset_iff.mpr ⟨subset_colorSet_of_mem hPA hyP, hTm.1.1⟩, ?_⟩
      intro L hLA
      obtain ⟨w, hw⟩ := hTm.1.2 L hLA
      rw [Finset.mem_inter] at hw
      exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hw.1, hw.2⟩⟩
    have hyTm := (extWeight_eq_of_isHittingSet hs hhit_yT).2 hsat2
    have hEq := (mem_minimalHittingSets.mp hyTm).2 T (Finset.subset_insert y T) hTm.1
    exact hyT (hEq ▸ Finset.mem_insert_self y T)
  refine ⟨⟨P₀, ⟨hP₀A, hP₀disj⟩, fun P ⟨hPA, hPdisj⟩ => huniq P hPA hPdisj P₀ hP₀A hP₀disj⟩, ?_⟩
  intro P hPA hPdisj
  have hmem : ∀ y ∈ P, insert y C ∈ minimalHittingSets A := by
    intro y hyP
    have hyhit : IsHittingSet A (insert y C) := by
      refine ⟨Finset.insert_subset_iff.mpr ⟨subset_colorSet_of_mem hPA hyP, hCsub⟩, ?_⟩
      intro L hLA
      by_cases hLP : L = P
      · subst hLP
        exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_insert_self y C, hyP⟩⟩
      · have hnotdisj : ¬ Disjoint C L := fun hCL => hLP (huniq L hLA hCL P hPA hPdisj)
        rw [Finset.not_disjoint_iff] at hnotdisj
        obtain ⟨w, hwC, hwL⟩ := hnotdisj
        exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hwC, hwL⟩⟩
    have hsaty := saturated_branching_step hs hA hCsub hPA hPdisj hsat y hyP
    have hyC : y ∉ C := Finset.disjoint_right.mp hPdisj hyP
    rw [← Finset.card_insert_of_notMem hyC] at hsaty
    exact (extWeight_eq_of_isHittingSet hs hyhit).2 hsaty
  refine ⟨hmem, ?_⟩
  ext M
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hMm, hCM⟩
    obtain ⟨y, hy⟩ := (mem_minimalHittingSets.mp hMm).1.2 P hPA
    rw [Finset.mem_inter] at hy
    refine ⟨y, hy.2, ?_⟩
    exact (mem_minimalHittingSets.mp hMm).2 (insert y C)
      (Finset.insert_subset_iff.mpr ⟨hy.1, hCM⟩) (mem_minimalHittingSets.mp (hmem y hy.2)).1
  · rintro ⟨y, hyP, rfl⟩
    exact ⟨hmem y hyP, Finset.subset_insert y C⟩

end ExtremizerRigidity
