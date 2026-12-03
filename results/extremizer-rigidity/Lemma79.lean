module

public import BranchingBound
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Charging Proof of Lemma 7.9 and Exact Equality Criterion

Proves:
- `lemma79_lower_bound`: Unconditional charging proof of Allagan et al. Lemma 7.9 for `1 ≤ d ≤ s`.
- `equality_iff_local_exchange`: Theorem 1, the exact IFF characterization of equality in Lemma 7.9
  for `2 ≤ d ≤ s` via the three local-exchange conditions.
- `equality_implies_card_balance`: Cardinality-level balance `d * b_k = (s - 1) * h_k` for all `k`.
-/

@[expose] public section

namespace ExtremizerRigidity

open Classical in
noncomputable def H_avoid {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  (minimalHittingSets A).filter (fun Q => Disjoint Q D)

open Classical in
noncomputable def H_hit {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  (minimalHittingSets A).filter (fun T => (T ∩ D).Nonempty)

open Classical in
noncomputable def H_hit1 {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  (minimalHittingSets A).filter (fun T => (T ∩ D).card = 1)

open Classical in
noncomputable def H_new {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  minimalHittingSets (insert D A) \ H_hit A D

open Classical in
noncomputable def W_avoid {α : Type} [DecidableEq α]
    (s : ℕ) (A : Finset (Finset α)) (D : Finset α) : ℝ :=
  ∑ Q ∈ H_avoid A D, ((s : ℝ) ^ Q.card)⁻¹

open Classical in
noncomputable def W_hit {α : Type} [DecidableEq α]
    (s : ℕ) (A : Finset (Finset α)) (D : Finset α) : ℝ :=
  ∑ T ∈ H_hit A D, ((s : ℝ) ^ T.card)⁻¹

open Classical in
noncomputable def V_new {α : Type} [DecidableEq α]
    (s : ℕ) (A : Finset (Finset α)) (D : Finset α) : ℝ :=
  ∑ T' ∈ H_new A D, ((s : ℝ) ^ T'.card)⁻¹

lemma colorSet_insert {α : Type} [DecidableEq α] (D : Finset α) (A : Finset (Finset α)) :
    colorSet (insert D A) = D ∪ colorSet A := by
  simp [colorSet]

lemma isHittingSet_insert_iff {α : Type} [DecidableEq α]
    {A : Finset (Finset α)} {D T : Finset α} :
    IsHittingSet (insert D A) T ↔
      T ⊆ D ∪ colorSet A ∧ (∀ L ∈ A, (T ∩ L).Nonempty) ∧ (T ∩ D).Nonempty := by
  simp only [IsHittingSet, colorSet_insert, Finset.mem_insert, forall_eq_or_imp]
  tauto

lemma isHittingSet_inter_colorSet {α : Type} [DecidableEq α]
    {A : Finset (Finset α)} {T : Finset α}
    (hT : ∀ L ∈ A, (T ∩ L).Nonempty) : IsHittingSet A (T ∩ colorSet A) := by
  refine ⟨Finset.inter_subset_right, fun L hL => ?_⟩
  obtain ⟨x, hx⟩ := hT L hL
  rw [Finset.mem_inter] at hx
  exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx.1, subset_colorSet_of_mem hL hx.2⟩, hx.2⟩⟩

lemma H_avoid_disj_H_hit {α : Type} [DecidableEq α] (A : Finset (Finset α)) (D : Finset α) :
    Disjoint (H_avoid A D) (H_hit A D) := by
  rw [Finset.disjoint_left]
  intro T hTa hTh
  simp only [H_avoid, H_hit, Finset.mem_filter] at hTa hTh
  exact (Finset.disjoint_iff_inter_eq_empty.mp hTa.2) ▸ hTh.2 |> Finset.Nonempty.ne_empty |> (· rfl)

lemma minimalHittingSets_eq_union {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) :
    minimalHittingSets A = H_avoid A D ∪ H_hit A D := by
  ext T
  simp only [H_avoid, H_hit, Finset.mem_union, Finset.mem_filter,
    Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  tauto

lemma weight_eq_avoid_add_hit {α : Type} [DecidableEq α]
    (s : ℕ) (A : Finset (Finset α)) (D : Finset α) :
    weight s A = W_avoid s A D + W_hit s A D := by
  unfold weight W_avoid W_hit
  rw [minimalHittingSets_eq_union A D, Finset.sum_union (H_avoid_disj_H_hit A D)]

lemma H_hit_subset_adjoin {α : Type} [DecidableEq α] (A : Finset (Finset α)) (D : Finset α) :
    H_hit A D ⊆ minimalHittingSets (insert D A) := by
  intro T hT
  simp only [H_hit, Finset.mem_filter, mem_minimalHittingSets] at hT ⊢
  refine ⟨⟨Finset.Subset.trans hT.1.1.1 (by rw [colorSet_insert]; exact Finset.subset_union_right),
    ?_⟩, ?_⟩
  · intro L hL
    rw [Finset.mem_insert] at hL
    rcases hL with rfl | hLA
    · exact hT.2
    · exact hT.1.1.2 L hLA
  · intro S hST hS
    exact hT.1.2 S hST ⟨hST.trans hT.1.1.1, fun L hLA => hS.2 L (Finset.mem_insert_of_mem hLA)⟩

lemma weight_adjoin_eq {α : Type} [DecidableEq α]
    (s : ℕ) (A : Finset (Finset α)) (D : Finset α) :
    weight s (insert D A) = W_hit s A D + V_new s A D := by
  unfold weight W_hit V_new H_new
  rw [← Finset.sum_sdiff (H_hit_subset_adjoin A D), add_comm]

lemma H_hit1_subset_H_hit {α : Type} [DecidableEq α] (A : Finset (Finset α)) (D : Finset α) :
    H_hit1 A D ⊆ H_hit A D := by
  intro T hT
  simp only [H_hit1, H_hit, Finset.mem_filter] at hT ⊢
  exact ⟨hT.1, Finset.card_pos.mp (by rw [hT.2]; omega)⟩

open Classical in
lemma mem_H_new_iff {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) (T' : Finset α) :
    T' ∈ H_new A D ↔
      ∃ Q ∈ H_avoid A D, ∃ c ∈ D, T' = insert c Q ∧ ∀ T ∈ H_hit A D, ¬ T ⊆ insert c Q := by
  simp only [H_new, Finset.mem_sdiff, mem_minimalHittingSets]
  constructor
  · rintro ⟨hT'min, hT'not⟩
    have hhit_inst := isHittingSet_insert_iff.mp hT'min.1
    obtain ⟨Q, hQm, hQT'⟩ := exists_minimal_hittingSet (isHittingSet_inter_colorSet hhit_inst.2.1)
    have hQT'' : Q ⊆ T' := hQT'.trans Finset.inter_subset_left
    have hQdisj : Disjoint Q D := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
      intro hQD
      have hQhit : Q ∈ H_hit A D := Finset.mem_filter.mpr ⟨hQm, hQD⟩
      have hQmin : IsMinimalHittingSet (insert D A) Q :=
        mem_minimalHittingSets.mp (H_hit_subset_adjoin A D hQhit)
      have hEq : Q = T' := hT'min.2 Q hQT'' hQmin.1
      exact hT'not (hEq ▸ hQhit)
    have hQa : Q ∈ H_avoid A D := Finset.mem_filter.mpr ⟨hQm, hQdisj⟩
    obtain ⟨c, hc⟩ := hhit_inst.2.2
    rw [Finset.mem_inter] at hc
    have hsub : insert c Q ⊆ T' := Finset.insert_subset_iff.mpr ⟨hc.1, hQT''⟩
    have hhit_cQ : IsHittingSet (insert D A) (insert c Q) := by
      rw [isHittingSet_insert_iff]
      refine ⟨hsub.trans hhit_inst.1, fun L hLA => ?_, ⟨c, Finset.mem_inter.mpr ⟨Finset.mem_insert_self c Q, hc.2⟩⟩⟩
      obtain ⟨w, hw⟩ := (mem_minimalHittingSets.mp hQm).1.2 L hLA
      rw [Finset.mem_inter] at hw
      exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hw.1, hw.2⟩⟩
    have hEq : insert c Q = T' := hT'min.2 (insert c Q) hsub hhit_cQ
    refine ⟨Q, hQa, c, hc.2, hEq.symm, ?_⟩
    intro T hTh hTsub
    have hTm := mem_minimalHittingSets.mp (H_hit_subset_adjoin A D hTh)
    have hEq2 : T = T' := hT'min.2 T (hTsub.trans hEq.le) hTm.1
    exact hT'not (hEq2 ▸ hTh)
  · rintro ⟨Q, hQa, c, hcD, rfl, hno⟩
    have hQa' := Finset.mem_filter.mp hQa
    have hQm := mem_minimalHittingSets.mp hQa'.1
    have hQdisj := hQa'.2
    have hhit_cQ : IsHittingSet (insert D A) (insert c Q) := by
      rw [isHittingSet_insert_iff]
      refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hcD,
          hQm.1.1.trans Finset.subset_union_right⟩, fun L hLA => ?_,
        ⟨c, Finset.mem_inter.mpr ⟨Finset.mem_insert_self c Q, hcD⟩⟩⟩
      obtain ⟨w, hw⟩ := hQm.1.2 L hLA
      rw [Finset.mem_inter] at hw
      exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hw.1, hw.2⟩⟩
    refine ⟨⟨hhit_cQ, ?_⟩, ?_⟩
    · intro S hScQ hS
      have hSinst := isHittingSet_insert_iff.mp hS
      obtain ⟨M, hMm, hMS⟩ := exists_minimal_hittingSet (isHittingSet_inter_colorSet hSinst.2.1)
      have hMS' : M ⊆ S := hMS.trans Finset.inter_subset_left
      have hMdisj : Disjoint M D := by
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
        intro hMD
        exact hno M (Finset.mem_filter.mpr ⟨hMm, hMD⟩) (hMS'.trans hScQ)
      have hcM : c ∉ M := Finset.disjoint_right.mp hMdisj hcD
      have hMQ : M ⊆ Q := by
        intro x hxM
        rcases Finset.mem_insert.mp (hScQ (hMS' hxM)) with rfl | hxQ
        · exact (hcM hxM).elim
        · exact hxQ
      have hMeqQ : M = Q := hQm.2 M hMQ (mem_minimalHittingSets.mp hMm).1
      have hQS : Q ⊆ S := hMeqQ ▸ hMS'
      obtain ⟨d', hd'⟩ := hSinst.2.2
      rw [Finset.mem_inter] at hd'
      have hd'eq : d' = c := by
        rcases Finset.mem_insert.mp (hScQ hd'.1) with rfl | hd'Q
        · rfl
        · exfalso; exact Finset.disjoint_left.mp hQdisj hd'Q hd'.2
      have hcS : c ∈ S := hd'eq ▸ hd'.1
      exact Finset.Subset.antisymm hScQ (Finset.insert_subset_iff.mpr ⟨hcS, hQS⟩)
    · intro hhit
      exact hno (insert c Q) hhit Finset.Subset.rfl

open Classical in
noncomputable def S_hit_pairs {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) : Finset (Finset α × α) :=
  (H_avoid A D ×ˢ D).filter (fun p => ∃ T ∈ H_hit A D, T ⊆ insert p.2 p.1)

open Classical in
noncomputable def S_new_pairs {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) : Finset (Finset α × α) :=
  (H_avoid A D ×ˢ D).filter (fun p => ¬ ∃ T ∈ H_hit A D, T ⊆ insert p.2 p.1)

open Classical in
private lemma insert_pair_injOn {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) :
    Set.InjOn (fun p : Finset α × α => insert p.2 p.1) (H_avoid A D ×ˢ D : Finset (Finset α × α)) := by
  intro ⟨Q₁, c₁⟩ h₁ ⟨Q₂, c₂⟩ h₂ hEq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
  have hQ₁d := (Finset.mem_filter.mp h₁.1).2
  have hQ₂d := (Finset.mem_filter.mp h₂.1).2
  have hc₁Q₁ : c₁ ∉ Q₁ := Finset.disjoint_right.mp hQ₁d h₁.2
  have hc₂Q₂ : c₂ ∉ Q₂ := Finset.disjoint_right.mp hQ₂d h₂.2
  have hQeq : Q₁ = Q₂ := by
    calc
      Q₁ = insert c₁ Q₁ \ D := by
        rw [Finset.insert_sdiff_of_mem _ h₁.2, Finset.sdiff_eq_self_of_disjoint hQ₁d]
      _ = insert c₂ Q₂ \ D := by dsimp only at hEq; rw [hEq]
      _ = Q₂ := by rw [Finset.insert_sdiff_of_mem _ h₂.2, Finset.sdiff_eq_self_of_disjoint hQ₂d]
  have hceq : c₁ = c₂ := by
    have hmem : c₁ ∈ insert c₂ Q₂ := by
      have : c₁ ∈ insert c₁ Q₁ := Finset.mem_insert_self c₁ Q₁
      dsimp only at hEq
      rwa [hEq] at this
    rcases Finset.mem_insert.mp hmem with rfl | hc₁Q₂
    · rfl
    · exact (hc₁Q₁ (hQeq ▸ hc₁Q₂)).elim
  exact Prod.ext hQeq hceq

open Classical in
private lemma V_new_eq_sum_pairs {α : Type} [DecidableEq α]
    (s : ℕ) (A : Finset (Finset α)) (D : Finset α) :
    V_new s A D = ∑ p ∈ S_new_pairs A D, ((s : ℝ) ^ (p.1.card + 1))⁻¹ := by
  have himg : H_new A D = (S_new_pairs A D).image (fun p => insert p.2 p.1) := by
    ext T'
    simp only [mem_H_new_iff, Finset.mem_image, S_new_pairs, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨Q, hQa, c, hcD, rfl, hno⟩
      exact ⟨(Q, c), ⟨⟨hQa, hcD⟩, by push_neg; exact hno⟩, rfl⟩
    · rintro ⟨⟨Q, c⟩, ⟨⟨hQa, hcD⟩, hno⟩, rfl⟩
      push_neg at hno
      exact ⟨Q, hQa, c, hcD, rfl, hno⟩
  unfold V_new
  rw [himg, Finset.sum_image]
  · refine Finset.sum_congr rfl fun ⟨Q, c⟩ hp => ?_
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hcQ : c ∉ Q := Finset.disjoint_right.mp (Finset.mem_filter.mp hp'.1).2 hp'.2
    rw [Finset.card_insert_of_notMem hcQ]
  · intro p₁ hp₁ p₂ hp₂ hEq
    exact insert_pair_injOn A D (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 hEq

open Classical in
private lemma mul_W_avoid_eq_sum_pairs {α : Type} [DecidableEq α]
    {s d : ℕ} (hs : 1 ≤ s) (A : Finset (Finset α)) (D : Finset α) (hD : D.card = d) :
    ((d : ℝ) / (s : ℝ)) * W_avoid s A D =
      V_new s A D + ∑ p ∈ S_hit_pairs A D, ((s : ℝ) ^ (p.1.card + 1))⁻¹ := by
  have hsne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hprod : ((d : ℝ) / (s : ℝ)) * W_avoid s A D =
      ∑ p ∈ H_avoid A D ×ˢ D, ((s : ℝ) ^ (p.1.card + 1))⁻¹ := by
    rw [Finset.sum_product, W_avoid, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    dsimp only
    rw [Finset.sum_const, hD, nsmul_eq_mul, pow_succ]
    field_simp [hsne]
  rw [hprod, V_new_eq_sum_pairs]
  have hsplit : H_avoid A D ×ˢ D = S_new_pairs A D ∪ S_hit_pairs A D := by
    ext p
    simp only [S_new_pairs, S_hit_pairs, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (S_new_pairs A D) (S_hit_pairs A D) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hsplit, Finset.sum_union hdisj]

open Classical in
private lemma hit_sub_insert_mem_hit1 {α : Type} [DecidableEq α]
    {A : Finset (Finset α)} {D Q T : Finset α} {c : α}
    (hQdisj : Disjoint Q D) (hcD : c ∈ D) (hThit : T ∈ H_hit A D) (hTsub : T ⊆ insert c Q) :
    T ∈ H_hit1 A D ∧ T ∩ D = {c} ∧ T \ D ⊆ Q := by
  have hThit' := Finset.mem_filter.mp hThit
  have hTDsub : T ∩ D ⊆ {c} := by
    intro x hx
    rw [Finset.mem_inter] at hx
    rcases Finset.mem_insert.mp (hTsub hx.1) with rfl | hxQ
    · exact Finset.mem_singleton_self x
    · exact (Finset.disjoint_left.mp hQdisj hxQ hx.2).elim
  have hTDeq : T ∩ D = {c} := by
    obtain ⟨w, hw⟩ := hThit'.2
    have hwc : w = c := Finset.mem_singleton.mp (hTDsub hw)
    subst hwc
    exact Finset.Subset.antisymm hTDsub (Finset.singleton_subset_iff.mpr hw)
  have hThit1 : T ∈ H_hit1 A D := Finset.mem_filter.mpr ⟨hThit'.1, by rw [hTDeq, Finset.card_singleton]⟩
  have hTsdiff : T \ D ⊆ Q := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rcases Finset.mem_insert.mp (hTsub hx.1) with rfl | hxQ
    · exact (hx.2 hcD).elim
    · exact hxQ
  exact ⟨hThit1, hTDeq, hTsdiff⟩

open Classical in
noncomputable def recips {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) (p : Finset α × α) : Finset (Finset α) :=
  (H_hit1 A D).filter (fun T => T ⊆ insert p.2 p.1)

open Classical in
noncomputable def otherExts {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D T : Finset α) : Finset (Finset α) :=
  (((minimalHittingSets A).filter (fun M => T \ D ⊆ M)).erase T) \
    ((H_avoid A D).filter (fun Q => T \ D ⊆ Q))

open Classical in
private lemma sum_recips_eq {α : Type} [DecidableEq α]
    (s : ℕ) (A : Finset (Finset α)) (D : Finset α) :
    ∑ p ∈ S_hit_pairs A D, ((recips A D p).card : ℝ) * ((s : ℝ) ^ (p.1.card + 1))⁻¹ =
      ∑ T ∈ H_hit1 A D, ∑ p ∈ (S_hit_pairs A D).filter (fun p => T ⊆ insert p.2 p.1),
        ((s : ℝ) ^ (p.1.card + 1))⁻¹ := by
  have hl : ∀ p ∈ S_hit_pairs A D,
      ((recips A D p).card : ℝ) * ((s : ℝ) ^ (p.1.card + 1))⁻¹ =
        ∑ T ∈ H_hit1 A D, (if T ⊆ insert p.2 p.1 then ((s : ℝ) ^ (p.1.card + 1))⁻¹ else 0) := by
    intro p _
    rw [← Finset.sum_filter]
    simp [recips, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_filter]

open Classical in
private lemma hit1_fiber_sum {α : Type} [DecidableEq α]
    {s : ℕ} (hs : 1 ≤ s) {A : Finset (Finset α)}
    {D T : Finset α} (hT : T ∈ H_hit1 A D) :
    (∑ p ∈ (S_hit_pairs A D).filter (fun p => T ⊆ insert p.2 p.1),
        ((s : ℝ) ^ (p.1.card + 1))⁻¹) +
      (s : ℝ)⁻¹ * (((s : ℝ) ^ (T \ D).card)⁻¹ - extWeight s A (T \ D) +
        ∑ M ∈ otherExts A D T, ((s : ℝ) ^ M.card)⁻¹) =
      (1 - (s : ℝ)⁻¹) * ((s : ℝ) ^ T.card)⁻¹ := by
  have hT' := Finset.mem_filter.mp hT
  have hTm := hT'.1
  have hT1 := hT'.2
  obtain ⟨c, hcTD⟩ := Finset.card_eq_one.mp hT1
  have hcT : c ∈ T := (Finset.mem_inter.mp (hcTD ▸ Finset.mem_singleton_self c)).1
  have hcD : c ∈ D := (Finset.mem_inter.mp (hcTD ▸ Finset.mem_singleton_self c)).2
  have hTsdiff : T \ D = T.erase c := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨hxT, hxD⟩
      exact ⟨fun h => hxD (h ▸ hcD), hxT⟩
    · rintro ⟨hxc, hxT⟩
      refine ⟨hxT, fun hxD => hxc ?_⟩
      exact Finset.mem_singleton.mp (hcTD ▸ Finset.mem_inter.mpr ⟨hxT, hxD⟩)
  have hTcard : (T \ D).card + 1 = T.card := by
    rw [hTsdiff, Finset.card_erase_add_one hcT]
  have hfib : (S_hit_pairs A D).filter (fun p => T ⊆ insert p.2 p.1) =
      ((H_avoid A D).filter (fun Q => T \ D ⊆ Q)).image (fun Q => (Q, c)) := by
    ext ⟨Q, c'⟩
    simp only [S_hit_pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨hQa, hc'D⟩, _⟩, hTsub⟩
      have hQdisj := (Finset.mem_filter.mp hQa).2
      have hc'eq : c' = c := by
        rcases Finset.mem_insert.mp (hTsub hcT) with hcc' | hcQ
        · exact hcc'.symm
        · exact (Finset.disjoint_left.mp hQdisj hcQ hcD).elim
      subst hc'eq
      have hTsQ : T \ D ⊆ Q := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rcases Finset.mem_insert.mp (hTsub hx.1) with rfl | hxQ
        · exact (hx.2 hcD).elim
        · exact hxQ
      exact ⟨Q, ⟨hQa, hTsQ⟩, rfl, rfl⟩
    · rintro ⟨Q, ⟨hQa, hTsQ⟩, hQeq, hceq⟩
      rw [← hQeq, ← hceq]
      have hTsub : T ⊆ insert c Q := by
        intro x hxT
        by_cases hxc : x = c
        · rw [hxc]; exact Finset.mem_insert_self c Q
        · have hxs : x ∈ T \ D := by
            rw [hTsdiff]; exact Finset.mem_erase.mpr ⟨hxc, hxT⟩
          exact Finset.mem_insert_of_mem (hTsQ hxs)
      exact ⟨⟨⟨hQa, hcD⟩, T, H_hit1_subset_H_hit A D hT, hTsub⟩, hTsub⟩
  rw [hfib, Finset.sum_image (fun _ _ _ _ h => (Prod.ext_iff.mp h).1)]
  have hsne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hsum_avoid :
      ∑ Q ∈ (H_avoid A D).filter (fun Q => T \ D ⊆ Q), ((s : ℝ) ^ (Q.card + 1))⁻¹ =
        (s : ℝ)⁻¹ * ∑ Q ∈ (H_avoid A D).filter (fun Q => T \ D ⊆ Q), ((s : ℝ) ^ Q.card)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [pow_succ]
    field_simp [hsne]
  have hT_mem_filt : T ∈ (minimalHittingSets A).filter (fun M => T \ D ⊆ M) :=
    Finset.mem_filter.mpr ⟨hTm, Finset.sdiff_subset⟩
  have havoid_sub_erase :
      (H_avoid A D).filter (fun Q => T \ D ⊆ Q) ⊆
        ((minimalHittingSets A).filter (fun M => T \ D ⊆ M)).erase T := by
    intro Q hQ
    rw [Finset.mem_erase, Finset.mem_filter]
    have hQa := Finset.mem_filter.mp hQ
    have hQdisj := (Finset.mem_filter.mp hQa.1).2
    refine ⟨fun hQT => ?_, (Finset.mem_filter.mp hQa.1).1, hQa.2⟩
    have hcQ : c ∈ Q := hQT.symm ▸ hcT
    exact Finset.disjoint_left.mp hQdisj hcQ hcD
  have hext_split :
      extWeight s A (T \ D) =
        ((s : ℝ) ^ T.card)⁻¹ +
          (∑ Q ∈ (H_avoid A D).filter (fun Q => T \ D ⊆ Q), ((s : ℝ) ^ Q.card)⁻¹) +
          (∑ M ∈ otherExts A D T, ((s : ℝ) ^ M.card)⁻¹) := by
    unfold extWeight otherExts
    rw [← Finset.add_sum_erase _ _ hT_mem_filt]
    rw [← Finset.sum_sdiff havoid_sub_erase]
    ring
  have hpow : ((s : ℝ) ^ (T \ D).card)⁻¹ = (s : ℝ) * ((s : ℝ) ^ T.card)⁻¹ := by
    rw [← hTcard, pow_succ]
    field_simp [hsne]
  rw [hsum_avoid, hext_split, hpow]
  field_simp [hsne]
  ring

open Classical in
private lemma gap_identity {α : Type} [DecidableEq α]
    {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s)
    (A : Finset (Finset α))
    {D : Finset α} (hD : D.card = d) :
    ((s + d - 1 : ℕ) : ℝ) / (s : ℝ) * weight s (insert D A) - ((d : ℝ) / (s : ℝ)) * weight s A =
      (((d - 1 : ℕ) : ℝ) / (s : ℝ)) * V_new s A D +
      (∑ p ∈ S_hit_pairs A D, (((recips A D p).card - 1 : ℕ) : ℝ) * ((s : ℝ) ^ (p.1.card + 1))⁻¹) +
      (∑ T ∈ H_hit1 A D, (s : ℝ)⁻¹ * (((s : ℝ) ^ (T \ D).card)⁻¹ - extWeight s A (T \ D) +
        ∑ M ∈ otherExts A D T, ((s : ℝ) ^ M.card)⁻¹)) +
      (1 - (s : ℝ)⁻¹) * ∑ T ∈ H_hit A D \ H_hit1 A D, ((s : ℝ) ^ T.card)⁻¹ := by
  have hs1 : 1 ≤ s := le_trans hd hds
  have hsne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hsub1 : ((s + d - 1 : ℕ) : ℝ) = (s : ℝ) + ((d - 1 : ℕ) : ℝ) := by
    have hnat : s + d - 1 = s + (d - 1) := by omega
    rw [hnat]; push_cast; ring
  have hsub2 : (d : ℝ) = 1 + ((d - 1 : ℕ) : ℝ) := by
    have hnat : d = 1 + (d - 1) := by omega
    conv_lhs => rw [hnat]
    push_cast; ring
  have hWh : W_hit s A D =
      (∑ T ∈ H_hit1 A D, ((s : ℝ) ^ T.card)⁻¹) +
      (∑ T ∈ H_hit A D \ H_hit1 A D, ((s : ℝ) ^ T.card)⁻¹) := by
    unfold W_hit
    rw [← Finset.sum_sdiff (H_hit1_subset_H_hit A D), add_comm]
  have hrec : ∑ p ∈ S_hit_pairs A D, ((s : ℝ) ^ (p.1.card + 1))⁻¹ +
      ∑ p ∈ S_hit_pairs A D, (((recips A D p).card - 1 : ℕ) : ℝ) * ((s : ℝ) ^ (p.1.card + 1))⁻¹ =
      ∑ p ∈ S_hit_pairs A D, ((recips A D p).card : ℝ) * ((s : ℝ) ^ (p.1.card + 1))⁻¹ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨Q, c⟩ hp => ?_
    have hp' := Finset.mem_filter.mp hp
    have hp_prod := Finset.mem_product.mp hp'.1
    obtain ⟨T, hThit, hTsub⟩ := hp'.2
    have hThit1 := (hit_sub_insert_mem_hit1 (Finset.mem_filter.mp hp_prod.1).2 hp_prod.2 hThit hTsub).1
    have hpos_card : 1 ≤ (recips A D (Q, c)).card :=
      Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hThit1, hTsub⟩⟩
    have hcast : (((recips A D (Q, c)).card - 1 : ℕ) : ℝ) = ((recips A D (Q, c)).card : ℝ) - 1 := by
      rw [Nat.cast_sub hpos_card, Nat.cast_one]
    rw [hcast]
    ring
  have hfib_sum :
      ∑ T ∈ H_hit1 A D,
        ((∑ p ∈ (S_hit_pairs A D).filter (fun p => T ⊆ insert p.2 p.1),
            ((s : ℝ) ^ (p.1.card + 1))⁻¹) +
          (s : ℝ)⁻¹ * (((s : ℝ) ^ (T \ D).card)⁻¹ - extWeight s A (T \ D) +
            ∑ M ∈ otherExts A D T, ((s : ℝ) ^ M.card)⁻¹)) =
      ∑ T ∈ H_hit1 A D, (1 - (s : ℝ)⁻¹) * ((s : ℝ) ^ T.card)⁻¹ :=
    Finset.sum_congr rfl fun T hT => hit1_fiber_sum hs1 hT
  rw [Finset.sum_add_distrib, ← sum_recips_eq, ← hrec] at hfib_sum
  have havoid := mul_W_avoid_eq_sum_pairs hs1 A D hD
  rw [weight_adjoin_eq, weight_eq_avoid_add_hit, hsub1]
  have hlhs :
      ((s : ℝ) + ((d - 1 : ℕ) : ℝ)) / (s : ℝ) * (W_hit s A D + V_new s A D) -
        (d : ℝ) / (s : ℝ) * (W_avoid s A D + W_hit s A D) =
      ((d - 1 : ℕ) : ℝ) / (s : ℝ) * V_new s A D +
        (1 - (s : ℝ)⁻¹) * W_hit s A D - ((d : ℝ) / (s : ℝ) * W_avoid s A D - V_new s A D) := by
    rw [hsub2]
    field_simp [hsne]
    ring
  rw [hlhs, havoid, hWh, mul_add, Finset.mul_sum]
  have hcancel : V_new s A D + ∑ p ∈ S_hit_pairs A D, ((s : ℝ) ^ (p.1.card + 1))⁻¹ - V_new s A D =
      ∑ p ∈ S_hit_pairs A D, ((s : ℝ) ^ (p.1.card + 1))⁻¹ := by ring
  rw [hcancel]
  linarith [hfib_sum]

lemma lemma79_lower_bound {α : Type} [DecidableEq α]
    (s d : ℕ) (hd : 1 ≤ d) (hds : d ≤ s)
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s)
    (D : Finset α) (hD : D.card = d) :
    ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) * weight s A ≤ weight s (insert D A) := by
  have hs1 : 1 ≤ s := le_trans hd hds
  have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hsdpos : (0 : ℝ) < ((s + d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s + d - 1)
  have hgap := gap_identity hd hds A hD
  have hg1 : 0 ≤ (((d - 1 : ℕ) : ℝ) / (s : ℝ)) * V_new s A D := by
    unfold V_new
    positivity
  have hg2 : 0 ≤ ∑ p ∈ S_hit_pairs A D,
      (((recips A D p).card - 1 : ℕ) : ℝ) * ((s : ℝ) ^ (p.1.card + 1))⁻¹ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hg3 : 0 ≤ ∑ T ∈ H_hit1 A D,
      (s : ℝ)⁻¹ * (((s : ℝ) ^ (T \ D).card)⁻¹ - extWeight s A (T \ D) +
        ∑ M ∈ otherExts A D T, ((s : ℝ) ^ M.card)⁻¹) := by
    refine Finset.sum_nonneg fun T hT => ?_
    have hTm := mem_minimalHittingSets.mp (Finset.mem_filter.mp hT).1
    have hbound := branching_tree_extension_bound s hs1 A hA (T \ D)
      (Finset.sdiff_subset.trans hTm.1.1)
    change extWeight s A (T \ D) ≤ ((s : ℝ) ^ (T \ D).card)⁻¹ at hbound
    have hsum_nn : 0 ≤ ∑ M ∈ otherExts A D T, ((s : ℝ) ^ M.card)⁻¹ :=
      Finset.sum_nonneg fun _ _ => by positivity
    refine mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr hbound) hsum_nn)
  have hg4 : 0 ≤ (1 - (s : ℝ)⁻¹) * ∑ T ∈ H_hit A D \ H_hit1 A D, ((s : ℝ) ^ T.card)⁻¹ := by
    have h1s : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs1)
    exact mul_nonneg (sub_nonneg.mpr h1s) (Finset.sum_nonneg fun _ _ => by positivity)
  have hdiff : 0 ≤ ((s + d - 1 : ℕ) : ℝ) / (s : ℝ) * weight s (insert D A) -
      ((d : ℝ) / (s : ℝ)) * weight s A := by
    rw [hgap]
    linarith
  have hmul : ((d : ℝ) / (s : ℝ)) * weight s A ≤
      ((s + d - 1 : ℕ) : ℝ) / (s : ℝ) * weight s (insert D A) := by linarith
  have hclear : ((d : ℝ) * weight s A) / (s : ℝ) ≤
      (((s + d - 1 : ℕ) : ℝ) * weight s (insert D A)) / (s : ℝ) := by
    simpa only [div_mul_eq_mul_div] using hmul
  have hclear2 : (d : ℝ) * weight s A ≤ ((s + d - 1 : ℕ) : ℝ) * weight s (insert D A) :=
    (div_le_div_iff_of_pos_right hspos).mp hclear
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hsdpos).mpr (by linarith)

open Classical in
private lemma local_exchange_of_eq {α : Type} [DecidableEq α]
    {s d : ℕ} (hd : 2 ≤ d) (hds : d ≤ s)
    {A : Finset (Finset α)} (hA : ∀ L ∈ A, L.card = s)
    {D : Finset α} (hD : D.card = d)
    (heq : weight s (insert D A) = ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) * weight s A) :
    LocalExchangeProperty A D := by
  have hs1 : 1 ≤ s := by omega
  have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hsdne : ((s + d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : s + d - 1 ≠ 0)
  have hzero : ((s + d - 1 : ℕ) : ℝ) / (s : ℝ) * weight s (insert D A) -
      ((d : ℝ) / (s : ℝ)) * weight s A = 0 := by
    rw [heq]
    field_simp [hspos.ne', hsdne]
    ring
  have hgap := gap_identity (by omega : 1 ≤ d) hds A hD
  rw [hzero] at hgap
  have hg1_nn : 0 ≤ (((d - 1 : ℕ) : ℝ) / (s : ℝ)) * V_new s A D := by
    unfold V_new; positivity
  have hg2_nn : ∀ p ∈ S_hit_pairs A D,
      0 ≤ (((recips A D p).card - 1 : ℕ) : ℝ) * ((s : ℝ) ^ (p.1.card + 1))⁻¹ :=
    fun _ _ => by positivity
  have hg3_nn : ∀ T ∈ H_hit1 A D,
      0 ≤ (s : ℝ)⁻¹ * (((s : ℝ) ^ (T \ D).card)⁻¹ - extWeight s A (T \ D) +
        ∑ M ∈ otherExts A D T, ((s : ℝ) ^ M.card)⁻¹) := by
    intro T hT
    have hTm := mem_minimalHittingSets.mp (Finset.mem_filter.mp hT).1
    have hbound := branching_tree_extension_bound s hs1 A hA (T \ D)
      (Finset.sdiff_subset.trans hTm.1.1)
    change extWeight s A (T \ D) ≤ ((s : ℝ) ^ (T \ D).card)⁻¹ at hbound
    exact mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr hbound)
      (Finset.sum_nonneg fun _ _ => by positivity))
  have hg4_nn : 0 ≤ (1 - (s : ℝ)⁻¹) * ∑ T ∈ H_hit A D \ H_hit1 A D, ((s : ℝ) ^ T.card)⁻¹ := by
    have h1s : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs1)
    exact mul_nonneg (sub_nonneg.mpr h1s) (Finset.sum_nonneg fun _ _ => by positivity)
  have hg2_sum_nn : 0 ≤ ∑ p ∈ S_hit_pairs A D,
      (((recips A D p).card - 1 : ℕ) : ℝ) * ((s : ℝ) ^ (p.1.card + 1))⁻¹ :=
    Finset.sum_nonneg hg2_nn
  have hg3_sum_nn : 0 ≤ ∑ T ∈ H_hit1 A D,
      (s : ℝ)⁻¹ * (((s : ℝ) ^ (T \ D).card)⁻¹ - extWeight s A (T \ D) +
        ∑ M ∈ otherExts A D T, ((s : ℝ) ^ M.card)⁻¹) :=
    Finset.sum_nonneg hg3_nn
  have hg1_0 : (((d - 1 : ℕ) : ℝ) / (s : ℝ)) * V_new s A D = 0 := by linarith
  have hg2_0 : ∑ p ∈ S_hit_pairs A D,
      (((recips A D p).card - 1 : ℕ) : ℝ) * ((s : ℝ) ^ (p.1.card + 1))⁻¹ = 0 := by linarith
  have hg3_0 : ∑ T ∈ H_hit1 A D,
      (s : ℝ)⁻¹ * (((s : ℝ) ^ (T \ D).card)⁻¹ - extWeight s A (T \ D) +
        ∑ M ∈ otherExts A D T, ((s : ℝ) ^ M.card)⁻¹) = 0 := by linarith
  have hg4_0 : (1 - (s : ℝ)⁻¹) * ∑ T ∈ H_hit A D \ H_hit1 A D, ((s : ℝ) ^ T.card)⁻¹ = 0 := by
    linarith
  -- Step 1: H_hit = H_hit1
  have h1s_pos : (0 : ℝ) < 1 - (s : ℝ)⁻¹ := by
    have : (s : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < s))
    linarith
  have hhit_diff_empty : H_hit A D \ H_hit1 A D = ∅ := by
    have hsum0 : ∑ T ∈ H_hit A D \ H_hit1 A D, ((s : ℝ) ^ T.card)⁻¹ = 0 :=
      (mul_eq_zero.mp hg4_0).resolve_left h1s_pos.ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at hsum0
    rw [Finset.eq_empty_iff_forall_notMem]
    intro T hT
    have hpos_t : (0 : ℝ) < ((s : ℝ) ^ T.card)⁻¹ := by positivity
    exact hpos_t.ne' (hsum0 T hT)
  have hcond1 : ∀ T ∈ minimalHittingSets A, (T ∩ D).Nonempty → (T ∩ D).card = 1 := by
    intro T hTm hTD
    have hTh : T ∈ H_hit A D := Finset.mem_filter.mpr ⟨hTm, hTD⟩
    by_contra hne
    have : T ∈ H_hit A D \ H_hit1 A D := by
      rw [Finset.mem_sdiff, H_hit1, Finset.mem_filter]
      exact ⟨hTh, fun h => hne h.2⟩
    rw [hhit_diff_empty] at this
    exact Finset.notMem_empty T this
  -- Step 2: V_new = 0, so S_new_pairs = ∅ and S_hit_pairs = H_avoid ×ˢ D
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) / (s : ℝ) := by
    have : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    positivity
  have hV0 : V_new s A D = 0 := (mul_eq_zero.mp hg1_0).resolve_left hd1_pos.ne'
  have hSnew_empty : S_new_pairs A D = ∅ := by
    rw [V_new_eq_sum_pairs, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at hV0
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have : (0 : ℝ) < ((s : ℝ) ^ (p.1.card + 1))⁻¹ := by positivity
    exact this.ne' (hV0 p hp)
  have hShit_full : S_hit_pairs A D = H_avoid A D ×ˢ D := by
    ext p
    simp only [S_hit_pairs, Finset.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hp
      refine ⟨hp, ?_⟩
      by_contra hno
      have : p ∈ S_new_pairs A D := Finset.mem_filter.mpr ⟨hp, hno⟩
      rw [hSnew_empty] at this
      exact Finset.notMem_empty p this
  -- Step 3: Every T ∈ H_hit satisfies clause 3 (saturation + unique P)
  have hcond3_aux : ∀ T ∈ H_hit1 A D,
      ∃ C c P,
        T = insert c C ∧ c ∈ D ∧ Disjoint C D ∧
        P ∈ A ∧ Disjoint C P ∧ P ∩ D = {c} ∧
        (∀ L ∈ A, Disjoint C L → L = P) ∧
        (minimalHittingSets A).filter (fun Q => Disjoint Q D ∧ C ⊆ Q) =
          (P.erase c).image (fun y => insert y C) := by
    intro T hT
    have hT0 := (Finset.sum_eq_zero_iff_of_nonneg hg3_nn).mp hg3_0 T hT
    have hinner0 : ((s : ℝ) ^ (T \ D).card)⁻¹ - extWeight s A (T \ D) +
        ∑ M ∈ otherExts A D T, ((s : ℝ) ^ M.card)⁻¹ = 0 :=
      (mul_eq_zero.mp hT0).resolve_left (by positivity)
    have hTm := (Finset.mem_filter.mp hT).1
    have hbound := branching_tree_extension_bound s hs1 A hA (T \ D)
      (Finset.sdiff_subset.trans (mem_minimalHittingSets.mp hTm).1.1)
    change extWeight s A (T \ D) ≤ ((s : ℝ) ^ (T \ D).card)⁻¹ at hbound
    have hsub_nn : 0 ≤ ((s : ℝ) ^ (T \ D).card)⁻¹ - extWeight s A (T \ D) := sub_nonneg.mpr hbound
    have hoth_nn : 0 ≤ ∑ M ∈ otherExts A D T, ((s : ℝ) ^ M.card)⁻¹ :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsat_TD : extWeight s A (T \ D) = ((s : ℝ) ^ (T \ D).card)⁻¹ := by linarith
    have hoth_0 : ∑ M ∈ otherExts A D T, ((s : ℝ) ^ M.card)⁻¹ = 0 := by linarith
    have hoth_empty : otherExts A D T = ∅ := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at hoth_0
      rw [Finset.eq_empty_iff_forall_notMem]
      intro M hM
      have : (0 : ℝ) < ((s : ℝ) ^ M.card)⁻¹ := by positivity
      exact this.ne' (hoth_0 M hM)
    obtain ⟨c, hcTD⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2
    have hcT : c ∈ T := (Finset.mem_inter.mp (hcTD ▸ Finset.mem_singleton_self c)).1
    have hcD : c ∈ D := (Finset.mem_inter.mp (hcTD ▸ Finset.mem_singleton_self c)).2
    have hTsdiff : T \ D = T.erase c := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨hxT, hxD⟩
        exact ⟨fun h => hxD (h ▸ hcD), hxT⟩
      · rintro ⟨hxc, hxT⟩
        refine ⟨hxT, fun hxD => hxc ?_⟩
        exact Finset.mem_singleton.mp (hcTD ▸ Finset.mem_inter.mpr ⟨hxT, hxD⟩)
    rw [hTsdiff] at hsat_TD
    obtain ⟨⟨P, ⟨hPA, hPdisj⟩, hPuniq⟩, hPprops⟩ :=
      saturated_unique_missed hs1 hA hTm hcT hsat_TD
    obtain ⟨hPmem, hPfilt⟩ := hPprops P hPA hPdisj
    have hCDdisj : Disjoint (T.erase c) D := by
      rw [← hTsdiff]
      exact Finset.sdiff_disjoint
    have hTeq : T = insert c (T.erase c) := (Finset.insert_erase hcT).symm
    have hP_non_c_avoid : ∀ y ∈ P.erase c, Disjoint (insert y (T.erase c)) D := by
      intro y hy
      by_contra hnot_disj
      rw [Finset.not_disjoint_iff] at hnot_disj
      obtain ⟨w, hw1, hwD⟩ := hnot_disj
      have hwy : w = y := by
        rcases Finset.mem_insert.mp hw1 with rfl | hwC
        · rfl
        · exact (Finset.disjoint_left.mp hCDdisj hwC hwD).elim
      rw [hwy] at hwD
      have hyc : y ≠ c := (Finset.mem_erase.mp hy).1
      have hyP : y ∈ P := (Finset.mem_erase.mp hy).2
      have hM_mem : insert y (T.erase c) ∈ minimalHittingSets A := hPmem y hyP
      have hM_ne_T : insert y (T.erase c) ≠ T := by
        intro hEq
        have hcM : c ∈ insert y (T.erase c) := by rw [hEq]; exact hcT
        rcases Finset.mem_insert.mp hcM with hcy | hcC
        · exact hyc hcy.symm
        · exact Finset.notMem_erase c T hcC
      have hM_oth : insert y (T.erase c) ∈ otherExts A D T := by
        rw [otherExts, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨hM_ne_T, hM_mem, hTsdiff.symm ▸ Finset.subset_insert y _⟩, ?_⟩
        rintro ⟨hMa, _⟩
        have hMd := (Finset.mem_filter.mp hMa).2
        exact Finset.disjoint_left.mp hMd (Finset.mem_insert_self y _) hwD
      rw [hoth_empty] at hM_oth
      exact Finset.notMem_empty _ hM_oth
    have hPD : P ∩ D = {c} := by
      have hcP : c ∈ P := by
        obtain ⟨w, hw⟩ := (mem_minimalHittingSets.mp hTm).1.2 P hPA
        rw [Finset.mem_inter] at hw
        by_cases hwc : w = c
        · exact hwc ▸ hw.2
        · exfalso; exact Finset.disjoint_left.mp hPdisj (Finset.mem_erase.mpr ⟨hwc, hw.1⟩) hw.2
      refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hcP, hcD⟩))
      intro y hy
      rw [Finset.mem_inter] at hy
      rw [Finset.mem_singleton]
      by_contra hyc
      have hy_erase : y ∈ P.erase c := Finset.mem_erase.mpr ⟨hyc, hy.1⟩
      exact Finset.disjoint_left.mp (hP_non_c_avoid y hy_erase) (Finset.mem_insert_self y _) hy.2
    have hfilt_avoid : (minimalHittingSets A).filter (fun Q => Disjoint Q D ∧ T.erase c ⊆ Q) =
        (P.erase c).image (fun y => insert y (T.erase c)) := by
      ext Q
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hQm, hQdisj, hCQ⟩
        have hQfilt : Q ∈ (minimalHittingSets A).filter (fun M => T.erase c ⊆ M) :=
          Finset.mem_filter.mpr ⟨hQm, hCQ⟩
        rw [hPfilt, Finset.mem_image] at hQfilt
        obtain ⟨y, hyP, hyQ_eq⟩ := hQfilt
        refine ⟨y, Finset.mem_erase.mpr ⟨?_, hyP⟩, hyQ_eq⟩
        intro hyc
        rw [hyc] at hyQ_eq
        exact Finset.disjoint_left.mp hQdisj (hyQ_eq ▸ Finset.mem_insert_self c _) hcD
      · rintro ⟨y, hy, rfl⟩
        have hyP := (Finset.mem_erase.mp hy).2
        exact ⟨hPmem y hyP, hP_non_c_avoid y hy, Finset.subset_insert y _⟩
    exact ⟨T.erase c, c, P, hTeq, hcD, hCDdisj, hPA, hPdisj, hPD,
      fun L hLA hCL => hPuniq L ⟨hLA, hCL⟩, hfilt_avoid⟩
  have hcond3 : ∀ T ∈ minimalHittingSets A, (T ∩ D).Nonempty →
      ∃ C c P,
        T = insert c C ∧ c ∈ D ∧ Disjoint C D ∧
        P ∈ A ∧ Disjoint C P ∧ P ∩ D = {c} ∧
        (∀ L ∈ A, Disjoint C L → L = P) ∧
        (minimalHittingSets A).filter (fun Q => Disjoint Q D ∧ C ⊆ Q) =
          (P.erase c).image (fun y => insert y C) := by
    intro T hTm hTD
    exact hcond3_aux T (Finset.mem_filter.mpr ⟨hTm, hcond1 T hTm hTD⟩)
  -- Step 4: Clause 2 from G₂ = 0 and S_hit_pairs = H_avoid ×ˢ D
  have hcond2 : ∀ Q ∈ minimalHittingSets A, Disjoint Q D → ∀ c ∈ D,
      (∃! x, x ∈ Q ∧ insert c (Q.erase x) ∈ minimalHittingSets A) ∧
      (∀ x ∈ Q, insert c (Q.erase x) ∈ minimalHittingSets A →
        (∃! P, P ∈ A ∧ Disjoint (Q.erase x) P) ∧
        (∀ P ∈ A, Disjoint (Q.erase x) P → P ∩ D = {c}) ∧
        (∀ M ∈ minimalHittingSets A, M ⊆ insert c Q → M = Q ∨ M = insert c (Q.erase x))) := by
    intro Q hQm hQdisj c hcD
    have hp_mem : (Q, c) ∈ S_hit_pairs A D := by
      rw [hShit_full, Finset.mem_product]
      exact ⟨Finset.mem_filter.mpr ⟨hQm, hQdisj⟩, hcD⟩
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg hg2_nn).mp hg2_0 (Q, c) hp_mem
    have hcard_sub0 : (((recips A D (Q, c)).card - 1 : ℕ) : ℝ) = 0 :=
      (mul_eq_zero.mp hp0).resolve_right (by positivity)
    have hcard_le1 : (recips A D (Q, c)).card ≤ 1 := by
      have hnat : (recips A D (Q, c)).card - 1 = 0 := Nat.cast_eq_zero.mp hcard_sub0
      omega
    obtain ⟨T₀, hT₀hit, hT₀sub⟩ := (Finset.mem_filter.mp hp_mem).2
    have hT₀_props := hit_sub_insert_mem_hit1 hQdisj hcD hT₀hit hT₀sub
    have hT₀_rec : T₀ ∈ recips A D (Q, c) := Finset.mem_filter.mpr ⟨hT₀_props.1, hT₀sub⟩
    have hrec_eq : recips A D (Q, c) = {T₀} := by
      have hle := hcard_le1
      have h1 : (recips A D (Q, c)).card = 1 :=
        le_antisymm hle (Finset.card_pos.mpr ⟨T₀, hT₀_rec⟩)
      exact Finset.card_eq_one.mp h1 |>.imp (fun x hx => hx) |> fun _ => by
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        rw [hu] at hT₀_rec ⊢
        rw [Finset.mem_singleton.mp hT₀_rec]
    have hT₀m : T₀ ∈ minimalHittingSets A := (Finset.mem_filter.mp hT₀hit).1
    have hT₀D_ne : (T₀ ∩ D).Nonempty := (Finset.mem_filter.mp hT₀hit).2
    obtain ⟨C, c₀, P, hT₀eq, hc₀D, hCDdisj, hPA, hPdisj, hPD, hPuniq, hfilt_avoid⟩ :=
      hcond3 T₀ hT₀m hT₀D_ne
    have hc₀eq : c₀ = c := by
      have hc₀T₀ : c₀ ∈ T₀ := hT₀eq ▸ Finset.mem_insert_self c₀ C
      rcases Finset.mem_insert.mp (hT₀sub hc₀T₀) with h | h
      · exact h
      · exact (Finset.disjoint_left.mp hQdisj h hc₀D).elim
    subst hc₀eq
    have hCQ : C ⊆ Q := by
      intro z hzC
      have hzT₀ : z ∈ T₀ := hT₀eq ▸ Finset.mem_insert_of_mem hzC
      rcases Finset.mem_insert.mp (hT₀sub hzT₀) with rfl | hzQ
      · exact (Finset.disjoint_left.mp hCDdisj hzC hc₀D).elim
      · exact hzQ
    have hQ_filt : Q ∈ (minimalHittingSets A).filter (fun Q' => Disjoint Q' D ∧ C ⊆ Q') :=
      Finset.mem_filter.mpr ⟨hQm, hQdisj, hCQ⟩
    rw [hfilt_avoid, Finset.mem_image] at hQ_filt
    obtain ⟨x₀, hx₀, hx₀Q⟩ := hQ_filt
    have hx₀P : x₀ ∈ P := (Finset.mem_erase.mp hx₀).2
    have hx₀C : x₀ ∉ C := Finset.disjoint_right.mp hPdisj hx₀P
    have hx₀_in_Q : x₀ ∈ Q := hx₀Q ▸ Finset.mem_insert_self x₀ C
    have hQ_erase : Q.erase x₀ = C := by
      rw [← hx₀Q, Finset.erase_insert hx₀C]
    have hx₀_hit : insert c₀ (Q.erase x₀) ∈ minimalHittingSets A := by
      rw [hQ_erase, ← hT₀eq]; exact hT₀m
    have hM_in : ∀ M ∈ minimalHittingSets A, M ⊆ insert c₀ Q → M = Q ∨ M = T₀ := by
      intro M hMm hMsub
      by_cases hMD : Disjoint M D
      · left
        have hMQ : M ⊆ Q := by
          intro z hzM
          rcases Finset.mem_insert.mp (hMsub hzM) with rfl | hzQ
          · exact (Finset.disjoint_left.mp hMD hzM hc₀D).elim
          · exact hzQ
        exact (mem_minimalHittingSets.mp hQm).2 M hMQ (mem_minimalHittingSets.mp hMm).1
      · right
        rw [Finset.not_disjoint_iff] at hMD
        obtain ⟨w, hwM, hwD⟩ := hMD
        have hMhit : M ∈ H_hit A D := Finset.mem_filter.mpr ⟨hMm, ⟨w, Finset.mem_inter.mpr ⟨hwM, hwD⟩⟩⟩
        have hMhit1 := (hit_sub_insert_mem_hit1 hQdisj hc₀D hMhit hMsub).1
        have hMrec : M ∈ recips A D (Q, c₀) := Finset.mem_filter.mpr ⟨hMhit1, hMsub⟩
        rw [hrec_eq, Finset.mem_singleton] at hMrec
        exact hMrec
    have hx_uniq : ∀ x ∈ Q, insert c₀ (Q.erase x) ∈ minimalHittingSets A → x = x₀ := by
      intro x hxQ hxm
      have hsub_ins : insert c₀ (Q.erase x) ⊆ insert c₀ Q :=
        Finset.insert_subset_insert c₀ (Finset.erase_subset x Q)
      rcases hM_in (insert c₀ (Q.erase x)) hxm hsub_ins with hEqQ | hEqT₀
      · exfalso
        have hcQ : c₀ ∈ Q := hEqQ ▸ Finset.mem_insert_self c₀ _
        exact Finset.disjoint_left.mp hQdisj hcQ hc₀D
      · have hEq_erase : Q.erase x = Q.erase x₀ := by
          have hc_not1 : c₀ ∉ Q.erase x :=
            fun hc => Finset.disjoint_left.mp hQdisj (Finset.mem_of_mem_erase hc) hc₀D
          have hc_not2 : c₀ ∉ Q.erase x₀ :=
            fun hc => Finset.disjoint_left.mp hQdisj (Finset.mem_of_mem_erase hc) hc₀D
          have h1 := congrArg (fun S => S.erase c₀) hEqT₀
          dsimp only at h1
          rw [Finset.erase_insert hc_not1, hT₀eq, ← hQ_erase,
            Finset.erase_insert hc_not2] at h1
          exact h1
        by_contra hne
        have hx_in : x ∈ Q.erase x₀ := Finset.mem_erase.mpr ⟨hne, hxQ⟩
        rw [← hEq_erase] at hx_in
        exact Finset.notMem_erase x Q hx_in
    refine ⟨⟨x₀, ⟨hx₀_in_Q, hx₀_hit⟩, fun x ⟨hxQ, hxm⟩ => hx_uniq x hxQ hxm⟩, ?_⟩
    intro x hxQ hxm
    have hxx₀ : x = x₀ := hx_uniq x hxQ hxm
    subst hxx₀
    rw [hQ_erase]
    refine ⟨⟨P, ⟨hPA, hPdisj⟩, fun L ⟨hLA, hCL⟩ => hPuniq L hLA hCL⟩,
      fun L hLA hCL => (hPuniq L hLA hCL) ▸ hPD, ?_⟩
    intro M hMm hMsub
    rcases hM_in M hMm hMsub with rfl | hEq
    · exact Or.inl rfl
    · exact Or.inr (by rw [hEq, hT₀eq])
  exact ⟨hcond1, hcond2, hcond3⟩

open Classical in
private lemma eq_of_local_exchange {α : Type} [DecidableEq α]
    {s d : ℕ} (hd : 2 ≤ d) (hds : d ≤ s)
    {A : Finset (Finset α)} (hA : ∀ L ∈ A, L.card = s)
    {D : Finset α} (hD : D.card = d)
    (hloc : LocalExchangeProperty A D) :
    weight s (insert D A) = ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) * weight s A := by
  obtain ⟨hcond1, hcond2, hcond3⟩ := hloc
  have hs1 : 1 ≤ s := by omega
  have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hsdne : ((s + d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : s + d - 1 ≠ 0)
  have hgap := gap_identity (by omega : 1 ≤ d) hds A hD
  -- 1. V_new = 0 because every (Q, c) ∈ H_avoid × D has T ∈ H_hit inside insert c Q
  have hV0 : V_new s A D = 0 := by
    have hHnew_empty : H_new A D = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T' hT'
      rw [mem_H_new_iff] at hT'
      obtain ⟨Q, hQa, c, hcD, _, hno⟩ := hT'
      have hQa' := Finset.mem_filter.mp hQa
      obtain ⟨⟨x, ⟨hxQ, hxm⟩, _⟩, _⟩ := hcond2 Q hQa'.1 hQa'.2 c hcD
      have hxhit : insert c (Q.erase x) ∈ H_hit A D :=
        Finset.mem_filter.mpr ⟨hxm, ⟨c, Finset.mem_inter.mpr ⟨Finset.mem_insert_self c _, hcD⟩⟩⟩
      exact hno _ hxhit (Finset.insert_subset_insert c (Finset.erase_subset x Q))
    simp [V_new, hHnew_empty]
  -- 2. H_hit \ H_hit1 = ∅ by hcond1
  have hhit_diff0 : H_hit A D \ H_hit1 A D = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro T hT
    rw [Finset.mem_sdiff, H_hit, H_hit1, Finset.mem_filter, Finset.mem_filter] at hT
    exact hT.2 ⟨hT.1.1, hcond1 T hT.1.1 hT.1.2⟩
  -- 3. For every (Q, c) ∈ S_hit_pairs, (recips A D (Q, c)).card = 1 by hcond2
  have hg2_0 : ∑ p ∈ S_hit_pairs A D,
      (((recips A D p).card - 1 : ℕ) : ℝ) * ((s : ℝ) ^ (p.1.card + 1))⁻¹ = 0 := by
    refine Finset.sum_eq_zero fun ⟨Q, c⟩ hp => ?_
    have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hQa' := Finset.mem_filter.mp hp_prod.1
    obtain ⟨⟨x, ⟨hxQ, hxm⟩, _⟩, hrest⟩ := hcond2 Q hQa'.1 hQa'.2 c hp_prod.2
    obtain ⟨_, _, hM_in⟩ := hrest x hxQ hxm
    have hrec_sub : recips A D (Q, c) ⊆ {insert c (Q.erase x)} := by
      intro M hM
      rw [Finset.mem_singleton]
      have hM' := Finset.mem_filter.mp hM
      have hMm := (Finset.mem_filter.mp hM'.1).1
      rcases hM_in M hMm hM'.2 with hEqQ | hEq
      · exfalso
        have hM1 := (Finset.mem_filter.mp hM'.1).2
        have hMne : (M ∩ D).Nonempty := Finset.card_pos.mp (by rw [hM1]; omega)
        rw [hEqQ] at hMne
        exact Finset.disjoint_iff_inter_eq_empty.mp hQa'.2 ▸ hMne |> Finset.Nonempty.ne_empty |> (· rfl)
      · exact hEq
    have hcard_le1 : (recips A D (Q, c)).card ≤ 1 := by
      calc
        (recips A D (Q, c)).card ≤ ({insert c (Q.erase x)} : Finset (Finset α)).card :=
          Finset.card_le_card hrec_sub
        _ = 1 := Finset.card_singleton _
    have hsub0 : (recips A D (Q, c)).card - 1 = 0 := by omega
    simp [hsub0]
  -- 4. For every T ∈ H_hit1, T \ D = C has extWeight s A C = ((s : ℝ)^C.card)⁻¹ and otherExts = ∅
  have hg3_0 : ∑ T ∈ H_hit1 A D, (s : ℝ)⁻¹ * (((s : ℝ) ^ (T \ D).card)⁻¹ - extWeight s A (T \ D) +
      ∑ M ∈ otherExts A D T, ((s : ℝ) ^ M.card)⁻¹) = 0 := by
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTm := (Finset.mem_filter.mp hT).1
    have hTDne : (T ∩ D).Nonempty := (Finset.mem_filter.mp (H_hit1_subset_H_hit A D hT)).2
    obtain ⟨C, c, P, hTeq, hcD, hCDdisj, hPA, hPdisj, hPD, hPuniq, hfilt_avoid⟩ :=
      hcond3 T hTm hTDne
    have hTsdiff : T \ D = C := by
      rw [hTeq, Finset.insert_sdiff_of_mem _ hcD, Finset.sdiff_eq_self_of_disjoint hCDdisj]
    have hC_in_T : C ⊆ T := hTeq ▸ Finset.subset_insert c C
    have hcnotC : c ∉ C := Finset.disjoint_right.mp hCDdisj hcD
    have hTcard : T.card = C.card + 1 := by rw [hTeq, Finset.card_insert_of_notMem hcnotC]
    -- Every M ∈ minimalHittingSets A with C ⊆ M is either T or in H_avoid(C)
    have hfilt_all : (minimalHittingSets A).filter (fun M => C ⊆ M) =
        insert T ((P.erase c).image (fun y => insert y C)) := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hMm, hCM⟩
        by_cases hMD : Disjoint M D
        · right
          rw [← hfilt_avoid, Finset.mem_filter]
          exact ⟨hMm, hMD, hCM⟩
        · left
          rw [Finset.not_disjoint_iff] at hMD
          obtain ⟨w, hwM, hwD⟩ := hMD
          obtain ⟨y, hy⟩ := (mem_minimalHittingSets.mp hMm).1.2 P hPA
          rw [Finset.mem_inter] at hy
          by_cases hyc : y = c
          · have hTM : T ⊆ M := hTeq ▸ Finset.insert_subset_iff.mpr ⟨hyc ▸ hy.1, hCM⟩
            exact ((mem_minimalHittingSets.mp hMm).2 T hTM (mem_minimalHittingSets.mp hTm).1).symm
          · exfalso
            have hy_mem_avoid : insert y C ∈ (minimalHittingSets A).filter (fun Q => Disjoint Q D ∧ C ⊆ Q) := by
              rw [hfilt_avoid, Finset.mem_image]
              exact ⟨y, Finset.mem_erase.mpr ⟨hyc, hy.2⟩, rfl⟩
            have hy_mem : insert y C ∈ minimalHittingSets A := (Finset.mem_filter.mp hy_mem_avoid).1
            have hy_sub : insert y C ⊆ M := Finset.insert_subset_iff.mpr ⟨hy.1, hCM⟩
            have hEq := (mem_minimalHittingSets.mp hMm).2 (insert y C) hy_sub (mem_minimalHittingSets.mp hy_mem).1
            have hy_disj := (Finset.mem_filter.mp hy_mem_avoid).2.1
            exact Finset.disjoint_left.mp hy_disj (hEq ▸ hwM) hwD
      · rintro (rfl | hMimg)
        · exact ⟨hTm, hC_in_T⟩
        · have hM' := Finset.mem_filter.mp (hfilt_avoid ▸ hMimg)
          exact ⟨hM'.1, hM'.2.2⟩
    have hTnot_img : T ∉ (P.erase c).image (fun y => insert y C) := by
      intro hTimg
      have hTavoid := (Finset.mem_filter.mp (hfilt_avoid ▸ hTimg)).2.1
      exact Finset.disjoint_left.mp hTavoid (hTeq ▸ Finset.mem_insert_self c C) hcD
    have hother_empty : otherExts A D T = ∅ := by
      have havoid_C : (H_avoid A D).filter (fun Q => C ⊆ Q) =
          (P.erase c).image (fun y => insert y C) := by
        rw [H_avoid, Finset.filter_filter]
        exact hfilt_avoid
      rw [otherExts, hTsdiff, hfilt_all, Finset.erase_insert hTnot_img, havoid_C, Finset.sdiff_self]
    have hext_eq : extWeight s A (T \ D) = ((s : ℝ) ^ (T \ D).card)⁻¹ := by
      rw [extWeight, hTsdiff, hfilt_all, Finset.sum_insert hTnot_img]
      have hinj_img : Set.InjOn (fun y => insert y C) (P.erase c : Set α) := by
        intro y₁ hy₁ y₂ hy₂ hEq
        have hy₁C : y₁ ∉ C := Finset.disjoint_right.mp hPdisj (Finset.mem_erase.mp hy₁).2
        have hy₂C : y₂ ∉ C := Finset.disjoint_right.mp hPdisj (Finset.mem_erase.mp hy₂).2
        have hy₁in : y₁ ∈ insert y₂ C := by
          have : y₁ ∈ insert y₁ C := Finset.mem_insert_self y₁ C
          dsimp only at hEq
          rwa [hEq] at this
        rcases Finset.mem_insert.mp hy₁in with rfl | hy₁C'
        · rfl
        · exact (hy₁C hy₁C').elim
      rw [Finset.sum_image hinj_img]
      have hcard_sum : ∑ y ∈ P.erase c, ((s : ℝ) ^ (insert y C).card)⁻¹ =
          ∑ _y ∈ P.erase c, ((s : ℝ) ^ (C.card + 1))⁻¹ := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyC : y ∉ C := Finset.disjoint_right.mp hPdisj (Finset.mem_erase.mp hy).2
        rw [Finset.card_insert_of_notMem hyC]
      have hcP : c ∈ P := by
        have : c ∈ P ∩ D := hPD.symm ▸ Finset.mem_singleton_self c
        exact (Finset.mem_inter.mp this).1
      have hPerase_card : (P.erase c).card = s - 1 := by
        rw [Finset.card_erase_of_mem hcP, hA P hPA]
      rw [hcard_sum, Finset.sum_const, hPerase_card, nsmul_eq_mul, hTcard]
      have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub hs1, Nat.cast_one]
      rw [hcast, pow_succ]
      field_simp [hspos.ne']
      ring
    rw [hext_eq, hother_empty, Finset.sum_empty, sub_self, add_zero, mul_zero]
  have hzero : ((s + d - 1 : ℕ) : ℝ) / (s : ℝ) * weight s (insert D A) -
      ((d : ℝ) / (s : ℝ)) * weight s A = 0 := by
    rw [hgap, hV0, hhit_diff0, Finset.sum_empty, hg2_0, hg3_0]
    ring
  have hclear : ((s + d - 1 : ℕ) : ℝ) * weight s (insert D A) = (d : ℝ) * weight s A := by
    have hmul := congrArg (· * (s : ℝ)) hzero
    dsimp only at hmul
    field_simp [hspos.ne'] at hmul
    linarith
  field_simp [hsdne]
  linarith

theorem equality_iff_local_exchange {α : Type} [DecidableEq α]
    (s d : ℕ) (hd : 2 ≤ d) (hds : d ≤ s)
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s)
    (D : Finset α) (hD : D.card = d) (_hpos : 0 < weight s A) :
    weight s (insert D A) = ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) * weight s A ↔
      LocalExchangeProperty A D :=
  ⟨local_exchange_of_eq hd hds hA hD, eq_of_local_exchange hd hds hA hD⟩

open Classical in
theorem equality_implies_card_balance {α : Type} [DecidableEq α]
    (s d : ℕ) (hd : 2 ≤ d) (hds : d ≤ s)
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s)
    (D : Finset α) (hD : D.card = d) (_hpos : 0 < weight s A)
    (heq : weight s (insert D A) = ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) * weight s A) :
    ∀ k : ℕ, d * avoidingCount A D k = (s - 1) * hittingCount A D k := by
  obtain ⟨_, hcond2, hcond3⟩ := local_exchange_of_eq hd hds hA hD heq
  intro k
  set Bk := (minimalHittingSets A).filter (fun Q => Disjoint Q D ∧ Q.card = k)
  set Hk := (minimalHittingSets A).filter (fun T => (T ∩ D).Nonempty ∧ T.card = k)
  change d * Bk.card = (s - 1) * Hk.card
  set Edges := ((Bk ×ˢ D) ×ˢ Hk).filter (fun p => p.2 ⊆ insert p.1.2 p.1.1)
  have hE1 : Edges.card = d * Bk.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
    · have hfib1 : ∀ qc ∈ Bk ×ˢ D, (Edges.filter (fun p => p.1 = qc)).card = 1 := by
        rintro ⟨Q, c⟩ hqc
        rw [Finset.mem_product] at hqc
        have hQ' := Finset.mem_filter.mp hqc.1
        have hQm := hQ'.1
        have hQdisj := hQ'.2.1
        have hQk := hQ'.2.2
        obtain ⟨⟨x, ⟨hxQ, hxm⟩, _⟩, hrest⟩ := hcond2 Q hQm hQdisj c hqc.2
        obtain ⟨_, _, hM_in⟩ := hrest x hxQ hxm
        let T := insert c (Q.erase x)
        have hc_not : c ∉ Q.erase x :=
          fun hc => Finset.disjoint_left.mp hQdisj (Finset.mem_of_mem_erase hc) hqc.2
        have hTcard : T.card = k := by
          dsimp only [T]
          rw [Finset.card_insert_of_notMem hc_not, Finset.card_erase_of_mem hxQ, hQk]
          have hQpos : 1 ≤ k := hQk ▸ Finset.card_pos.mpr ⟨x, hxQ⟩
          omega
        have hTHk : T ∈ Hk := Finset.mem_filter.mpr
          ⟨hxm, ⟨c, Finset.mem_inter.mpr ⟨Finset.mem_insert_self c _, hqc.2⟩⟩, hTcard⟩
        have hTsub : T ⊆ insert c Q := Finset.insert_subset_insert c (Finset.erase_subset x Q)
        have hsingleton : Edges.filter (fun p => p.1 = (Q, c)) = {((Q, c), T)} := by
          ext ⟨⟨Q', c'⟩, T'⟩
          simp only [Edges, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.ext_iff]
          constructor
          · rintro ⟨⟨⟨_, hT'Hk⟩, hT'sub⟩, ⟨rfl, rfl⟩⟩
            have hT'm := (Finset.mem_filter.mp hT'Hk).1
            have hT'ne := (Finset.mem_filter.mp hT'Hk).2.1
            rcases hM_in T' hT'm hT'sub with hEqQ | hEq
            · exfalso
              rw [hEqQ] at hT'ne
              exact Finset.disjoint_iff_inter_eq_empty.mp hQdisj ▸ hT'ne |> Finset.Nonempty.ne_empty |> (· rfl)
            · exact ⟨⟨rfl, rfl⟩, hEq⟩
          · rintro ⟨⟨rfl, rfl⟩, rfl⟩
            exact ⟨⟨⟨hqc, hTHk⟩, hTsub⟩, rfl, rfl⟩
        rw [hsingleton, Finset.card_singleton]
      rw [Finset.sum_congr rfl hfib1, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_product, hD, mul_comm]
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hE2 : Edges.card = (s - 1) * Hk.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd)]
    · have hfib2 : ∀ T ∈ Hk, (Edges.filter (fun p => p.2 = T)).card = s - 1 := by
        intro T hT
        have hT' := Finset.mem_filter.mp hT
        have hTm := hT'.1
        have hTDne := hT'.2.1
        have hTk := hT'.2.2
        obtain ⟨C, c, P, hTeq, hcD, hCDdisj, hPA, hPdisj, hPD, _, hfilt_avoid⟩ :=
          hcond3 T hTm hTDne
        have hcnotC : c ∉ C := Finset.disjoint_right.mp hCDdisj hcD
        have hTk_eq : C.card + 1 = k := by
          rw [← hTk, hTeq, Finset.card_insert_of_notMem hcnotC]
        have hmap : Edges.filter (fun p => p.2 = T) =
            (P.erase c).image (fun y => ((insert y C, c), T)) := by
          ext ⟨⟨Q, c'⟩, T'⟩
          simp only [Edges, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.ext_iff]
          constructor
          · rintro ⟨⟨⟨⟨hQBk, hc'D⟩, _⟩, hTsub⟩, hT'eq⟩
            rw [hT'eq] at hTsub
            have hQ' := Finset.mem_filter.mp hQBk
            have hQm := hQ'.1
            have hQdisj := hQ'.2.1
            have hc'eq : c' = c := by
              have hcT : c ∈ T := hTeq ▸ Finset.mem_insert_self c C
              rcases Finset.mem_insert.mp (hTsub hcT) with h | h
              · exact h.symm
              · exact (Finset.disjoint_left.mp hQdisj h hcD).elim
            rw [hc'eq] at hTsub
            have hCQ : C ⊆ Q := by
              intro z hzC
              have hzT : z ∈ T := hTeq ▸ Finset.mem_insert_of_mem hzC
              rcases Finset.mem_insert.mp (hTsub hzT) with rfl | hzQ
              · exact (Finset.disjoint_left.mp hCDdisj hzC hcD).elim
              · exact hzQ
            have hQfilt : Q ∈ (minimalHittingSets A).filter (fun Q' => Disjoint Q' D ∧ C ⊆ Q') :=
              Finset.mem_filter.mpr ⟨hQm, hQdisj, hCQ⟩
            rw [hfilt_avoid, Finset.mem_image] at hQfilt
            obtain ⟨y, hy, hyQ⟩ := hQfilt
            exact ⟨y, hy, ⟨hyQ, hc'eq.symm⟩, hT'eq.symm⟩
          · rintro ⟨y, hy, ⟨hyQ, hc'eq⟩, hT'eq⟩
            rw [← hyQ, ← hc'eq, ← hT'eq]
            have hyP := (Finset.mem_erase.mp hy).2
            have hyC : y ∉ C := Finset.disjoint_right.mp hPdisj hyP
            have hQfilt : insert y C ∈ (minimalHittingSets A).filter (fun Q' => Disjoint Q' D ∧ C ⊆ Q') := by
              rw [hfilt_avoid, Finset.mem_image]
              exact ⟨y, hy, rfl⟩
            have hQ' := Finset.mem_filter.mp hQfilt
            have hQcard : (insert y C).card = k := by
              rw [Finset.card_insert_of_notMem hyC, hTk_eq]
            have hQBk : insert y C ∈ Bk := Finset.mem_filter.mpr ⟨hQ'.1, hQ'.2.1, hQcard⟩
            have hTsub : T ⊆ insert c (insert y C) := by
              rw [hTeq]
              exact Finset.insert_subset_insert c (Finset.subset_insert y C)
            exact ⟨⟨⟨⟨hQBk, hcD⟩, hT⟩, hTsub⟩, rfl⟩
        rw [hmap, Finset.card_image_of_injOn]
        · have hcP : c ∈ P := by
            have : c ∈ P ∩ D := hPD.symm ▸ Finset.mem_singleton_self c
            exact (Finset.mem_inter.mp this).1
          rw [Finset.card_erase_of_mem hcP, hA P hPA]
        · intro y₁ hy₁ y₂ hy₂ hEq
          have hy₁C : y₁ ∉ C := Finset.disjoint_right.mp hPdisj (Finset.mem_erase.mp hy₁).2
          have hQeq : insert y₁ C = insert y₂ C := (Prod.ext_iff.mp ((Prod.ext_iff.mp hEq).1)).1
          have hy₁in : y₁ ∈ insert y₂ C := hQeq ▸ Finset.mem_insert_self y₁ C
          rcases Finset.mem_insert.mp hy₁in with rfl | hmem
          · rfl
          · exact (hy₁C hmem).elim
      rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  exact hE1.symm.trans hE2

end ExtremizerRigidity

