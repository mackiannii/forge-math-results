module

public import Lemma79
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Minimum-Palette Lower Bound and Steiner-Partition Necessity

Proves:
- `minimum_palette_lower_bound` (Theorem 2): Under equality in Lemma 7.9 (`2 ≤ d ≤ s`),
  `(colorSet A \ D).card ≥ s + d - 2`.
- `minimum_palette_equality_forces_steiner_partition`: When `(colorSet A \ D).card = s + d - 2`,
  equality in Lemma 7.9 forces `d = s` and `HasSteinerPartition (colorSet A \ D) s`.
- `attains_equality_imp_steiner_partition`: Necessity direction of Theorem 3 on `E : Finset α`.
-/

@[expose] public section

namespace ExtremizerRigidity

open Classical in
lemma exists_avoiding_of_eq {α : Type} [DecidableEq α]
    {s d : ℕ} (hd : 2 ≤ d) (hds : d ≤ s)
    {A : Finset (Finset α)}
    {D : Finset α} (_hD : D.card = d) (hpos : 0 < weight s A)
    (heq : weight s (insert D A) = ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) * weight s A) :
    (H_avoid A D).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hW0 : W_avoid s A D = 0 := by simp [W_avoid, hemp]
  have hHnew : H_new A D = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro T' hT'
    rw [mem_H_new_iff] at hT'
    obtain ⟨Q, hQ, _⟩ := hT'
    rw [hemp] at hQ
    exact Finset.notMem_empty Q hQ
  have hV0 : V_new s A D = 0 := by simp [V_new, hHnew]
  have hW_eq : weight s (insert D A) = weight s A := by
    rw [weight_adjoin_eq, weight_eq_avoid_add_hit, hW0, hV0, zero_add, add_zero]
  rw [hW_eq] at heq
  have hlt : ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) < 1 := by
    have hpos_sd : (0 : ℝ) < ((s + d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s + d - 1)
    rw [div_lt_one hpos_sd]
    exact_mod_cast (by omega : d < s + d - 1)
  linarith [mul_lt_of_lt_one_left hpos hlt]

open Classical in
private lemma avoiding_pivot_bounds {α : Type} [DecidableEq α]
    {s d : ℕ} (hd : 2 ≤ d) (hds : d ≤ s)
    {A : Finset (Finset α)} (hA : ∀ L ∈ A, L.card = s)
    {D : Finset α} (hD : D.card = d)
    (hloc : LocalExchangeProperty A D)
    {Q : Finset α} (hQa : Q ∈ H_avoid A D) :
    Q ⊆ colorSet A \ D ∧ d ≤ Q.card ∧ s - 2 ≤ ((colorSet A \ D) \ Q).card := by
  obtain ⟨_, hcond2, _⟩ := hloc
  have hQa' := Finset.mem_filter.mp hQa
  have hQm := hQa'.1
  have hQdisj := hQa'.2
  have hQE : Q ⊆ colorSet A \ D :=
    Finset.subset_sdiff.mpr ⟨(mem_minimalHittingSets.mp hQm).1.1, hQdisj⟩
  let pivot : α → α := fun c =>
    if hc : c ∈ D then Classical.choose (hcond2 Q hQm hQdisj c hc).1 else c
  have hpivot_spec : ∀ c ∈ D,
      pivot c ∈ Q ∧ insert c (Q.erase (pivot c)) ∈ minimalHittingSets A := by
    intro c hcD
    have h := (Classical.choose_spec (hcond2 Q hQm hQdisj c hcD).1).1
    simpa [pivot, hcD] using h
  have hpivot_inj : Set.InjOn pivot (D : Set α) := by
    intro c₁ hc₁ c₂ hc₂ hEq
    have h₁ := hpivot_spec c₁ hc₁
    have h₂ := hpivot_spec c₂ hc₂
    obtain ⟨⟨P₁, ⟨hP₁A, hP₁disj⟩, _⟩, hP₁D, _⟩ :=
      (hcond2 Q hQm hQdisj c₁ hc₁).2 (pivot c₁) h₁.1 h₁.2
    obtain ⟨_, hP₂D, _⟩ :=
      (hcond2 Q hQm hQdisj c₂ hc₂).2 (pivot c₂) h₂.1 h₂.2
    have hP₂_missed : Disjoint (Q.erase (pivot c₂)) P₁ := by rw [← hEq]; exact hP₁disj
    -- Wait: P₁ is missed by Q.erase (pivot c₁) = Q.erase (pivot c₂), and hP₂D applies to ANY P missed by Q.erase (pivot c₂)!
    have hc₁eq : P₁ ∩ D = {c₂} := hP₂D P₁ hP₁A hP₂_missed
    rw [hP₁D P₁ hP₁A hP₁disj] at hc₁eq
    exact Finset.mem_singleton.mp (hc₁eq ▸ Finset.mem_singleton_self c₁)
  have hd_le_Q : d ≤ Q.card := by
    rw [← hD]
    exact Finset.card_le_card_of_injOn pivot (fun c hc => (hpivot_spec c hc).1) hpivot_inj
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c₀, hc₀D⟩ := hDne
  have hc₀_piv := hpivot_spec c₀ hc₀D
  set x₀ := pivot c₀
  obtain ⟨⟨P, ⟨hPA, hPdisj⟩, _⟩, hPD, _⟩ :=
    (hcond2 Q hQm hQdisj c₀ hc₀D).2 x₀ hc₀_piv.1 hc₀_piv.2
  have hPD_eq : P ∩ D = {c₀} := hPD P hPA hPdisj
  have hc₀P : c₀ ∈ P := (Finset.mem_inter.mp (hPD_eq.symm ▸ Finset.mem_singleton_self c₀)).1
  have hx₀P : x₀ ∈ P := by
    obtain ⟨w, hw⟩ := (mem_minimalHittingSets.mp hQm).1.2 P hPA
    rw [Finset.mem_inter] at hw
    by_cases hwx : w = x₀
    · exact hwx ▸ hw.2
    · exfalso; exact Finset.disjoint_left.mp hPdisj (Finset.mem_erase.mpr ⟨hwx, hw.1⟩) hw.2
  have hc₀x₀ : c₀ ≠ x₀ := fun h => Finset.disjoint_left.mp hQdisj (h ▸ hc₀_piv.1) hc₀D
  have hsub_EQ : (P.erase c₀).erase x₀ ⊆ (colorSet A \ D) \ Q := by
    intro z hz
    have hzx : z ≠ x₀ := (Finset.mem_erase.mp hz).1
    have hz1 := Finset.mem_erase.mp (Finset.mem_erase.mp hz).2
    have hzc : z ≠ c₀ := hz1.1
    have hzP : z ∈ P := hz1.2
    have hzU : z ∈ colorSet A := subset_colorSet_of_mem hPA hzP
    have hzD : z ∉ D := fun hzD => hzc (Finset.mem_singleton.mp (hPD_eq ▸ Finset.mem_inter.mpr ⟨hzP, hzD⟩))
    have hzQ : z ∉ Q := fun hzQ =>
      Finset.disjoint_left.mp hPdisj (Finset.mem_erase.mpr ⟨hzx, hzQ⟩) hzP
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzU, hzD⟩, hzQ⟩
  have hcard_rem : ((P.erase c₀).erase x₀).card = s - 2 := by
    have hx₀_er : x₀ ∈ P.erase c₀ := Finset.mem_erase.mpr ⟨hc₀x₀.symm, hx₀P⟩
    rw [Finset.card_erase_of_mem hx₀_er, Finset.card_erase_of_mem hc₀P, hA P hPA]
    omega
  have hs_le_EQ : s - 2 ≤ ((colorSet A \ D) \ Q).card := by
    rw [← hcard_rem]
    exact Finset.card_le_card hsub_EQ
  exact ⟨hQE, hd_le_Q, hs_le_EQ⟩

theorem minimum_palette_lower_bound {α : Type} [DecidableEq α]
    (s d : ℕ) (hd : 2 ≤ d) (hds : d ≤ s)
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s)
    (D : Finset α) (hD : D.card = d) (hpos : 0 < weight s A)
    (heq : weight s (insert D A) = ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) * weight s A) :
    s + d - 2 ≤ (colorSet A \ D).card := by
  have hloc := (equality_iff_local_exchange s d hd hds A hA D hD hpos).mp heq
  obtain ⟨Q, hQa⟩ := exists_avoiding_of_eq hd hds hD hpos heq
  obtain ⟨hQE, hdQ, hsEQ⟩ := avoiding_pivot_bounds hd hds hA hD hloc hQa
  have hsplit : (colorSet A \ D).card = Q.card + ((colorSet A \ D) \ Q).card := by
    rw [← Finset.card_sdiff_add_card_eq_card hQE, add_comm]
  omega

open Classical in
private lemma johnson_connected {α : Type} [DecidableEq α]
    {E : Finset α} {d : ℕ} {S : Finset (Finset α)}
    (hSE : S ⊆ E.powersetCard d) (hSne : S.Nonempty)
    (hswap : ∀ Q ∈ S, ∀ x ∈ Q, ∀ y ∈ E \ Q, insert y (Q.erase x) ∈ S) :
    S = E.powersetCard d := by
  refine Finset.Subset.antisymm hSE ?_
  intro Q' hQ'
  have hQ'E := (Finset.mem_powersetCard.mp hQ').1
  have hQ'c := (Finset.mem_powersetCard.mp hQ').2
  obtain ⟨Q₀, hQ₀⟩ := hSne
  suffices h : ∀ n : ℕ, ∀ Q ∈ S, (Q' \ Q).card = n → Q' ∈ S by
    exact h (Q' \ Q₀).card Q₀ hQ₀ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q hQ hcard
    have hQE := (Finset.mem_powersetCard.mp (hSE hQ)).1
    have hQc := (Finset.mem_powersetCard.mp (hSE hQ)).2
    by_cases hn : n = 0
    · subst hn
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
      have hEq : Q' = Q := Finset.eq_of_subset_of_card_le hcard (by rw [hQc, hQ'c])
      exact hEq ▸ hQ
    · have hne : (Q' \ Q).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hy⟩ := hne
      have hyQ' : y ∈ Q' := (Finset.mem_sdiff.mp hy).1
      have hyQ : y ∉ Q := (Finset.mem_sdiff.mp hy).2
      have hnotSub : ¬ Q ⊆ Q' := fun hsub => by
        have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hQ'c, hQc])
        exact hyQ (hEq ▸ hyQ')
      obtain ⟨x, hxQ, hxQ'⟩ := Finset.not_subset.mp hnotSub
      have hyEQ : y ∈ E \ Q := Finset.mem_sdiff.mpr ⟨hQ'E hyQ', hyQ⟩
      have hQ₁ : insert y (Q.erase x) ∈ S := hswap Q hQ x hxQ y hyEQ
      have hsdiff : Q' \ insert y (Q.erase x) = (Q' \ Q).erase y := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hzQ', hzn⟩
          refine ⟨fun hzy => hzn (Or.inl hzy), hzQ', fun hzQ => hzn (Or.inr ⟨?_, hzQ⟩)⟩
          rintro rfl
          exact hxQ' hzQ'
        · rintro ⟨hzy, hzQ', hzQ⟩
          exact ⟨hzQ', fun h => h.elim hzy (fun h2 => hzQ h2.2)⟩
      have hlt : (Q' \ insert y (Q.erase x)).card < n := by
        rw [hsdiff, ← hcard]
        exact Finset.card_erase_lt_of_mem hy
      exact ih _ hlt _ hQ₁ rfl

open Classical in
theorem minimum_palette_equality_forces_steiner_partition {α : Type} [DecidableEq α]
    {s d : ℕ} (hd : 2 ≤ d) (hds : d ≤ s)
    {A : Finset (Finset α)} (hA : ∀ L ∈ A, L.card = s)
    {D : Finset α} (hD : D.card = d) (hpos : 0 < weight s A)
    (hEcard : (colorSet A \ D).card = s + d - 2)
    (heq : weight s (insert D A) = ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) * weight s A) :
    d = s ∧ HasSteinerPartition (colorSet A \ D) s := by
  set E := colorSet A \ D
  have hloc := (equality_iff_local_exchange s d hd hds A hA D hD hpos).mp heq
  have ⟨hcond1, hcond2, hcond3⟩ := hloc
  -- 1. Every Q ∈ H_avoid has Q.card = d and (E \ Q).card = s - 2, and H_avoid = E.powersetCard d
  have hQ_exact : ∀ Q ∈ H_avoid A D, Q ∈ E.powersetCard d ∧ (E \ Q).card = s - 2 := by
    intro Q hQa
    obtain ⟨hQE, hdQ, hsEQ⟩ := avoiding_pivot_bounds hd hds hA hD hloc hQa
    have hsplit : E.card = Q.card + (E \ Q).card := by
      rw [← Finset.card_sdiff_add_card_eq_card hQE, add_comm]
    change s - 2 ≤ (E \ Q).card at hsEQ
    have hQc : Q.card = d := by omega
    have hEQc : (E \ Q).card = s - 2 := by omega
    exact ⟨Finset.mem_powersetCard.mpr ⟨hQE, hQc⟩, hEQc⟩
  have hswap : ∀ Q ∈ H_avoid A D, ∀ x ∈ Q, ∀ y ∈ E \ Q,
      insert y (Q.erase x) ∈ H_avoid A D := by
    intro Q hQa x hxQ y hyEQ
    have hQa' := Finset.mem_filter.mp hQa
    have hQm := hQa'.1
    have hQdisj := hQa'.2
    have ⟨hQpow, hEQc⟩ := hQ_exact Q hQa
    have hQc : Q.card = d := (Finset.mem_powersetCard.mp hQpow).2
    -- Show pivot map D → Q is surjective onto Q since |D| = d = |Q|
    let pivot : α → α := fun c =>
      if hc : c ∈ D then Classical.choose (hcond2 Q hQm hQdisj c hc).1 else c
    have hpivot_spec : ∀ c ∈ D,
        pivot c ∈ Q ∧ insert c (Q.erase (pivot c)) ∈ minimalHittingSets A := by
      intro c hcD
      simpa [pivot, hcD] using (Classical.choose_spec (hcond2 Q hQm hQdisj c hcD).1).1
    have hpivot_inj : Set.InjOn pivot (D : Set α) := by
      intro c₁ hc₁ c₂ hc₂ hEq
      have h₁ := hpivot_spec c₁ hc₁
      have h₂ := hpivot_spec c₂ hc₂
      obtain ⟨⟨P₁, ⟨hP₁A, hP₁disj⟩, _⟩, hP₁D, _⟩ :=
        (hcond2 Q hQm hQdisj c₁ hc₁).2 (pivot c₁) h₁.1 h₁.2
      obtain ⟨_, hP₂D, _⟩ :=
        (hcond2 Q hQm hQdisj c₂ hc₂).2 (pivot c₂) h₂.1 h₂.2
      have hEq_missed : P₁ ∩ D = {c₂} := hP₂D P₁ hP₁A (hEq ▸ hP₁disj)
      rw [hP₁D P₁ hP₁A hP₁disj] at hEq_missed
      exact Finset.mem_singleton.mp (hEq_missed ▸ Finset.mem_singleton_self c₁)
    have himg_eq : D.image pivot = Q := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw
        obtain ⟨c, hcD, rfl⟩ := Finset.mem_image.mp hw
        exact (hpivot_spec c hcD).1
      · rw [Finset.card_image_of_injOn hpivot_inj, hD, hQc]
    have hx_img : x ∈ D.image pivot := himg_eq ▸ hxQ
    obtain ⟨c, hcD, hxc⟩ := Finset.mem_image.mp hx_img
    have hcpiv := hpivot_spec c hcD
    rw [hxc] at hcpiv
    obtain ⟨⟨P, ⟨hPA, hPdisj⟩, hPuniq⟩, hPD, _⟩ :=
      (hcond2 Q hQm hQdisj c hcD).2 x hxQ hcpiv.2
    have hPD_eq : P ∩ D = {c} := hPD P hPA hPdisj
    have hcP : c ∈ P := (Finset.mem_inter.mp (hPD_eq.symm ▸ Finset.mem_singleton_self c)).1
    have hxP : x ∈ P := by
      obtain ⟨w, hw⟩ := (mem_minimalHittingSets.mp hQm).1.2 P hPA
      rw [Finset.mem_inter] at hw
      by_cases hwx : w = x
      · exact hwx ▸ hw.2
      · exfalso; exact Finset.disjoint_left.mp hPdisj (Finset.mem_erase.mpr ⟨hwx, hw.1⟩) hw.2
    have hcx : c ≠ x := fun h => Finset.disjoint_left.mp hQdisj (h ▸ hxQ) hcD
    have hsub_EQ : (P.erase c).erase x ⊆ E \ Q := by
      intro z hz
      have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
      have hz1 := Finset.mem_erase.mp (Finset.mem_erase.mp hz).2
      have hzc : z ≠ c := hz1.1
      have hzP : z ∈ P := hz1.2
      have hzU : z ∈ colorSet A := subset_colorSet_of_mem hPA hzP
      have hzD : z ∉ D := fun hzD => hzc (Finset.mem_singleton.mp (hPD_eq ▸ Finset.mem_inter.mpr ⟨hzP, hzD⟩))
      have hzQ : z ∉ Q := fun hzQ =>
        Finset.disjoint_left.mp hPdisj (Finset.mem_erase.mpr ⟨hzx, hzQ⟩) hzP
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzU, hzD⟩, hzQ⟩
    have hcard_rem : ((P.erase c).erase x).card = s - 2 := by
      have hx_er : x ∈ P.erase c := Finset.mem_erase.mpr ⟨hcx.symm, hxP⟩
      rw [Finset.card_erase_of_mem hx_er, Finset.card_erase_of_mem hcP, hA P hPA]
      omega
    have hEQ_eq : (P.erase c).erase x = E \ Q :=
      Finset.eq_of_subset_of_card_le hsub_EQ (by rw [hEQc, hcard_rem])
    have hyP_er : y ∈ P.erase c := Finset.erase_subset x _ (hEQ_eq ▸ hyEQ)
    -- Apply clause 3 to T = insert c (Q.erase x)
    have hTm : insert c (Q.erase x) ∈ minimalHittingSets A := hcpiv.2
    have hTDne : (insert c (Q.erase x) ∩ D).Nonempty :=
      ⟨c, Finset.mem_inter.mpr ⟨Finset.mem_insert_self c _, hcD⟩⟩
    obtain ⟨C', c', P', hTeq, hc'D, hC'D, hP'A, hP'disj, _, _, hfilt_avoid⟩ :=
      hcond3 (insert c (Q.erase x)) hTm hTDne
    have hceqc' : c' = c := by
      have hc'in : c' ∈ insert c (Q.erase x) := hTeq ▸ Finset.mem_insert_self c' C'
      rcases Finset.mem_insert.mp hc'in with h | h
      · exact h
      · exact (Finset.disjoint_left.mp hQdisj (Finset.mem_of_mem_erase h) hc'D).elim
    rw [hceqc'] at hTeq hc'D hfilt_avoid
    have hc_not_er : c ∉ Q.erase x :=
      fun hc => Finset.disjoint_left.mp hQdisj (Finset.mem_of_mem_erase hc) hcD
    have hc_not_C' : c ∉ C' := Finset.disjoint_right.mp hC'D hcD
    have hC'_eq : C' = Q.erase x := by
      have h1 := congrArg (fun S => S.erase c) hTeq
      dsimp only at h1
      rw [Finset.erase_insert hc_not_er, Finset.erase_insert hc_not_C'] at h1
      exact h1.symm
    subst hC'_eq
    have hP'_eq : P' = P := hPuniq P' ⟨hP'A, hP'disj⟩
    subst hP'_eq
    have hmem_filt : insert y (Q.erase x) ∈
        (minimalHittingSets A).filter (fun Q' => Disjoint Q' D ∧ Q.erase x ⊆ Q') := by
      rw [hfilt_avoid, Finset.mem_image]
      exact ⟨y, hyP_er, rfl⟩
    have hm := Finset.mem_filter.mp hmem_filt
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
  have hHavoid_eq : H_avoid A D = E.powersetCard d :=
    johnson_connected (fun Q hQ => (hQ_exact Q hQ).1)
      (exists_avoiding_of_eq hd hds hD hpos heq) hswap
  -- 2. Unique color f(C) ∈ D for every C ∈ E.powersetCard (d - 1)
  have hC_exists_color : ∀ C ∈ E.powersetCard (d - 1),
      ∃! c, c ∈ D ∧ insert c C ∈ minimalHittingSets A := by
    intro C hC
    have hCE := (Finset.mem_powersetCard.mp hC).1
    have hCc := (Finset.mem_powersetCard.mp hC).2
    have hlt_E : C.card < E.card := by rw [hCc, hEcard]; omega
    have hne_EC : (E \ C).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [Finset.sdiff_eq_empty_iff_subset] at hemp
      have := Finset.card_le_card hemp
      omega
    obtain ⟨y, hyEC⟩ := hne_EC
    have hyE := (Finset.mem_sdiff.mp hyEC).1
    have hyC := (Finset.mem_sdiff.mp hyEC).2
    have hyC_pow : insert y C ∈ E.powersetCard d := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hyE, hCE⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hyC, hCc]; omega
    have hyC_avoid : insert y C ∈ H_avoid A D := hHavoid_eq ▸ hyC_pow
    have hyC_m := (Finset.mem_filter.mp hyC_avoid).1
    have hyC_disj := (Finset.mem_filter.mp hyC_avoid).2
    -- Apply hcond2 at a fixed color c₀ ∈ D to see there is some c? Wait: use pigeonhole/bijection!
    -- Even better: for y ∈ insert y C, since |D| = d = |insert y C| and pivot injects D into insert y C, y is a pivot!
    let pivot : α → α := fun c =>
      if hc : c ∈ D then Classical.choose (hcond2 (insert y C) hyC_m hyC_disj c hc).1 else c
    have hpivot_spec : ∀ c ∈ D,
        pivot c ∈ insert y C ∧ insert c ((insert y C).erase (pivot c)) ∈ minimalHittingSets A := by
      intro c hcD
      simpa [pivot, hcD] using (Classical.choose_spec (hcond2 (insert y C) hyC_m hyC_disj c hcD).1).1
    have hpivot_inj : Set.InjOn pivot (D : Set α) := by
      intro c₁ hc₁ c₂ hc₂ hEq
      have h₁ := hpivot_spec c₁ hc₁
      have h₂ := hpivot_spec c₂ hc₂
      obtain ⟨⟨P₁, ⟨hP₁A, hP₁disj⟩, _⟩, hP₁D, _⟩ :=
        (hcond2 (insert y C) hyC_m hyC_disj c₁ hc₁).2 (pivot c₁) h₁.1 h₁.2
      obtain ⟨_, hP₂D, _⟩ :=
        (hcond2 (insert y C) hyC_m hyC_disj c₂ hc₂).2 (pivot c₂) h₂.1 h₂.2
      have hEq_missed : P₁ ∩ D = {c₂} := hP₂D P₁ hP₁A (hEq ▸ hP₁disj)
      rw [hP₁D P₁ hP₁A hP₁disj] at hEq_missed
      exact Finset.mem_singleton.mp (hEq_missed ▸ Finset.mem_singleton_self c₁)
    have himg_eq : D.image pivot = insert y C := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw
        obtain ⟨c, hcD, rfl⟩ := Finset.mem_image.mp hw
        exact (hpivot_spec c hcD).1
      · rw [Finset.card_image_of_injOn hpivot_inj, hD, Finset.card_insert_of_notMem hyC, hCc]
        omega
    obtain ⟨c₀, hc₀D, hpc₀⟩ := Finset.mem_image.mp (himg_eq ▸ Finset.mem_insert_self y C)
    have hcm : insert c₀ C ∈ minimalHittingSets A := by
      have hspec := (hpivot_spec c₀ hc₀D).2
      rwa [hpc₀, Finset.erase_insert hyC] at hspec
    refine ⟨c₀, ⟨hc₀D, hcm⟩, fun c ⟨hcD, hcm'⟩ => ?_⟩
    -- Uniqueness of c via clause 3 (unique missed list P of C)
    have hTD₀ : (insert c₀ C ∩ D).Nonempty :=
      ⟨c₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self c₀ C, hc₀D⟩⟩
    have hTD' : (insert c C ∩ D).Nonempty :=
      ⟨c, Finset.mem_inter.mpr ⟨Finset.mem_insert_self c C, hcD⟩⟩
    obtain ⟨C₀, c₀', P₀, hT₀eq, hc₀'D, hC₀D, hP₀A, hP₀disj, hP₀D, hP₀uniq, _⟩ :=
      hcond3 (insert c₀ C) hcm hTD₀
    obtain ⟨C₁, c₁', P₁, hT₁eq, hc₁'D, hC₁D, hP₁A, hP₁disj, hP₁D, _, _⟩ :=
      hcond3 (insert c C) hcm' hTD'
    have hCDdisj : Disjoint C D := Finset.disjoint_of_subset_left hCE Finset.sdiff_disjoint
    have hc₀'eq : c₀' = c₀ := by
      have hc₀'in : c₀' ∈ insert c₀ C := hT₀eq ▸ Finset.mem_insert_self c₀' C₀
      rcases Finset.mem_insert.mp hc₀'in with h | h
      · exact h
      · exact (Finset.disjoint_left.mp hCDdisj h hc₀'D).elim
    have hc₁'eq : c₁' = c := by
      have hc₁'in : c₁' ∈ insert c C := hT₁eq ▸ Finset.mem_insert_self c₁' C₁
      rcases Finset.mem_insert.mp hc₁'in with h | h
      · exact h
      · exact (Finset.disjoint_left.mp hCDdisj h hc₁'D).elim
    rw [hc₀'eq] at hT₀eq hc₀'D
    rw [hc₁'eq] at hT₁eq hc₁'D
    have hC₀_eq : C₀ = C := by
      have h1 := congrArg (fun S => S.erase c₀) hT₀eq
      dsimp only at h1
      rw [Finset.erase_insert (Finset.disjoint_right.mp hC₀D hc₀D),
        Finset.erase_insert (Finset.disjoint_right.mp hCDdisj hc₀D)] at h1
      exact h1.symm
    have hC₁_eq : C₁ = C := by
      have h1 := congrArg (fun S => S.erase c) hT₁eq
      dsimp only at h1
      rw [Finset.erase_insert (Finset.disjoint_right.mp hC₁D hcD),
        Finset.erase_insert (Finset.disjoint_right.mp hCDdisj hcD)] at h1
      exact h1.symm
    subst hC₀_eq; subst hC₁_eq
    have hP_eq : P₁ = P₀ := hP₀uniq P₁ hP₁A hP₁disj
    have hc_eq_set : ({c} : Finset α) = {c₀} := by
      rw [← hc₁'eq, ← hP₁D, ← hc₀'eq, ← hP₀D, hP_eq]
    exact Finset.mem_singleton.mp (hc_eq_set ▸ Finset.mem_singleton_self c)
  let f : Finset α → α := fun C =>
    if hC : C ∈ E.powersetCard (d - 1) then Classical.choose (hC_exists_color C hC) else Classical.choose (Finset.card_pos.mp (by omega : 0 < D.card))
  have hf_spec : ∀ C ∈ E.powersetCard (d - 1),
      f C ∈ D ∧ insert (f C) C ∈ minimalHittingSets A := by
    intro C hC
    dsimp only [f]
    rw [dif_pos hC]
    exact (Classical.choose_spec (hC_exists_color C hC)).1
  have hfacet_distinct : ∀ Q ∈ E.powersetCard d, ∀ x₁ ∈ Q, ∀ x₂ ∈ Q,
      f (Q.erase x₁) = f (Q.erase x₂) → x₁ = x₂ := by
    intro Q hQ x₁ hx₁ x₂ hx₂ hfeq
    have hQE := (Finset.mem_powersetCard.mp hQ).1
    have hQc := (Finset.mem_powersetCard.mp hQ).2
    have hQa : Q ∈ H_avoid A D := hHavoid_eq ▸ hQ
    have hQa' := Finset.mem_filter.mp hQa
    have hQ₁ : Q.erase x₁ ∈ E.powersetCard (d - 1) := Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset x₁ Q).trans hQE, by rw [Finset.card_erase_of_mem hx₁, hQc]⟩
    have hQ₂ : Q.erase x₂ ∈ E.powersetCard (d - 1) := Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset x₂ Q).trans hQE, by rw [Finset.card_erase_of_mem hx₂, hQc]⟩
    have hf₁ := hf_spec (Q.erase x₁) hQ₁
    have hf₂ := hf_spec (Q.erase x₂) hQ₂
    rw [← hfeq] at hf₂
    obtain ⟨⟨x₀, _, hx₀_uniq⟩, _⟩ := hcond2 Q hQa'.1 hQa'.2 (f (Q.erase x₁)) hf₁.1
    have hx₁_eq : x₁ = x₀ := hx₀_uniq x₁ ⟨hx₁, hf₁.2⟩
    have hx₂_eq : x₂ = x₀ := hx₀_uniq x₂ ⟨hx₂, hf₂.2⟩
    exact hx₁_eq.trans hx₂_eq.symm
  -- 3. For any K ∈ E.powersetCard (d - 2), z ↦ f (insert z K) injects E \ K (size s) into D (size d)
  have hK_bij : ∀ K ∈ E.powersetCard (d - 2),
      Set.InjOn (fun z => f (insert z K)) ((E \ K : Finset α) : Set α) ∧
      ∀ z ∈ E \ K, f (insert z K) ∈ D := by
    intro K hK
    have hKE := (Finset.mem_powersetCard.mp hK).1
    have hKc := (Finset.mem_powersetCard.mp hK).2
    refine ⟨?_, fun z hz => ?_⟩
    · intro z₁ hz₁ z₂ hz₂ hfeq
      rw [Finset.mem_coe] at hz₁ hz₂
      by_contra hne
      have hz₁E := (Finset.mem_sdiff.mp hz₁).1
      have hz₁K := (Finset.mem_sdiff.mp hz₁).2
      have hz₂E := (Finset.mem_sdiff.mp hz₂).1
      have hz₂K := (Finset.mem_sdiff.mp hz₂).2
      let Q := insert z₁ (insert z₂ K)
      have hQ_pow : Q ∈ E.powersetCard d := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.insert_subset_iff.mpr ⟨hz₁E, Finset.insert_subset_iff.mpr ⟨hz₂E, hKE⟩⟩, ?_⟩
        have hz₁_not : z₁ ∉ insert z₂ K := by simp [hne, hz₁K]
        rw [Finset.card_insert_of_notMem hz₁_not, Finset.card_insert_of_notMem hz₂K, hKc]
        omega
      have hz₁Q : z₁ ∈ Q := Finset.mem_insert_self z₁ _
      have hz₂Q : z₂ ∈ Q := Finset.mem_insert_of_mem (Finset.mem_insert_self z₂ K)
      have hQer₂ : Q.erase z₂ = insert z₁ K := by
        rw [show Q = insert z₂ (insert z₁ K) by exact Finset.insert_comm z₁ z₂ K]
        rw [Finset.erase_insert (by simp [Ne.symm hne, hz₂K])]
      have hQer₁ : Q.erase z₁ = insert z₂ K := by
        exact Finset.erase_insert (by simp [hne, hz₁K])
      dsimp only at hfeq
      rw [← hQer₂, ← hQer₁] at hfeq
      exact hne (hfacet_distinct Q hQ_pow z₂ hz₂Q z₁ hz₁Q hfeq).symm
    · have hzE := (Finset.mem_sdiff.mp hz).1
      have hzK := (Finset.mem_sdiff.mp hz).2
      have h_pow : insert z K ∈ E.powersetCard (d - 1) := Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hzE, hKE⟩, by rw [Finset.card_insert_of_notMem hzK, hKc]; omega⟩
      exact (hf_spec (insert z K) h_pow).1
  have hds_eq : d = s := by
    have hKle : d - 2 ≤ E.card := by rw [hEcard]; omega
    obtain ⟨K, hKE, hKc⟩ := Finset.exists_subset_card_eq hKle
    have hK_pow : K ∈ E.powersetCard (d - 2) := Finset.mem_powersetCard.mpr ⟨hKE, hKc⟩
    obtain ⟨hinj, hmaps⟩ := hK_bij K hK_pow
    have hle : (E \ K).card ≤ D.card := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Finset.card_sdiff_of_subset hKE, hEcard, hKc, hD] at hle
    have hs_le_d : s ≤ d := by omega
    omega
  refine ⟨hds_eq, ?_⟩
  rw [← hds_eq]
  have hD_fin : Fintype.card D = d := by simp [hD]
  let e : Fin d ≃ D := (Fintype.equivFinOfCardEq hD_fin).symm
  let ℬ : Fin d → Finset (Finset α) := fun i =>
    (E.powersetCard (d - 1)).filter (fun B => f B = (e i : α))
  refine ⟨ℬ, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · intro B hB
      exact Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1
    · intro K hKE hKc
      have hK_pow : K ∈ E.powersetCard (d - 2) := Finset.mem_powersetCard.mpr ⟨hKE, hKc⟩
      obtain ⟨hinj, hmaps⟩ := hK_bij K hK_pow
      have himg_eq : (E \ K).image (fun z => f (insert z K)) = D := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro c hc
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
          exact hmaps z hz
        · rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset hKE, hEcard, hKc, hD]
          omega
      have hei_mem : (e i : α) ∈ (E \ K).image (fun z => f (insert z K)) := by
        rw [himg_eq]; exact (e i).2
      obtain ⟨z₀, hz₀, hz₀_eq⟩ := Finset.mem_image.mp hei_mem
      have hz₀E := (Finset.mem_sdiff.mp hz₀).1
      have hz₀K := (Finset.mem_sdiff.mp hz₀).2
      have hB₀_pow : insert z₀ K ∈ E.powersetCard (d - 1) := Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hz₀E, hKE⟩, by rw [Finset.card_insert_of_notMem hz₀K, hKc]; omega⟩
      have hB₀_mem : insert z₀ K ∈ ℬ i := Finset.mem_filter.mpr ⟨hB₀_pow, hz₀_eq⟩
      refine ⟨insert z₀ K, ⟨hB₀_mem, Finset.subset_insert z₀ K⟩, ?_⟩
      intro B ⟨hB_mem, hKB⟩
      have hB_pow := Finset.mem_filter.mp hB_mem
      have hBE := (Finset.mem_powersetCard.mp hB_pow.1).1
      have hBc := (Finset.mem_powersetCard.mp hB_pow.1).2
      have hB_sdiff : (B \ K).card = 1 := by
        rw [Finset.card_sdiff_of_subset hKB, hBc, hKc]; omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hB_sdiff
      have hz_mem : z ∈ B \ K := hz_eq ▸ Finset.mem_singleton_self z
      have hzB := (Finset.mem_sdiff.mp hz_mem).1
      have hzK := (Finset.mem_sdiff.mp hz_mem).2
      have hB_eq : B = insert z K := by
        have h1 : B = K ∪ (B \ K) := (Finset.union_sdiff_of_subset hKB).symm
        rw [hz_eq, Finset.union_comm, Finset.singleton_union] at h1
        exact h1
      have hz_EK : z ∈ E \ K := Finset.mem_sdiff.mpr ⟨hBE hzB, hzK⟩
      have hf_eq : f (insert z K) = f (insert z₀ K) := by
        rw [← hB_eq, hB_pow.2, hz₀_eq]
      have hzz₀ : z = z₀ := hinj hz_EK hz₀ hf_eq
      rw [hB_eq, hzz₀]
  · intro i j hij
    rw [Finset.disjoint_left]
    intro B hBi hBj
    have hi_eq := (Finset.mem_filter.mp hBi).2
    have hj_eq := (Finset.mem_filter.mp hBj).2
    have he_eq : e i = e j := Subtype.ext (hi_eq.symm.trans hj_eq)
    exact hij (e.injective he_eq)
  · ext B
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨i, _, hB_mem⟩
      exact (Finset.mem_filter.mp hB_mem).1
    · intro hB_pow
      have hfD := (hf_spec B hB_pow).1
      let i := e.symm ⟨f B, hfD⟩
      refine ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hB_pow, ?_⟩⟩
      simp [i]

open Classical in
lemma steiner_partition_map_inv {α β : Type} [DecidableEq α] [DecidableEq β]
    {E : Finset α} {s : ℕ} (ι : α ↪ β)
    (hpart : HasSteinerPartition (E.map ι) s) :
    HasSteinerPartition E s := by
  obtain ⟨ℬ, hS, hdisj, hunion⟩ := hpart
  let ℬ' : Fin s → Finset (Finset α) := fun i =>
    (E.powersetCard (s - 1)).filter (fun B => B.map ι ∈ ℬ i)
  have hmap_mem : ∀ {k : ℕ} {T : Finset β}, T ∈ (E.map ι).powersetCard k →
      ∃ T₀ ∈ E.powersetCard k, T₀.map ι = T := by
    intro k T hT
    have hTE := (Finset.mem_powersetCard.mp hT).1
    have hTc := (Finset.mem_powersetCard.mp hT).2
    refine ⟨E.filter (fun a => ι a ∈ T), Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · have himg : (E.filter (fun a => ι a ∈ T)).map ι = T := by
        ext b
        simp only [Finset.mem_map, Finset.mem_filter]
        constructor
        · rintro ⟨a, ⟨_, haT⟩, rfl⟩
          exact haT
        · intro hbT
          obtain ⟨a, haE, rfl⟩ := Finset.mem_map.mp (hTE hbT)
          exact ⟨a, ⟨haE, hbT⟩, rfl⟩
      rw [← Finset.card_map ι, himg, hTc]
    · ext b
      simp only [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, haT⟩, rfl⟩
        exact haT
      · intro hbT
        obtain ⟨a, haE, rfl⟩ := Finset.mem_map.mp (hTE hbT)
        exact ⟨a, ⟨haE, hbT⟩, rfl⟩
  refine ⟨ℬ', ?_, ?_, ?_⟩
  · intro i
    refine ⟨fun B hB => Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1, ?_⟩
    intro T hTE hTc
    have hTmap_sub : T.map ι ⊆ E.map ι := Finset.map_subset_map.mpr hTE
    have hTmap_card : (T.map ι).card = s - 2 := by rw [Finset.card_map, hTc]
    obtain ⟨Bmap, ⟨hBmap_mem, hTBmap⟩, hBmap_uniq⟩ := (hS i).2 (T.map ι) hTmap_sub hTmap_card
    have hBmap_pow : Bmap ∈ (E.map ι).powersetCard (s - 1) :=
      Finset.mem_powersetCard.mpr ((hS i).1 Bmap hBmap_mem)
    obtain ⟨B₀, hB₀_pow, hB₀_eq⟩ := hmap_mem hBmap_pow
    refine ⟨B₀, ⟨Finset.mem_filter.mpr ⟨hB₀_pow, hB₀_eq.symm ▸ hBmap_mem⟩, ?_⟩, ?_⟩
    · rw [← Finset.map_subset_map (f := ι), hB₀_eq]
      exact hTBmap
    · intro B ⟨hB_mem, hTB⟩
      have hB_in : B.map ι ∈ ℬ i := (Finset.mem_filter.mp hB_mem).2
      have hBeq : B.map ι = Bmap := hBmap_uniq (B.map ι) ⟨hB_in, Finset.map_subset_map.mpr hTB⟩
      exact Finset.map_injective ι (hBeq.trans hB₀_eq.symm)
  · intro i j hij
    rw [Finset.disjoint_left]
    intro B hBi hBj
    exact Finset.disjoint_left.mp (hdisj i j hij)
      (Finset.mem_filter.mp hBi).2 (Finset.mem_filter.mp hBj).2
  · ext B
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, ℬ', Finset.mem_filter]
    constructor
    · rintro ⟨i, hB_pow, _⟩
      exact hB_pow
    · intro hB_pow
      have hBmap_pow : B.map ι ∈ (E.map ι).powersetCard (s - 1) := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.map_subset_map.mpr (Finset.mem_powersetCard.mp hB_pow).1, ?_⟩
        rw [Finset.card_map, (Finset.mem_powersetCard.mp hB_pow).2]
      rw [← hunion, Finset.mem_biUnion] at hBmap_pow
      obtain ⟨i, _, hi⟩ := hBmap_pow
      exact ⟨i, hB_pow, hi⟩

theorem attains_equality_imp_steiner_partition {α : Type} [DecidableEq α]
    {s d : ℕ} (hd : 2 ≤ d) (hds : d ≤ s)
    {E : Finset α} (hE : E.card = s + d - 2)
    (hatt : AttainsEqualityOnPalette E s d) :
    d = s ∧ HasSteinerPartition E s := by
  obtain ⟨β, hDec, ι, A, D, hA, hD, hED, hpos, heq⟩ := hatt
  letI := hDec
  have hE'card : (colorSet A \ D).card = s + d - 2 := by
    rw [hED, Finset.card_map, hE]
  obtain ⟨hdeq, hpart⟩ := minimum_palette_equality_forces_steiner_partition hd hds hA hD hpos hE'card heq
  rw [hED] at hpart
  exact ⟨hdeq, steiner_partition_map_inv ι hpart⟩

end ExtremizerRigidity
