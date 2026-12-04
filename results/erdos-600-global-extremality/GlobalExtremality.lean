module

public import Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Extremality Structure Theorems for Erdős #600(ii)

Unconditionally proves:
1. `low_codegree_matching_gain`: for any `F_2`-admissible graph `G` and matching `M ⊆ L_G`,
   there exists `I ⊆ M` with `3 * |I| ≥ |M|` such that `G ∪ I` is `F_3`-admissible with
   `|E(G ∪ I)| = |E(G)| + |I|`, giving `F_3(n) - |E(G)| ≥ ⌈|M| / 3⌉` (and `⌈ν(L_G) / 3⌉`
   for `F_2(n)`-extremizers).
2. `bounded_gap_exceptional_set`: `F_3(n) - F_2(n) ≤ K` on an `F_2(n)`-extremizer yields
   an exceptional set `X` with `|X| ≤ 6 * K` outside which every non-edge has codegree `0` or `≥ 3`.
3. `dyadic_doubling_bound`: `4 * F_2(n) ≤ F_3(2n)` via 2-blowup and weighted dyadic telescoping.
4. `dyadic_telescoping_divergence`: product and relative-excess sum divergence along dyadic
   scales when `ρ_2(2^k m) → 0`.
5. `triangle_overlap_max_deg_three` and `triangle_overlap_k3_forces_k4`: maximum degree `≤ 3`
   in the triangle-overlap graph `D(H)` for `H ∈ F_3(n)`, and every `K_3` in `D(H)` lies in an
   isolated `K_4`-component.
-/

@[expose] public section

namespace Erdos600GlobalExtremality

open Filter Topology

section TrackA_LowCodegreeGain

open Classical

private noncomputable def newTriEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (e : Sym2 (Fin n)) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun f =>
    ∃ z u v : Fin n, e = s(u, v) ∧ G.Adj u z ∧ G.Adj v z ∧ (f = s(u, z) ∨ f = s(v, z)))

private def matchingConflict {n : ℕ} (G : SimpleGraph (Fin n))
    (e₁ e₂ : Sym2 (Fin n)) : Prop :=
  e₁ ≠ e₂ ∧ ¬ Disjoint (newTriEdges G e₁) (newTriEdges G e₂)

private lemma matchingConflict_symm {n : ℕ} {G : SimpleGraph (Fin n)}
    {e₁ e₂ : Sym2 (Fin n)} (h : matchingConflict G e₁ e₂) :
    matchingConflict G e₂ e₁ :=
  ⟨h.1.symm, by rw [disjoint_comm]; exact h.2⟩

private lemma mem_lowCodegreeNonEdges_iff {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} :
    s(u, v) ∈ lowCodegreeNonEdges G ↔
      u ≠ v ∧ ¬ G.Adj u v ∧ 1 ≤ codegree G u v ∧ codegree G u v ≤ 2 := by
  simp only [lowCodegreeNonEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Sym2.isDiag_iff_proj_eq, SimpleGraph.mem_edgeFinset, Sym2.lift_mk]
  rfl

private lemma edge_endpoint_eq_common_of_sym2 {V : Type} {M : Finset (Sym2 V)}
    (hM : IsMatching M) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hne : e₁ ≠ e₂)
    {p₁ p₂ z₁ z₂ : V} (hp₁ : p₁ ∈ e₁) (hp₂ : p₂ ∈ e₂)
    (heq : s(p₁, z₁) = s(p₂, z₂)) : z₁ ∈ e₂ := by
  rcases Sym2.eq_iff.1 heq with ⟨hp, _⟩ | ⟨_, hz⟩
  · exact absurd (hM.2 p₁ e₁ he₁ e₂ he₂ hp₁ (hp ▸ hp₂)) hne
  · rw [hz]; exact hp₂

private lemma matchingConflict_witness_in {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (hM_match : IsMatching M)
    {e₁ e₂ : Sym2 (Fin n)} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hConf : matchingConflict G e₁ e₂) :
    ∃ z : Fin n, z ∈ e₂ ∧
      (∀ u₁ v₁ : Fin n, e₁ = s(u₁, v₁) → G.Adj u₁ z ∧ G.Adj v₁ z) := by
  rcases hConf with ⟨hne, hNotDisj⟩
  rw [Finset.not_disjoint_iff] at hNotDisj
  obtain ⟨f, hf₁, hf₂⟩ := hNotDisj
  simp only [newTriEdges, Finset.mem_filter] at hf₁ hf₂
  obtain ⟨_, z₁, u₁, v₁, he₁_eq, hu₁z₁, hv₁z₁, hf_eq₁⟩ := hf₁
  obtain ⟨_, z₂, u₂, v₂, he₂_eq, _, _, hf_eq₂⟩ := hf₂
  have hz₁_mem : z₁ ∈ e₂ := by
    rcases hf_eq₁ with hfa | hfb <;> rcases hf_eq₂ with hfc | hfd
    · exact edge_endpoint_eq_common_of_sym2 hM_match he₁ he₂ hne
        (by simp [he₁_eq]) (by simp [he₂_eq]) (hfa.symm.trans hfc)
    · exact edge_endpoint_eq_common_of_sym2 hM_match he₁ he₂ hne
        (by simp [he₁_eq]) (by simp [he₂_eq]) (hfa.symm.trans hfd)
    · exact edge_endpoint_eq_common_of_sym2 hM_match he₁ he₂ hne
        (by simp [he₁_eq]) (by simp [he₂_eq]) (hfb.symm.trans hfc)
    · exact edge_endpoint_eq_common_of_sym2 hM_match he₁ he₂ hne
        (by simp [he₁_eq]) (by simp [he₂_eq]) (hfb.symm.trans hfd)
  refine ⟨z₁, hz₁_mem, fun a b he_eq => ?_⟩
  rcases Sym2.eq_iff.1 (he_eq.symm.trans he₁_eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu₁z₁, hv₁z₁⟩
  · exact ⟨hv₁z₁, hu₁z₁⟩

private lemma matchingConflict_card_le_two {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (hM_sub : M ⊆ lowCodegreeNonEdges G) (hM_match : IsMatching M)
    {e₁ : Sym2 (Fin n)} (he₁ : e₁ ∈ M) :
    (M.filter (fun e₂ => matchingConflict G e₁ e₂)).card ≤ 2 := by
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  have he₁_low : s(u₁, v₁) ∈ lowCodegreeNonEdges G := hM_sub he₁
  rw [mem_lowCodegreeNonEdges_iff] at he₁_low
  have hCN_le : (Finset.univ.filter (fun z : Fin n => G.Adj u₁ z ∧ G.Adj v₁ z)).card ≤ 2 :=
    he₁_low.2.2.2
  let f : Sym2 (Fin n) → Fin n := fun e₂ =>
    if h : e₂ ∈ M ∧ matchingConflict G s(u₁, v₁) e₂ then
      Classical.choose (matchingConflict_witness_in hM_match he₁ h.1 h.2)
    else u₁
  refine (Finset.card_le_card_of_injOn f ?_ ?_).trans hCN_le
  · intro e₂ he₂
    simp only [Finset.mem_coe, Finset.mem_filter] at he₂
    have hf_def : f e₂ = Classical.choose (matchingConflict_witness_in hM_match he₁ he₂.1 he₂.2) := by
      simp [f, he₂]
    have hspec := Classical.choose_spec (matchingConflict_witness_in hM_match he₁ he₂.1 he₂.2)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hf_def]
    exact hspec.2 u₁ v₁ rfl
  · intro e₂ he₂ e₃ he₃ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at he₂ he₃
    have h2 := Classical.choose_spec (matchingConflict_witness_in hM_match he₁ he₂.1 he₂.2)
    have h3 := Classical.choose_spec (matchingConflict_witness_in hM_match he₁ he₃.1 he₃.2)
    have hf2 : f e₂ = Classical.choose (matchingConflict_witness_in hM_match he₁ he₂.1 he₂.2) := by
      simp [f, he₂]
    have hf3 : f e₃ = Classical.choose (matchingConflict_witness_in hM_match he₁ he₃.1 he₃.2) := by
      simp [f, he₃]
    have hz_in2 : f e₂ ∈ e₂ := hf2 ▸ h2.1
    have hz_in3 : f e₂ ∈ e₃ := heq ▸ hf3 ▸ h3.1
    exact hM_match.2 (f e₂) e₂ he₂.1 e₃ he₃.1 hz_in2 hz_in3

private lemma exists_independent_third {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (hM_sub : M ⊆ lowCodegreeNonEdges G) (hM_match : IsMatching M) :
    ∀ S ⊆ M, ∃ I ⊆ S, S.card ≤ 3 * I.card ∧ ∀ e₁ ∈ I, ∀ e₂ ∈ I, ¬ matchingConflict G e₁ e₂ := by
  intro S hS
  induction hk : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    subst hk
    rcases S.eq_empty_or_nonempty with rfl | ⟨e, heS⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
    · let S' := S.filter (fun e' => e' ≠ e ∧ ¬ matchingConflict G e e')
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
      have he_not : e ∉ S' := by simp [S']
      have hS'_ssub : S' ⊂ S :=
        Finset.ssubset_iff_subset_ne.2 ⟨hS'_sub, fun hEq => he_not (hEq ▸ heS)⟩
      have hlt : S'.card < S.card := Finset.card_lt_card hS'_ssub
      obtain ⟨I', hI'_sub, hI'_card, hI'_indep⟩ := ih S'.card hlt S' (hS'_sub.trans hS) rfl
      have hDiff_sub : S \ S' ⊆ insert e (M.filter (fun e' => matchingConflict G e e')) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        by_cases hxe : x = e
        · rw [hxe]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hS hx.1, ?_⟩)
          by_contra hnc
          exact hx.2 (Finset.mem_filter.2 ⟨hx.1, hxe, hnc⟩)
      have hDeg := matchingConflict_card_le_two hM_sub hM_match (hS heS)
      have hS_le : S.card ≤ S'.card + 3 := by
        have hcard_diff := Finset.card_le_card hDiff_sub
        have hcard_ins := Finset.card_insert_le e (M.filter (fun e' => matchingConflict G e e'))
        have hpart : (S \ S').card + S'.card = S.card := by
          have h1 := Finset.card_sdiff_add_card_inter S S'
          rw [Finset.inter_eq_right.2 hS'_sub] at h1
          exact h1
        omega
      have he_not_I' : e ∉ I' := fun h => he_not (hI'_sub h)
      refine ⟨insert e I', Finset.insert_subset_iff.2 ⟨heS, hI'_sub.trans hS'_sub⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem he_not_I']
        omega
      · intro e₁ he₁ e₂ he₂
        rw [Finset.mem_insert] at he₁ he₂
        rcases he₁ with rfl | he₁' <;> rcases he₂ with rfl | he₂'
        · exact fun h => h.1 rfl
        · exact (Finset.mem_filter.1 (hI'_sub he₂')).2.2
        · intro hConf
          exact (Finset.mem_filter.1 (hI'_sub he₁')).2.2 (matchingConflict_symm hConf)
        · exact hI'_indep e₁ he₁' e₂ he₂'

private lemma addEdges_edgeFinset {n : ℕ} {G : SimpleGraph (Fin n)}
    {I : Finset (Sym2 (Fin n))} (hI_sub : I ⊆ lowCodegreeNonEdges G) :
    (addEdges G I).edgeFinset = G.edgeFinset ∪ I ∧ Disjoint G.edgeFinset I := by
  have hDisj : Disjoint G.edgeFinset I := by
    rw [Finset.disjoint_right]
    intro e heI
    have hlow := Finset.mem_filter.1 (hI_sub heI)
    exact hlow.2.2.1
  refine ⟨?_, hDisj⟩
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union]
  change (G.Adj a b ∨ (a ≠ b ∧ s(a, b) ∈ I)) ↔ G.Adj a b ∨ s(a, b) ∈ I
  constructor
  · rintro (hab | ⟨_, he⟩)
    · exact Or.inl hab
    · exact Or.inr he
  · rintro (hab | he)
    · exact Or.inl hab
    · have hnotdiag := (Finset.mem_filter.1 (hI_sub he)).2.1
      rw [Sym2.isDiag_iff_proj_eq] at hnotdiag
      exact Or.inr ⟨hnotdiag, he⟩

private lemma addEdges_admissible {n : ℕ} {G : SimpleGraph (Fin n)} (hAdm : Admissible G 2)
    {M : Finset (Sym2 (Fin n))} (hM_sub : M ⊆ lowCodegreeNonEdges G) (hM_match : IsMatching M)
    {I : Finset (Sym2 (Fin n))} (hIM : I ⊆ M)
    (hIndep : ∀ e₁ ∈ I, ∀ e₂ ∈ I, ¬ matchingConflict G e₁ e₂) :
    Admissible (addEdges G I) 3 := by
  let H := addEdges G I
  have hEdgeEq := (addEdges_edgeFinset (hIM.trans hM_sub)).1
  have hI_match : IsMatching I :=
    ⟨fun e he => hM_match.1 e (hIM he), fun w e₁ he₁ e₂ he₂ => hM_match.2 w e₁ (hIM he₁) e₂ (hIM he₂)⟩
  have hTriBounds : ∀ e ∈ H.edgeFinset,
      1 ≤ (trianglesContaining H e).card ∧ (trianglesContaining H e).card ≤ 2 := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hab : H.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
    rw [card_trianglesContaining_eq_card_commonNeighbors H hab]
    rw [hEdgeEq, Finset.mem_union] at he
    rcases he with heG | heI
    · have habG : G.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using heG
      obtain ⟨z₀, ⟨haz₀, hbz₀⟩, hz₀_uniq⟩ :=
        existsUnique_common_neighbor_of_admissible_two (admissible_iff_isAdmissibleOn.1 hAdm) habG
      have hz₀_mem : z₀ ∈ Finset.univ.filter (fun z : Fin n => H.Adj a z ∧ H.Adj b z) := by
        simp [H, addEdges, haz₀, hbz₀]
      have hge1 : 1 ≤ (Finset.univ.filter (fun z : Fin n => H.Adj a z ∧ H.Adj b z)).card :=
        Finset.card_pos.2 ⟨z₀, hz₀_mem⟩
      have hUniqueNew :
          ((Finset.univ.filter (fun z : Fin n => H.Adj a z ∧ H.Adj b z)).erase z₀).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro z₁ hz₁ z₂ hz₂
        have aux : ∀ z ∈ (Finset.univ.filter (fun w : Fin n => H.Adj a w ∧ H.Adj b w)).erase z₀,
            ∃ e' ∈ I, s(a, b) ∈ newTriEdges G e' ∧ (e' = s(a, z) ∨ e' = s(b, z)) := by
          intro z hz
          rw [Finset.mem_erase, Finset.mem_filter] at hz
          obtain ⟨hzne, _, hazH, hbzH⟩ := hz
          rcases hazH with hazG | ⟨haz_ne, hazI⟩ <;> rcases hbzH with hbzG | ⟨hbz_ne, hbzI⟩
          · exact absurd (hz₀_uniq z ⟨hazG, hbzG⟩) hzne
          · refine ⟨s(b, z), hbzI, ?_, Or.inr rfl⟩
            simp only [newTriEdges, Finset.mem_filter]
            exact ⟨heG, a, b, z, rfl, habG.symm, hazG.symm, Or.inl (by rw [Sym2.eq_swap])⟩
          · refine ⟨s(a, z), hazI, ?_, Or.inl rfl⟩
            simp only [newTriEdges, Finset.mem_filter]
            exact ⟨heG, b, a, z, rfl, habG, hbzG.symm, Or.inl rfl⟩
          · have heq := hI_match.2 z s(a, z) hazI s(b, z) hbzI (by simp) (by simp)
            rcases Sym2.eq_iff.1 heq with ⟨hab_eq, _⟩ | ⟨haz_eq, _⟩
            · exact absurd hab_eq habG.ne
            · exact absurd haz_eq haz_ne
        obtain ⟨e₁, he₁I, he₁_tri, he₁_eq⟩ := aux z₁ hz₁
        obtain ⟨e₂, he₂I, he₂_tri, he₂_eq⟩ := aux z₂ hz₂
        have he_eq : e₁ = e₂ := by
          by_contra hne
          exact hIndep e₁ he₁I e₂ he₂I ⟨hne, Finset.not_disjoint_iff.2 ⟨s(a, b), he₁_tri, he₂_tri⟩⟩
        rw [Finset.mem_erase, Finset.mem_filter] at hz₁ hz₂
        have hz₁_ne_a : z₁ ≠ a := hz₁.2.2.1.ne.symm
        have hz₁_ne_b : z₁ ≠ b := hz₁.2.2.2.ne.symm
        have hz₂_ne_a : z₂ ≠ a := hz₂.2.2.1.ne.symm
        have hz₂_ne_b : z₂ ≠ b := hz₂.2.2.2.ne.symm
        rcases he₁_eq with rfl | rfl <;> rcases he₂_eq with h2 | h2
        · rcases Sym2.eq_iff.1 (he_eq.trans h2) with ⟨_, hz⟩ | ⟨haz2, _⟩
          · exact hz
          · exact absurd haz2.symm hz₂_ne_a
        · rcases Sym2.eq_iff.1 (he_eq.trans h2) with ⟨hab_eq, _⟩ | ⟨_, hzb1⟩
          · exact absurd hab_eq habG.ne
          · exact absurd hzb1 hz₁_ne_b
        · rcases Sym2.eq_iff.1 (he_eq.trans h2) with ⟨hab_eq, _⟩ | ⟨hbz2, _⟩
          · exact absurd hab_eq.symm habG.ne
          · exact absurd hbz2.symm hz₂_ne_b
        · rcases Sym2.eq_iff.1 (he_eq.trans h2) with ⟨_, hz⟩ | ⟨hbz2, _⟩
          · exact hz
          · exact absurd hbz2.symm hz₂_ne_b
      have hcard_split :
          ((Finset.univ.filter (fun z : Fin n => H.Adj a z ∧ H.Adj b z)).erase z₀).card + 1 =
            (Finset.univ.filter (fun z : Fin n => H.Adj a z ∧ H.Adj b z)).card :=
        Finset.card_erase_add_one hz₀_mem
      omega
    · have hlow := hM_sub (hIM heI)
      rw [mem_lowCodegreeNonEdges_iff] at hlow
      have hSame :
          Finset.univ.filter (fun z : Fin n => H.Adj a z ∧ H.Adj b z) =
            Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨haz, hbz⟩
          have ha : G.Adj a z := by
            rcases haz with h | ⟨hne, hsaz⟩
            · exact h
            · have heq := hI_match.2 a s(a, z) hsaz s(a, b) heI (by simp) (by simp)
              rcases Sym2.eq_iff.1 heq with ⟨_, hzb⟩ | ⟨_, hza⟩
              · rw [hzb] at hbz; exact absurd hbz (H.loopless.irrefl b)
              · exact absurd hza.symm hne
          have hb : G.Adj b z := by
            rcases hbz with h | ⟨hne, hsbz⟩
            · exact h
            · have heq := hI_match.2 b s(b, z) hsbz s(a, b) heI (by simp) (by simp)
              rcases Sym2.eq_iff.1 heq with ⟨_, hzb⟩ | ⟨_, hza⟩
              · exact absurd hzb.symm hne
              · rw [hza] at haz; exact absurd haz (H.loopless.irrefl a)
          exact ⟨ha, hb⟩
        · rintro ⟨haz, hbz⟩
          exact ⟨Or.inl haz, Or.inl hbz⟩
      rw [hSame]
      exact ⟨hlow.2.2.1, hlow.2.2.2⟩
  exact ⟨fun e he => Finset.card_pos.1 (hTriBounds e he).1, fun e he => (hTriBounds e he).2⟩

theorem low_codegree_matching_gain {n : ℕ} (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (M : Finset (Sym2 (Fin n))) (hM_sub : M ⊆ lowCodegreeNonEdges G) (hM_match : IsMatching M) :
    open Classical in
    (∃ I ⊆ M, M.card ≤ 3 * I.card ∧ Admissible (addEdges G I) 3 ∧
      (addEdges G I).edgeFinset.card = G.edgeFinset.card + I.card ∧
      (M.card + 2) / 3 ≤ F n 3 - G.edgeFinset.card) ∧
    (G.edgeFinset.card = F n 2 →
      (lowCodegreeMatchingNumber G + 2) / 3 ≤ F n 3 - F n 2) := by
  have hMain : ∀ M' : Finset (Sym2 (Fin n)), M' ⊆ lowCodegreeNonEdges G → IsMatching M' →
      ∃ I ⊆ M', M'.card ≤ 3 * I.card ∧ Admissible (addEdges G I) 3 ∧
        (addEdges G I).edgeFinset.card = G.edgeFinset.card + I.card ∧
        (M'.card + 2) / 3 ≤ F n 3 - G.edgeFinset.card := by
    intro M' hM'_sub hM'_match
    obtain ⟨I, hIM', hI_card, hIndep⟩ :=
      exists_independent_third hM'_sub hM'_match M' (Finset.Subset.refl _)
    have hAdmH := addEdges_admissible hAdm hM'_sub hM'_match hIM' hIndep
    obtain ⟨hEdgeEq, hDisj⟩ := addEdges_edgeFinset (hIM'.trans hM'_sub)
    have hCardEq : (addEdges G I).edgeFinset.card = G.edgeFinset.card + I.card := by
      rw [hEdgeEq, Finset.card_union_of_disjoint hDisj]
    have hLeF3 : G.edgeFinset.card + I.card ≤ F n 3 := by
      rw [← hCardEq]
      exact card_le_F hAdmH
    refine ⟨I, hIM', hI_card, hAdmH, hCardEq, ?_⟩
    omega
  refine ⟨hMain M hM_sub hM_match, fun hExt => ?_⟩
  let S : Set ℕ := {k : ℕ | ∃ M' ⊆ lowCodegreeNonEdges G, IsMatching M' ∧ M'.card = k}
  have hNonempty : S.Nonempty :=
    ⟨0, ∅, Finset.empty_subset _, ⟨fun _ h => absurd h (Finset.notMem_empty _),
      fun _ _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
  have hBdd : BddAbove S := by
    refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
    rintro k ⟨M', _, _, rfl⟩
    exact Finset.card_le_univ _
  obtain ⟨M', hM'_sub, hM'_match, hM'_card⟩ := Nat.sSup_mem hNonempty hBdd
  obtain ⟨_, _, _, _, _, hBound⟩ := hMain M' hM'_sub hM'_match
  have hSup_eq : lowCodegreeMatchingNumber G = M'.card := hM'_card.symm
  rw [hSup_eq, ← hExt]
  exact hBound

theorem bounded_gap_exceptional_set {n K : ℕ} (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (hExt : open Classical in G.edgeFinset.card = F n 2)
    (hGap : F n 3 - F n 2 ≤ K) :
    ∃ X : Finset (Fin n), X.card ≤ 6 * K ∧
      ∀ u ∉ X, ∀ v ∉ X, u ≠ v → ¬ G.Adj u v →
        codegree G u v = 0 ∨ 3 ≤ codegree G u v := by
  obtain ⟨M, hM_sub, hM_match, hM_max⟩ := exists_max_matching_in (lowCodegreeNonEdges G)
  obtain ⟨I, _, hI_card, _, hCardEq, hBound⟩ :=
    (low_codegree_matching_gain G hAdm M hM_sub hM_match).1
  have hM_le_3K : M.card ≤ 3 * K := by omega
  let X := edgeSupport M
  have hX_sub : X ⊆ M.biUnion Sym2.toFinset := by
    intro u hu
    rw [mem_edgeSupport_iff] at hu
    obtain ⟨e, heM, hue⟩ := hu
    exact Finset.mem_biUnion.2 ⟨e, heM, Sym2.mem_toFinset.2 hue⟩
  have he_le_two : ∀ e : Sym2 (Fin n), e.toFinset.card ≤ 2 := by
    intro e
    induction e using Sym2.ind with | _ a b =>
    exact (Finset.card_le_card (by intro w hw; simp at hw ⊢; exact hw : s(a, b).toFinset ⊆ {a, b})).trans
      Finset.card_le_two
  have hX_card : X.card ≤ 6 * K := by
    calc X.card ≤ (M.biUnion Sym2.toFinset).card := Finset.card_le_card hX_sub
      _ ≤ ∑ e ∈ M, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ M, 2 := Finset.sum_le_sum (fun e _ => he_le_two e)
      _ = 2 * M.card := by simp [mul_comm]
      _ ≤ 6 * K := by omega
  refine ⟨X, hX_card, fun u huX v hvX huv hnotAdj => ?_⟩
  have hs_not_M : s(u, v) ∉ M := by
    intro hmem
    exact huX (mem_edgeSupport_iff.2 ⟨s(u, v), hmem, by simp⟩)
  have hInsMatch : IsMatching (insert s(u, v) M) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rw [Finset.mem_insert] at he
      rcases he with rfl | heM
      · simpa [Sym2.isDiag_iff_proj_eq] using huv
      · exact hM_match.1 e heM
    · intro w e₁ he₁ e₂ he₂ hw₁ hw₂
      rw [Finset.mem_insert] at he₁ he₂
      rcases he₁ with rfl | he₁M <;> rcases he₂ with rfl | he₂M
      · rfl
      · exfalso
        rcases Sym2.mem_iff.1 hw₁ with rfl | rfl
        · exact huX (mem_edgeSupport_iff.2 ⟨e₂, he₂M, hw₂⟩)
        · exact hvX (mem_edgeSupport_iff.2 ⟨e₂, he₂M, hw₂⟩)
      · exfalso
        rcases Sym2.mem_iff.1 hw₂ with rfl | rfl
        · exact huX (mem_edgeSupport_iff.2 ⟨e₁, he₁M, hw₁⟩)
        · exact hvX (mem_edgeSupport_iff.2 ⟨e₁, he₁M, hw₁⟩)
      · exact hM_match.2 w e₁ he₁M e₂ he₂M hw₁ hw₂
  have hs_not_L : s(u, v) ∉ lowCodegreeNonEdges G := by
    intro hmem
    exact hM_max s(u, v) hmem hs_not_M hInsMatch
  rw [mem_lowCodegreeNonEdges_iff] at hs_not_L
  push_neg at hs_not_L
  by_cases hc0 : codegree G u v = 0
  · exact Or.inl hc0
  · exact Or.inr (Nat.succ_le_of_lt (lt_of_not_ge (fun hle => by
      have := hs_not_L huv hnotAdj (Nat.pos_of_ne_zero hc0)
      omega)))

end TrackA_LowCodegreeGain

section TrackB_DyadicDoubling

open Classical

private def blowup2 {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n × Bool) where
  Adj x y := G.Adj x.1 y.1
  symm _ _ h := h.symm
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩

private lemma blowup2_admissible {n : ℕ} (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2) :
    IsAdmissibleOn 3 (blowup2 G) := by
  have hTri : ∀ e' ∈ (blowup2 G).edgeFinset,
      1 ≤ (trianglesContaining (blowup2 G) e').card ∧
      (trianglesContaining (blowup2 G) e').card ≤ 2 := by
    intro e' he'
    induction e' using Sym2.ind with | _ x y =>
    have hxy : (blowup2 G).Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he'
    rw [card_trianglesContaining_eq_card_commonNeighbors (blowup2 G) hxy]
    obtain ⟨z₀, ⟨hx1z₀, hy1z₀⟩, hz₀_uniq⟩ :=
      existsUnique_common_neighbor_of_admissible_two (admissible_iff_isAdmissibleOn.1 hAdm) hxy
    have hEq : Finset.univ.filter (fun p : Fin n × Bool =>
        (blowup2 G).Adj x p ∧ (blowup2 G).Adj y p) = {(z₀, false), (z₀, true)} := by
      ext p
      rcases p with ⟨w, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, blowup2]
      constructor
      · intro hp
        have hw := hz₀_uniq w hp
        cases b <;> simp [hw]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨hx1z₀, hy1z₀⟩
    rw [hEq, Finset.card_pair (by simp)]
    omega
  exact ⟨fun e' he' => Finset.card_pos.1 (hTri e' he').1, fun e' he' => (hTri e' he').2⟩

private lemma blowup2_edge_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    (blowup2 G).edgeFinset.card = 4 * G.edgeFinset.card := by
  have hFiber : ∀ e ∈ G.edgeFinset,
      ((blowup2 G).edgeFinset.filter (fun e' => Sym2.map Prod.fst e' = e)).card = 4 := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using he
    let s₀ : Finset (Sym2 (Fin n × Bool)) :=
      {s((u, false), (v, false)), s((u, false), (v, true)),
       s((u, true), (v, false)), s((u, true), (v, true))}
    have hEq : (blowup2 G).edgeFinset.filter (fun e' => Sym2.map Prod.fst e' = s(u, v)) = s₀ := by
      ext e'
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, s₀, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · induction e' using Sym2.ind with | _ x y =>
        rcases x with ⟨x₁, bx⟩; rcases y with ⟨y₁, by_⟩
        simp only [blowup2, Sym2.map_pair_eq]
        rintro ⟨_, hmap⟩
        rcases Sym2.eq_iff.1 hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases bx <;> cases by_ <;> simp
        · rw [Sym2.eq_swap]; cases bx <;> cases by_ <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨huv, rfl⟩
    rw [hEq]
    have hne1 : s((u, false), (v, false)) ∉
        ({s((u, false), (v, true)), s((u, true), (v, false)), s((u, true), (v, true))} :
          Finset (Sym2 (Fin n × Bool))) := by
      simp [huv.ne]
    have hne2 : s((u, false), (v, true)) ∉
        ({s((u, true), (v, false)), s((u, true), (v, true))} :
          Finset (Sym2 (Fin n × Bool))) := by
      simp [huv.ne]
    have hne3 : s((u, true), (v, false)) ∉
        ({s((u, true), (v, true))} : Finset (Sym2 (Fin n × Bool))) := by
      simp [huv.ne]
    rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
      Finset.card_insert_of_notMem hne3, Finset.card_singleton]
  have hMaps : Set.MapsTo (Sym2.map Prod.fst) ((blowup2 G).edgeFinset : Set (Sym2 (Fin n × Bool)))
      (G.edgeFinset : Set (Sym2 (Fin n))) := by
    intro e' he'
    induction e' using Sym2.ind with | _ x y =>
    simpa [SimpleGraph.mem_edgeFinset, blowup2] using he'
  rw [Finset.card_eq_sum_card_fiberwise hMaps]
  calc ∑ e ∈ G.edgeFinset,
        ((blowup2 G).edgeFinset.filter (fun e' => Sym2.map Prod.fst e' = e)).card
      = ∑ _ ∈ G.edgeFinset, 4 := Finset.sum_congr rfl hFiber
    _ = 4 * G.edgeFinset.card := by simp [mul_comm]

private lemma range_prod_le {f g : ℕ → ℝ} (K : ℕ)
    (hf : ∀ j : ℕ, 0 ≤ f j) (hle : ∀ j : ℕ, f j ≤ g j) :
    ∏ j ∈ Finset.range K, f j ≤ ∏ j ∈ Finset.range K, g j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (hle K) (hf K) (Finset.prod_nonneg (fun j _ => (hf j).trans (hle j)))

private lemma range_prod_div_tele {f : ℕ → ℝ} (hf : ∀ j : ℕ, f j ≠ 0) (K : ℕ) :
    ∏ j ∈ Finset.range K, (f j / f (j + 1)) = f 0 / f K := by
  induction K with
  | zero => simp [div_self (hf 0)]
  | succ K ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [hf K, hf (K + 1)]

theorem dyadic_doubling_bound :
    (∀ n : ℕ, 4 * F n 2 ≤ F (2 * n) 3) ∧
    (∀ m K : ℕ, 1 ≤ m →
      ρ m 2 - ρ (2 ^ K * m) 2 ≤
        ∑ k ∈ Finset.Icc 1 K, ((F (2 ^ k * m) 3 : ℝ) - (F (2 ^ k * m) 2 : ℝ)) /
          ((2 ^ k * m : ℝ) ^ 2)) := by
  have hDoub : ∀ n : ℕ, 4 * F n 2 ≤ F (2 * n) 3 := by
    intro n
    obtain ⟨G, hAdm, hExt⟩ := F_spec n 2
    have hCardSum : Fintype.card (Fin n × Bool) = 2 * n := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring
    have hle := card_le_F_of_emb (blowup2_admissible G hAdm)
      (Fintype.equivFinOfCardEq hCardSum).toEmbedding
    rw [blowup2_edge_card, hExt] at hle
    exact hle
  refine ⟨hDoub, fun m K hm => ?_⟩
  have hStep : ∀ j : ℕ,
      ρ (2 ^ j * m) 2 - ρ (2 ^ (j + 1) * m) 2 ≤
        ((F (2 ^ (j + 1) * m) 3 : ℝ) - (F (2 ^ (j + 1) * m) 2 : ℝ)) /
          ((2 ^ (j + 1) * m : ℝ) ^ 2) := by
    intro j
    have hD : (4 : ℝ) * (F (2 ^ j * m) 2 : ℝ) ≤ (F (2 ^ (j + 1) * m) 3 : ℝ) := by
      have := hDoub (2 ^ j * m)
      have hMul : 2 * (2 ^ j * m) = 2 ^ (j + 1) * m := by ring
      rw [hMul] at this
      exact_mod_cast this
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hpow_pos : (0 : ℝ) < ((2 ^ j * m : ℕ) : ℝ) := by positivity
    have hρ_le : ρ (2 ^ j * m) 2 ≤ (F (2 ^ (j + 1) * m) 3 : ℝ) / ((2 ^ (j + 1) * m : ℝ) ^ 2) := by
      unfold ρ
      push_cast
      have hSq : (2 ^ (j + 1) * (m : ℝ)) ^ 2 = 4 * (2 ^ j * (m : ℝ)) ^ 2 := by ring
      rw [hSq]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hEq_sub : ρ (2 ^ (j + 1) * m) 2 =
        (F (2 ^ (j + 1) * m) 2 : ℝ) / ((2 ^ (j + 1) * m : ℝ) ^ 2) := by
      unfold ρ; push_cast; rfl
    have hsub : (F (2 ^ (j + 1) * m) 3 : ℝ) / ((2 ^ (j + 1) * m : ℝ) ^ 2) - ρ (2 ^ (j + 1) * m) 2 =
        ((F (2 ^ (j + 1) * m) 3 : ℝ) - (F (2 ^ (j + 1) * m) 2 : ℝ)) /
          ((2 ^ (j + 1) * m : ℝ) ^ 2) := by
      rw [hEq_sub, sub_div]
    linarith
  have hSumRange :
      ∑ j ∈ Finset.range K, (ρ (2 ^ j * m) 2 - ρ (2 ^ (j + 1) * m) 2) ≤
        ∑ j ∈ Finset.range K,
          ((F (2 ^ (j + 1) * m) 3 : ℝ) - (F (2 ^ (j + 1) * m) 2 : ℝ)) /
            ((2 ^ (j + 1) * m : ℝ) ^ 2) :=
    Finset.sum_le_sum (fun j _ => hStep j)
  have hTele :
      ∑ j ∈ Finset.range K, (ρ (2 ^ j * m) 2 - ρ (2 ^ (j + 1) * m) 2) =
        ρ m 2 - ρ (2 ^ K * m) 2 := by
    have h' := Finset.sum_range_sub' (fun j => ρ (2 ^ j * m) 2) K
    simpa [pow_zero, one_mul] using h'
  have hBij :
      ∑ j ∈ Finset.range K,
        ((F (2 ^ (j + 1) * m) 3 : ℝ) - (F (2 ^ (j + 1) * m) 2 : ℝ)) /
          ((2 ^ (j + 1) * m : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 K,
        ((F (2 ^ k * m) 3 : ℝ) - (F (2 ^ k * m) 2 : ℝ)) /
          ((2 ^ k * m : ℝ) ^ 2) := by
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le j), hj⟩
    · intro j₁ _ j₂ _ h
      exact Nat.succ.inj h
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.2 (by omega), Nat.sub_add_cancel hk.1⟩
    · intro _ _; rfl
  rw [← hTele, ← hBij]
  exact hSumRange

theorem dyadic_telescoping_divergence {m : ℕ} (hm : 3 ≤ m)
    (hZero : Tendsto (fun k : ℕ => ρ (2 ^ k * m) 2) atTop (nhds 0)) :
    (∀ K : ℕ, ρ m 2 / ρ (2 ^ K * m) 2 ≤
      ∏ k ∈ Finset.Icc 1 K, (F (2 ^ k * m) 3 : ℝ) / (F (2 ^ k * m) 2 : ℝ)) ∧
    Tendsto (fun K : ℕ =>
      ∏ k ∈ Finset.Icc 1 K, (F (2 ^ k * m) 3 : ℝ) / (F (2 ^ k * m) 2 : ℝ)) atTop atTop ∧
    Tendsto (fun K : ℕ =>
      ∑ k ∈ Finset.Icc 1 K, ((F (2 ^ k * m) 3 : ℝ) - (F (2 ^ k * m) 2 : ℝ)) /
        (F (2 ^ k * m) 2 : ℝ)) atTop atTop := by
  have hF2_pos : ∀ k : ℕ, (0 : ℝ) < (F (2 ^ k * m) 2 : ℝ) := by
    intro k
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hn : 3 ≤ 2 ^ k * m := by nlinarith
    exact_mod_cast (by have := three_le_F hn (by omega : 2 ≤ 2); omega : 0 < F (2 ^ k * m) 2)
  have hρ_pos : ∀ k : ℕ, 0 < ρ (2 ^ k * m) 2 := by
    intro k
    unfold ρ
    have hf := hF2_pos k
    have hpow : (0 : ℝ) < ((2 ^ k * m : ℕ) : ℝ) := by
      exact_mod_cast (by positivity : 0 < 2 ^ k * m)
    positivity
  have hProdBound : ∀ K : ℕ, ρ m 2 / ρ (2 ^ K * m) 2 ≤
      ∏ k ∈ Finset.Icc 1 K, (F (2 ^ k * m) 3 : ℝ) / (F (2 ^ k * m) 2 : ℝ) := by
    intro K
    have hStep : ∀ j : ℕ,
        ρ (2 ^ j * m) 2 / ρ (2 ^ (j + 1) * m) 2 ≤
          (F (2 ^ (j + 1) * m) 3 : ℝ) / (F (2 ^ (j + 1) * m) 2 : ℝ) := by
      intro j
      have hD : (4 : ℝ) * (F (2 ^ j * m) 2 : ℝ) ≤ (F (2 ^ (j + 1) * m) 3 : ℝ) := by
        have := dyadic_doubling_bound.1 (2 ^ j * m)
        have hMul : 2 * (2 ^ j * m) = 2 ^ (j + 1) * m := by ring
        rw [hMul] at this
        exact_mod_cast this
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hRatio_eq :
          ρ (2 ^ j * m) 2 / ρ (2 ^ (j + 1) * m) 2 =
            4 * (F (2 ^ j * m) 2 : ℝ) / (F (2 ^ (j + 1) * m) 2 : ℝ) := by
        unfold ρ
        push_cast
        have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
        have h20 : ((2 : ℝ) ^ j) ≠ 0 := by positivity
        have hF0 : (F (2 ^ (j + 1) * m) 2 : ℝ) ≠ 0 := (hF2_pos (j + 1)).ne'
        field_simp [hm0, h20, hF0]
        ring
      rw [hRatio_eq]
      exact div_le_div_of_nonneg_right hD (hF2_pos (j + 1)).le
    have hProdRange :
        ∏ j ∈ Finset.range K, (ρ (2 ^ j * m) 2 / ρ (2 ^ (j + 1) * m) 2) ≤
          ∏ j ∈ Finset.range K, (F (2 ^ (j + 1) * m) 3 : ℝ) / (F (2 ^ (j + 1) * m) 2 : ℝ) :=
      range_prod_le K (fun j => div_nonneg (hρ_pos j).le (hρ_pos (j + 1)).le) hStep
    have hTele :
        ∏ j ∈ Finset.range K, (ρ (2 ^ j * m) 2 / ρ (2 ^ (j + 1) * m) 2) =
          ρ m 2 / ρ (2 ^ K * m) 2 := by
      have h' := range_prod_div_tele (fun j => (hρ_pos j).ne') K
      simpa [pow_zero, one_mul] using h'
    have hBij :
        ∏ j ∈ Finset.range K, (F (2 ^ (j + 1) * m) 3 : ℝ) / (F (2 ^ (j + 1) * m) 2 : ℝ) =
          ∏ k ∈ Finset.Icc 1 K, (F (2 ^ k * m) 3 : ℝ) / (F (2 ^ k * m) 2 : ℝ) := by
      refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le j), hj⟩
      · intro j₁ _ j₂ _ h; exact Nat.succ.inj h
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.2 (by omega), Nat.sub_add_cancel hk.1⟩
      · intro _ _; rfl
    rw [← hTele, ← hBij]
    exact hProdRange
  have hρm_pos : 0 < ρ m 2 := by simpa [pow_zero, one_mul] using hρ_pos 0
  have hRatioTend : Tendsto (fun K : ℕ => ρ m 2 / ρ (2 ^ K * m) 2) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro C
    have hε : 0 < ρ m 2 / max C 1 := by positivity
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hZero (ρ m 2 / max C 1) hε
    rw [Filter.eventually_atTop]
    refine ⟨K₀, fun K hK => ?_⟩
    have hdist := hK₀ K hK
    rw [Real.dist_eq, sub_zero, abs_of_pos (hρ_pos K)] at hdist
    have h1 : C ≤ max C 1 := le_max_left _ _
    have h2 : max C 1 ≤ ρ m 2 / ρ (2 ^ K * m) 2 := by
      rw [le_div_iff₀ (hρ_pos K)]
      have hMax_pos : 0 < max C 1 := by positivity
      calc max C 1 * ρ (2 ^ K * m) 2
          ≤ max C 1 * (ρ m 2 / max C 1) :=
            mul_le_mul_of_nonneg_left hdist.le hMax_pos.le
        _ = ρ m 2 := mul_div_cancel₀ _ hMax_pos.ne'
    exact h1.trans h2
  have hProdTend : Tendsto (fun K : ℕ =>
      ∏ k ∈ Finset.Icc 1 K, (F (2 ^ k * m) 3 : ℝ) / (F (2 ^ k * m) 2 : ℝ)) atTop atTop :=
    tendsto_atTop_mono hProdBound hRatioTend
  have hSumTend : Tendsto (fun K : ℕ =>
      ∑ k ∈ Finset.Icc 1 K, ((F (2 ^ k * m) 3 : ℝ) - (F (2 ^ k * m) 2 : ℝ)) /
        (F (2 ^ k * m) 2 : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro C
    obtain ⟨K₀, hK₀⟩ := (Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hProdTend (Real.exp C)))
    rw [Filter.eventually_atTop]
    refine ⟨K₀, fun K hK => ?_⟩
    have hExpC_le := hK₀ K hK
    have hProd_le_exp :
        ∏ k ∈ Finset.Icc 1 K, (F (2 ^ k * m) 3 : ℝ) / (F (2 ^ k * m) 2 : ℝ) ≤
          Real.exp (∑ k ∈ Finset.Icc 1 K,
            ((F (2 ^ k * m) 3 : ℝ) - (F (2 ^ k * m) 2 : ℝ)) / (F (2 ^ k * m) 2 : ℝ)) := by
      rw [Real.exp_sum]
      have hRange_eq_Icc : ∀ (f : ℕ → ℝ),
          ∏ k ∈ Finset.Icc 1 K, f k = ∏ j ∈ Finset.range K, f (j + 1) := by
        intro f
        symm
        refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le j), hj⟩
        · intro _ _ _ _ h; exact Nat.succ.inj h
        · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.2 (by omega), Nat.sub_add_cancel hk.1⟩
        · intro _ _; rfl
      rw [hRange_eq_Icc, hRange_eq_Icc]
      refine range_prod_le K (fun j => div_nonneg (by positivity) (hF2_pos (j + 1)).le) (fun j => ?_)
      have hk0 : (F (2 ^ (j + 1) * m) 2 : ℝ) ≠ 0 := (hF2_pos (j + 1)).ne'
      have hAdd :
          ((F (2 ^ (j + 1) * m) 3 : ℝ) - (F (2 ^ (j + 1) * m) 2 : ℝ)) /
              (F (2 ^ (j + 1) * m) 2 : ℝ) + 1 =
            (F (2 ^ (j + 1) * m) 3 : ℝ) / (F (2 ^ (j + 1) * m) 2 : ℝ) := by
        field_simp [hk0]; ring
      rw [← hAdd]
      exact Real.add_one_le_exp _
    exact Real.exp_le_exp.1 (hExpC_le.trans hProd_le_exp)
  exact ⟨hProdBound, hProdTend, hSumTend⟩

end TrackB_DyadicDoubling

section TrackC_TriangleOverlap

open Classical

private lemma nclique3_pair_adj {V : Type} [DecidableEq V] {H : SimpleGraph V}
    {t : Finset V} (ht : H.IsNClique 3 t) {p : Finset V} (hp_sub : p ⊆ t) (hp_card : p.card = 2) :
    ∃ a b : V, a ≠ b ∧ p = {a, b} ∧ H.Adj a b := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hp_card
  exact ⟨a, b, hab, rfl, ht.1 (hp_sub (by simp)) (hp_sub (by simp)) hab⟩

theorem triangle_overlap_max_deg_three {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hAdm : IsAdmissibleOn 3 H)
    (t : {t : Finset V // H.IsNClique 3 t}) :
    open Classical in (triangleOverlapGraph H).degree t ≤ 3 := by
  let D := triangleOverlapGraph H
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let φ : {t' : Finset V // H.IsNClique 3 t'} → Finset V := fun t' => t.1 ∩ t'.1
  have hMaps : ∀ t' ∈ D.neighborFinset t, φ t' ∈ t.1.powersetCard 2 := by
    intro t' ht'
    rw [SimpleGraph.mem_neighborFinset] at ht'
    exact Finset.mem_powersetCard.2 ⟨Finset.inter_subset_left, ht'⟩
  have hInj : Set.InjOn φ (D.neighborFinset t) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at ht₁ ht₂
    have hsub1 : φ t₁ ⊆ t.1 := Finset.inter_subset_left
    obtain ⟨a, b, hab, hp_eq, habAdj⟩ := nclique3_pair_adj t.2 hsub1 ht₁
    have hMemTri : ∀ s : {s : Finset V // H.IsNClique 3 s},
        φ t₁ ⊆ s.1 → s.1 ∈ trianglesContaining H s(a, b) := by
      intro s hps
      simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
        Finset.mem_sym2_iff, Sym2.mem_iff]
      refine ⟨s.2, fun w hw => ?_⟩
      rcases hw with rfl | rfl <;> exact hps (by rw [hp_eq]; simp)
    have ht_in : t.1 ∈ trianglesContaining H s(a, b) := hMemTri t hsub1
    have ht₁_in : t₁.1 ∈ trianglesContaining H s(a, b) :=
      hMemTri t₁ Finset.inter_subset_right
    have ht₂_in : t₂.1 ∈ trianglesContaining H s(a, b) :=
      hMemTri t₂ (heq.symm ▸ Finset.inter_subset_right)
    have hEdgeIn : s(a, b) ∈ H.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using habAdj
    have hCardLe2 : (trianglesContaining H s(a, b)).card ≤ 2 := hAdm.2 s(a, b) hEdgeIn
    have hne1 : t₁.1 ≠ t.1 := fun h => D.loopless.irrefl t (Subtype.ext h.symm ▸ ht₁)
    have hne2 : t₂.1 ≠ t.1 := fun h => D.loopless.irrefl t (Subtype.ext h.symm ▸ ht₂)
    by_contra hne12
    have hne12' : t₁.1 ≠ t₂.1 := fun h => hne12 (Subtype.ext h)
    have h3 : ({t.1, t₁.1, t₂.1} : Finset (Finset V)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne1.symm, hne2.symm]),
        Finset.card_insert_of_notMem (by simp [hne12']), Finset.card_singleton]
    have hsub3 : ({t.1, t₁.1, t₂.1} : Finset (Finset V)) ⊆ trianglesContaining H s(a, b) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact ht_in
      · rcases Finset.mem_insert.1 hx' with rfl | hx''
        · exact ht₁_in
        · rw [Finset.mem_singleton] at hx''; rw [hx'']; exact ht₂_in
    have hle := (h3 ▸ Finset.card_le_card hsub3).trans hCardLe2
    omega
  have hPow : (t.1.powersetCard 2).card = 3 := by
    rw [Finset.card_powersetCard, t.2.card_eq]
    decide
  exact (Finset.card_le_card_of_injOn φ hMaps hInj).trans hPow.le

theorem triangle_overlap_k3_forces_k4 {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hAdm : IsAdmissibleOn 3 H)
    (t₁ t₂ t₃ : {t : Finset V // H.IsNClique 3 t})
    (h12 : (triangleOverlapGraph H).Adj t₁ t₂)
    (h23 : (triangleOverlapGraph H).Adj t₂ t₃)
    (h13 : (triangleOverlapGraph H).Adj t₁ t₃) :
    open Classical in
    ∃ t₄ : {t : Finset V // H.IsNClique 3 t},
      t₄ ≠ t₁ ∧ t₄ ≠ t₂ ∧ t₄ ≠ t₃ ∧
      (triangleOverlapGraph H).Adj t₁ t₄ ∧
      (triangleOverlapGraph H).Adj t₂ t₄ ∧
      (triangleOverlapGraph H).Adj t₃ t₄ ∧
      ∀ x ∈ ({t₁, t₂, t₃, t₄} : Finset {t : Finset V // H.IsNClique 3 t}),
        ∀ y : {t : Finset V // H.IsNClique 3 t},
          (triangleOverlapGraph H).Adj x y →
            y ∈ ({t₁, t₂, t₃, t₄} : Finset {t : Finset V // H.IsNClique 3 t}) := by
  let D := triangleOverlapGraph H
  have hne12 : t₁ ≠ t₂ := h12.ne
  have hne23 : t₂ ≠ t₃ := h23.ne
  have hne13 : t₁ ≠ t₃ := h13.ne
  let p₁₂ := t₁.1 ∩ t₂.1
  let p₁₃ := t₁.1 ∩ t₃.1
  have hp_ne : p₁₂ ≠ p₁₃ := by
    intro heq
    obtain ⟨a, b, hab, hp_eq, habAdj⟩ :=
      nclique3_pair_adj t₁.2 Finset.inter_subset_left h12
    have hMemTri : ∀ s : {s : Finset V // H.IsNClique 3 s},
        p₁₂ ⊆ s.1 → s.1 ∈ trianglesContaining H s(a, b) := by
      intro s hps
      have hp_eq' : p₁₂ = {a, b} := hp_eq
      simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
        Finset.mem_sym2_iff, Sym2.mem_iff]
      refine ⟨s.2, fun w hw => ?_⟩
      rcases hw with rfl | rfl <;> exact hps (by rw [hp_eq']; simp)
    have h3_sub : ({t₁.1, t₂.1, t₃.1} : Finset (Finset V)) ⊆ trianglesContaining H s(a, b) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact hMemTri t₁ Finset.inter_subset_left
      · rcases Finset.mem_insert.1 hx' with rfl | hx''
        · exact hMemTri t₂ Finset.inter_subset_right
        · rw [Finset.mem_singleton] at hx''; rw [hx'']
          exact hMemTri t₃ (heq ▸ Finset.inter_subset_right)
    have h3_card : ({t₁.1, t₂.1, t₃.1} : Finset (Finset V)).card = 3 := by
      have hn12 : t₁.1 ≠ t₂.1 := fun h => hne12 (Subtype.ext h)
      have hn13 : t₁.1 ≠ t₃.1 := fun h => hne13 (Subtype.ext h)
      have hn23 : t₂.1 ≠ t₃.1 := fun h => hne23 (Subtype.ext h)
      rw [Finset.card_insert_of_notMem (by simp [hn12, hn13]),
        Finset.card_insert_of_notMem (by simp [hn23]), Finset.card_singleton]
    have hEdgeIn : s(a, b) ∈ H.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using habAdj
    have hle := (h3_card ▸ Finset.card_le_card h3_sub).trans (hAdm.2 s(a, b) hEdgeIn)
    omega
  have hp12_card : p₁₂.card = 2 := h12
  have hp13_card : p₁₃.card = 2 := h13
  have hp_union_sub : p₁₂ ∪ p₁₃ ⊆ t₁.1 :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hp_union_ge : 3 ≤ (p₁₂ ∪ p₁₃).card := by
    have hss : p₁₂ ⊂ p₁₂ ∪ p₁₃ := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun h => ?_⟩
      have hEq : p₁₂ ∪ p₁₃ = p₁₂ := h.symm
      exact hp_ne (Finset.eq_of_subset_of_card_le
        (Finset.subset_union_right.trans hEq.subset) (by omega)).symm
    have := Finset.card_lt_card hss
    omega
  have hp_union_card : (p₁₂ ∪ p₁₃).card = 3 :=
    le_antisymm ((Finset.card_le_card hp_union_sub).trans t₁.2.card_eq.le) hp_union_ge
  have hp_inter_card : (p₁₂ ∩ p₁₃).card = 1 := by
    have h := Finset.card_inter_add_card_union p₁₂ p₁₃
    omega
  have hp_sdiff12_card : (p₁₂ \ p₁₃).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter p₁₂ p₁₃
    omega
  have hp_sdiff13_card : (p₁₃ \ p₁₂).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter p₁₃ p₁₂
    rw [Finset.inter_comm] at h
    omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp_inter_card
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.1 hp_sdiff12_card
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.1 hp_sdiff13_card
  have ha12 : a ∈ p₁₂ := (Finset.mem_inter.1 (ha_eq ▸ Finset.mem_singleton_self a)).1
  have ha13 : a ∈ p₁₃ := (Finset.mem_inter.1 (ha_eq ▸ Finset.mem_singleton_self a)).2
  have hb12 : b ∈ p₁₂ := (Finset.mem_sdiff.1 (hb_eq ▸ Finset.mem_singleton_self b)).1
  have hb_not13 : b ∉ p₁₃ := (Finset.mem_sdiff.1 (hb_eq ▸ Finset.mem_singleton_self b)).2
  have hc13 : c ∈ p₁₃ := (Finset.mem_sdiff.1 (hc_eq ▸ Finset.mem_singleton_self c)).1
  have hc_not12 : c ∉ p₁₂ := (Finset.mem_sdiff.1 (hc_eq ▸ Finset.mem_singleton_self c)).2
  have hab : a ≠ b := fun h => hb_not13 (h ▸ ha13)
  have hac : a ≠ c := fun h => hc_not12 (h ▸ ha12)
  have hbc : b ≠ c := fun h => hc_not12 (h ▸ hb12)
  have ha_t1 : a ∈ t₁.1 := (Finset.mem_inter.1 ha12).1
  have ha_t2 : a ∈ t₂.1 := (Finset.mem_inter.1 ha12).2
  have ha_t3 : a ∈ t₃.1 := (Finset.mem_inter.1 ha13).2
  have hb_t1 : b ∈ t₁.1 := (Finset.mem_inter.1 hb12).1
  have hb_t2 : b ∈ t₂.1 := (Finset.mem_inter.1 hb12).2
  have hb_not_t3 : b ∉ t₃.1 := fun h => hb_not13 (Finset.mem_inter.2 ⟨hb_t1, h⟩)
  have hc_t1 : c ∈ t₁.1 := (Finset.mem_inter.1 hc13).1
  have hc_t3 : c ∈ t₃.1 := (Finset.mem_inter.1 hc13).2
  have hc_not_t2 : c ∉ t₂.1 := fun h => hc_not12 (Finset.mem_inter.2 ⟨hc_t1, h⟩)
  have ht2_sdiff : (t₂.1 \ {a, b}).card = 1 := by
    have hsub : ({a, b} : Finset V) ⊆ t₂.1 := by
      intro w hw; rcases Finset.mem_insert.1 hw with rfl | hw'
      · exact ha_t2
      · rw [Finset.mem_singleton] at hw'; rw [hw']; exact hb_t2
    rw [Finset.card_sdiff_of_subset hsub, t₂.2.card_eq, Finset.card_pair hab]
  have ht3_sdiff : (t₃.1 \ {a, c}).card = 1 := by
    have hsub : ({a, c} : Finset V) ⊆ t₃.1 := by
      intro w hw; rcases Finset.mem_insert.1 hw with rfl | hw'
      · exact ha_t3
      · rw [Finset.mem_singleton] at hw'; rw [hw']; exact hc_t3
    rw [Finset.card_sdiff_of_subset hsub, t₃.2.card_eq, Finset.card_pair hac]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.1 ht2_sdiff
  obtain ⟨d', hd'_eq⟩ := Finset.card_eq_one.1 ht3_sdiff
  have hd_mem : d ∈ t₂.1 \ {a, b} := hd_eq ▸ Finset.mem_singleton_self d
  have hd'_mem : d' ∈ t₃.1 \ {a, c} := hd'_eq ▸ Finset.mem_singleton_self d'
  have hd_t2 : d ∈ t₂.1 := (Finset.mem_sdiff.1 hd_mem).1
  have hda : d ≠ a := by intro h; exact (Finset.mem_sdiff.1 hd_mem).2 (by simp [h])
  have hdb : d ≠ b := by intro h; exact (Finset.mem_sdiff.1 hd_mem).2 (by simp [h])
  have hdc : d ≠ c := fun h => hc_not_t2 (h ▸ hd_t2)
  have hd'_t3 : d' ∈ t₃.1 := (Finset.mem_sdiff.1 hd'_mem).1
  have hd'a : d' ≠ a := by intro h; exact (Finset.mem_sdiff.1 hd'_mem).2 (by simp [h])
  have hd'c : d' ≠ c := by intro h; exact (Finset.mem_sdiff.1 hd'_mem).2 (by simp [h])
  have hd'b : d' ≠ b := fun h => hb_not_t3 (h ▸ hd'_t3)
  have ht2_eq : t₂.1 = {a, b, d} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_cases hwa : w = a
      · exact Or.inl hwa
      · by_cases hwb : w = b
        · exact Or.inr (Or.inl hwb)
        · have hw_s : w ∈ t₂.1 \ {a, b} := Finset.mem_sdiff.2 ⟨hw, by simp [hwa, hwb]⟩
          rw [hd_eq, Finset.mem_singleton] at hw_s
          exact Or.inr (Or.inr hw_s)
    · rintro (rfl | rfl | rfl) <;> assumption
  have ht3_eq : t₃.1 = {a, c, d'} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_cases hwa : w = a
      · exact Or.inl hwa
      · by_cases hwc : w = c
        · exact Or.inr (Or.inl hwc)
        · have hw_s : w ∈ t₃.1 \ {a, c} := Finset.mem_sdiff.2 ⟨hw, by simp [hwa, hwc]⟩
          rw [hd'_eq, Finset.mem_singleton] at hw_s
          exact Or.inr (Or.inr hw_s)
    · rintro (rfl | rfl | rfl) <;> assumption
  have hdd' : d = d' := by
    by_contra hne
    have hsub_a : t₂.1 ∩ t₃.1 ⊆ {a} := by
      intro w hw
      rw [Finset.mem_inter, ht2_eq, ht3_eq] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw.1 with rfl | rfl | rfl <;> rcases hw.2 with h | h | h
      · rfl
      · exact absurd h hac
      · exact absurd h hd'a.symm
      · exact absurd h hab.symm
      · exact absurd h hbc
      · exact absurd h hd'b.symm
      · exact absurd h hda
      · exact absurd h hdc
      · exact absurd h hne
    have hle1 : (t₂.1 ∩ t₃.1).card ≤ 1 := (Finset.card_le_card hsub_a).trans (Finset.card_singleton a).le
    have h2 : (t₂.1 ∩ t₃.1).card = 2 := h23
    omega
  have hd_t3 : d ∈ t₃.1 := hdd' ▸ hd'_t3
  let t₄_set : Finset V := {b, c, d}
  have ht₄_clique : H.IsNClique 3 t₄_set := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      dsimp only [t₄_set] at hx hy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact t₁.2.1 hb_t1 hc_t1 hbc
      · exact t₂.2.1 hb_t2 hd_t2 hdb.symm
      · exact t₁.2.1 hc_t1 hb_t1 hbc.symm
      · exact absurd rfl hxy
      · exact t₃.2.1 hc_t3 hd_t3 hdc.symm
      · exact t₂.2.1 hd_t2 hb_t2 hdb
      · exact t₃.2.1 hd_t3 hc_t3 hdc
      · exact absurd rfl hxy
    · rw [Finset.card_insert_of_notMem (by simp [hbc, hdb.symm]),
        Finset.card_insert_of_notMem (by simp [hdc.symm]), Finset.card_singleton]
  let t₄ : {t : Finset V // H.IsNClique 3 t} := ⟨t₄_set, ht₄_clique⟩
  have ha_not_t4 : a ∉ t₄.1 := by simp [t₄, t₄_set, hab, hac, hda.symm]
  have hne41 : t₄ ≠ t₁ := fun h => ha_not_t4 (h ▸ ha_t1)
  have hne42 : t₄ ≠ t₂ := fun h => ha_not_t4 (h ▸ ha_t2)
  have hne43 : t₄ ≠ t₃ := fun h => ha_not_t4 (h ▸ ha_t3)
  have ht1_eq : t₁.1 = {a, b, c} := by
    have hsub : ({a, b, c} : Finset V) ⊆ t₁.1 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [t₁.2.card_eq, hcard])).symm
  have h14 : D.Adj t₁ t₄ := by
    change (t₁.1 ∩ t₄.1).card = 2
    have hEq : t₁.1 ∩ t₄.1 = {b, c} := by
      ext w
      rw [Finset.mem_inter, ht1_eq]
      dsimp only [t₄, t₄_set]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw1, hw2⟩
        rcases hw1 with hw1 | hw1 | hw1 <;> rcases hw2 with hw2 | hw2 | hw2 <;>
          simp_all
      · rintro (rfl | rfl) <;> simp
    rw [hEq, Finset.card_pair hbc]
  have h24 : D.Adj t₂ t₄ := by
    change (t₂.1 ∩ t₄.1).card = 2
    have hEq : t₂.1 ∩ t₄.1 = {b, d} := by
      ext w
      rw [Finset.mem_inter, ht2_eq]
      dsimp only [t₄, t₄_set]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw1, hw2⟩
        rcases hw1 with hw1 | hw1 | hw1 <;> rcases hw2 with hw2 | hw2 | hw2 <;>
          simp_all
      · rintro (rfl | rfl) <;> simp
    rw [hEq, Finset.card_pair hdb.symm]
  have h34 : D.Adj t₃ t₄ := by
    change (t₃.1 ∩ t₄.1).card = 2
    have hEq : t₃.1 ∩ t₄.1 = {c, d} := by
      ext w
      rw [Finset.mem_inter, ht3_eq, ← hdd']
      dsimp only [t₄, t₄_set]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw1, hw2⟩
        rcases hw1 with hw1 | hw1 | hw1 <;> rcases hw2 with hw2 | hw2 | hw2 <;>
          simp_all
      · rintro (rfl | rfl) <;> simp
    rw [hEq, Finset.card_pair hdc.symm]
  refine ⟨t₄, hne41, hne42, hne43, h14, h24, h34, fun x hx y hxy => ?_⟩
  let C : Finset {t : Finset V // H.IsNClique 3 t} := {t₁, t₂, t₃, t₄}
  have hC_card : C.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne41.symm]),
      Finset.card_insert_of_notMem (by simp [hne23, hne42.symm]),
      Finset.card_insert_of_notMem (by simp [hne43.symm]),
      Finset.card_singleton]
  have hSubN : C.erase x ⊆ D.neighborFinset x := by
    intro z hz
    rw [Finset.mem_erase] at hz
    rw [SimpleGraph.mem_neighborFinset]
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx hz
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hz.2 with rfl | rfl | rfl | rfl
    · exact absurd rfl hz.1
    · exact h12
    · exact h13
    · exact h14
    · exact h12.symm
    · exact absurd rfl hz.1
    · exact h23
    · exact h24
    · exact h13.symm
    · exact h23.symm
    · exact absurd rfl hz.1
    · exact h34
    · exact h14.symm
    · exact h24.symm
    · exact h34.symm
    · exact absurd rfl hz.1
  have hDegLe : (D.neighborFinset x).card ≤ 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact triangle_overlap_max_deg_three H hAdm x
  have hEraseCard : (C.erase x).card = 3 := by
    rw [Finset.card_erase_of_mem hx, hC_card]
  have hEqN : C.erase x = D.neighborFinset x :=
    Finset.eq_of_subset_of_card_le hSubN (hDegLe.trans hEraseCard.ge)
  have hyN : y ∈ D.neighborFinset x := (SimpleGraph.mem_neighborFinset D x y).2 hxy
  rw [← hEqN] at hyN
  exact Finset.erase_subset x C hyN

end TrackC_TriangleOverlap

end Erdos600GlobalExtremality
