module

public import Defs
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotics and Infinitely Many Tail-Density Record Orders for Erdős #600(ii)

Unconditionally proves from stock Mathlib `v4.28.0`:
1. `e_eq_sInf_erdos600Prop`: `e(n, r) = F_r(n) + 1` matches Erdős (1987) Problem 11.
2. `three_le_F`: `3 ≤ n → 2 ≤ r → 3 ≤ F n r`.
3. `density_tendsto_zero`: `ρ_r(n) → 0` via `SimpleGraph.triangle_removal`.
4. `exists_infinitely_many_tail_record_orders`: infinitely many tail-density record orders for `ρ_2`.
-/

@[expose] public section

namespace Erdos600InducedMatching

open Filter Topology

section ThresholdEquivalence

open Classical

/-- Equivalence `e(n, r) = F_r(n) + 1` with the Erdős (1987) Problem 11 threshold. -/
theorem e_eq_sInf_erdos600Prop (n r : ℕ) (hr : 1 ≤ r) :
    e n r = sInf {k : ℕ | Erdos600Prop n k r} := by
  let S : Set ℕ := {k : ℕ | Erdos600Prop n k r}
  have hmem : F n r + 1 ∈ S := by
    intro G hcard hcov
    by_contra! hno
    have hmax : MaxTriangleMultiplicity G (r - 1) := by
      intro edge hedge
      have hlt : (trianglesContaining G edge).card < r := hno edge hedge
      omega
    have hle : G.edgeFinset.card ≤ F n r := card_le_F ⟨hcov, hmax⟩
    omega
  have hle_all : ∀ k ∈ S, F n r + 1 ≤ k := by
    intro k hk
    obtain ⟨G, hAdm, hExt⟩ := F_spec n r
    by_contra! hlt
    have hk_le : k ≤ G.edgeFinset.card := by omega
    obtain ⟨edge, hedge, hge⟩ := hk G hk_le hAdm.1
    have hle := hAdm.2 edge hedge
    omega
  exact le_antisymm (hle_all (sInf S) (Nat.sInf_mem ⟨F n r + 1, hmem⟩)) (Nat.sInf_le hmem)

end ThresholdEquivalence

section LowerConstruction

open Classical

/-- For `n ≥ 3` and `r ≥ 2`, `K_3` on `3` vertices gives `F n r ≥ 3`. -/
lemma three_le_F {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) : 3 ≤ F n r := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  have hAdm3 : Admissible K3 2 := by
    constructor
    · intro e _he
      induction e using Sym2.ind with | _ a b =>
      have hc : ({0, 1, 2} : Finset (Fin 3)) ∈ trianglesContaining K3 s(a, b) := by
        simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
          SimpleGraph.is3Clique_triple_iff, Finset.mem_sym2_iff, Sym2.mem_iff]
        refine ⟨⟨by simp [K3], by simp [K3], by simp [K3]⟩, ?_⟩
        intro z _
        fin_cases z <;> simp
      exact ⟨{0, 1, 2}, hc⟩
    · intro e _he
      induction e using Sym2.ind with | _ a b =>
      have hsub : trianglesContaining K3 s(a, b) ⊆ {({0, 1, 2} : Finset (Fin 3))} := by
        intro t ht
        simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
          SimpleGraph.isNClique_iff] at ht
        rw [Finset.mem_singleton]
        have h1 : t ⊆ ({0, 1, 2} : Finset (Fin 3)) := by
          intro x _
          fin_cases x <;> simp
        have h2 : ({0, 1, 2} : Finset (Fin 3)).card ≤ t.card := by
          rw [ht.1.2, Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
        exact Finset.eq_of_subset_of_card_le h1 h2
      calc (trianglesContaining K3 s(a, b)).card
          ≤ ({({0, 1, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3))).card :=
            Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
  have hcard3 : K3.edgeFinset.card = 3 := by
    have hset : K3.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp [K3]
    rw [hset]
    refine Finset.card_eq_three.2 ⟨s(0, 1), s(0, 2), s(1, 2), ?_, ?_, ?_, rfl⟩
    · intro h; simp at h
    · intro h; simp at h
    · intro h; simp at h
  have h3_le_F3 : 3 ≤ F 3 2 := by
    have hdec_eq : K3.edgeFinset.card =
        (@SimpleGraph.edgeFinset (Fin 3) K3
          (@SimpleGraph.fintypeEdgeSet (Fin 3) K3 Sym2.instFintype (Classical.decRel K3.Adj))).card := by
      refine Finset.card_bij (fun e _ => e) ?_ (fun _ _ _ _ h => h) ?_
      · intro e he; simpa only [SimpleGraph.mem_edgeFinset] using he
      · intro e he; exact ⟨e, by simpa only [SimpleGraph.mem_edgeFinset] using he, rfl⟩
    calc 3 = K3.edgeFinset.card := hcard3.symm
      _ = (@SimpleGraph.edgeFinset (Fin 3) K3
            (@SimpleGraph.fintypeEdgeSet (Fin 3) K3 Sym2.instFintype (Classical.decRel K3.Adj))).card :=
          hdec_eq
      _ ≤ F 3 2 := card_le_F hAdm3
  exact h3_le_F3.trans ((F_mono_n hn).trans (F_mono_r hr))

end LowerConstruction

section UpperRemoval

open Classical

private lemma sum_edges_in_triangles_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    3 * (G.cliqueFinset 3).card = ∑ e ∈ G.edgeFinset, (trianglesContaining G e).card := by
  have htri_edges : ∀ t ∈ G.cliqueFinset 3,
      (G.edgeFinset.filter (fun e => e ∈ t.sym2)).card = 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
      SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
    have hset : G.edgeFinset.filter (fun e => e ∈ ({a, b, c} : Finset (Fin n)).sym2) =
        {s(a, b), s(a, c), s(b, c)} := by
      ext e
      induction e using Sym2.ind with | _ x y =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Finset.mem_sym2_iff, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxy, hsub⟩
        have hne : x ≠ y := hxy.ne
        rcases hsub x (Or.inl rfl) with rfl | rfl | rfl <;>
          rcases hsub y (Or.inr rfl) with rfl | rfl | rfl
        all_goals try exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr Sym2.eq_swap)
      · rintro (h | h | h) <;> rw [Sym2.eq_iff] at h <;>
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hab, fun z hz => by rcases hz with rfl | rfl <;> simp⟩
        · exact ⟨hab.symm, fun z hz => by rcases hz with rfl | rfl <;> simp⟩
        · exact ⟨hac, fun z hz => by rcases hz with rfl | rfl <;> simp⟩
        · exact ⟨hac.symm, fun z hz => by rcases hz with rfl | rfl <;> simp⟩
        · exact ⟨hbc, fun z hz => by rcases hz with rfl | rfl <;> simp⟩
        · exact ⟨hbc.symm, fun z hz => by rcases hz with rfl | rfl <;> simp⟩
    rw [hset]
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
      simp [hab.ne, hac.ne, hbc.ne]
  calc 3 * (G.cliqueFinset 3).card
      = ∑ _t ∈ G.cliqueFinset 3, 3 := by simp [mul_comm]
    _ = ∑ t ∈ G.cliqueFinset 3, (G.edgeFinset.filter (fun e => e ∈ t.sym2)).card :=
        Finset.sum_congr rfl (fun t ht => (htri_edges t ht).symm)
    _ = ∑ t ∈ G.cliqueFinset 3, ∑ e ∈ G.edgeFinset, (if e ∈ t.sym2 then 1 else 0) := by
        simp_rw [Finset.card_filter]
    _ = ∑ e ∈ G.edgeFinset, ∑ t ∈ G.cliqueFinset 3, (if e ∈ t.sym2 then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ e ∈ G.edgeFinset, (trianglesContaining G e).card := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [trianglesContaining, Finset.card_filter]

private lemma three_mul_cliqueFinset_le {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hMax : MaxTriangleMultiplicity G (r - 1)) :
    3 * (G.cliqueFinset 3).card ≤ (r - 1) * G.edgeFinset.card := by
  calc 3 * (G.cliqueFinset 3).card
      = ∑ e ∈ G.edgeFinset, (trianglesContaining G e).card := sum_edges_in_triangles_eq G
    _ ≤ ∑ _e ∈ G.edgeFinset, (r - 1) := Finset.sum_le_sum fun e he => hMax e he
    _ = (r - 1) * G.edgeFinset.card := by simp [mul_comm]

private lemma card_edgeFinset_le_three_mul_cliqueFinset {n : ℕ} {G : SimpleGraph (Fin n)}
    (hCov : IsTriangleCovered G) :
    G.edgeFinset.card ≤ 3 * (G.cliqueFinset 3).card := by
  calc G.edgeFinset.card
      = ∑ _e ∈ G.edgeFinset, 1 := by simp
    _ ≤ ∑ e ∈ G.edgeFinset, (trianglesContaining G e).card :=
        Finset.sum_le_sum fun e he => Finset.card_pos.2 (hCov e he)
    _ = 3 * (G.cliqueFinset 3).card := (sum_edges_in_triangles_eq G).symm

private lemma card_cliqueFinset_le_mul_sdiff {n r : ℕ} {G G' : SimpleGraph (Fin n)}
    [d' : DecidableRel G'.Adj] (hle : G' ≤ G) (hcf : G'.CliqueFree 3)
    (hMax : MaxTriangleMultiplicity G (r - 1)) :
    (G.cliqueFinset 3).card ≤
      (r - 1) * (G.edgeFinset.card -
        (@SimpleGraph.edgeFinset (Fin n) G' (@SimpleGraph.fintypeEdgeSet _ G' Sym2.instFintype d')).card) := by
  let E' := @SimpleGraph.edgeFinset (Fin n) G' (@SimpleGraph.fintypeEdgeSet _ G' Sym2.instFintype d')
  have hsubE : E' ⊆ G.edgeFinset := by
    intro e he
    dsimp only [E'] at he
    have he' : e ∈ G'.edgeSet := by simpa only [SimpleGraph.mem_edgeFinset] using he
    exact SimpleGraph.mem_edgeFinset.2 (SimpleGraph.edgeSet_mono hle he')
  rw [← Finset.card_sdiff_of_subset hsubE]
  calc (G.cliqueFinset 3).card
      = ∑ _t ∈ G.cliqueFinset 3, 1 := by simp
    _ ≤ ∑ t ∈ G.cliqueFinset 3, ((G.edgeFinset \ E').filter (fun e => e ∈ t.sym2)).card := by
        refine Finset.sum_le_sum fun t ht => ?_
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
          SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
        have hnot : ¬ (G'.Adj a b ∧ G'.Adj a c ∧ G'.Adj b c) :=
          fun h => hcf {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 h)
        have hex : ∃ e ∈ G.edgeFinset \ E', e ∈ ({a, b, c} : Finset (Fin n)).sym2 := by
          by_cases h1 : G'.Adj a b
          · by_cases h2 : G'.Adj a c
            · refine ⟨s(b, c), Finset.mem_sdiff.2 ⟨by simpa [SimpleGraph.mem_edgeFinset] using hbc, ?_⟩, ?_⟩
              · dsimp only [E']; simpa [SimpleGraph.mem_edgeFinset] using fun h3 => hnot ⟨h1, h2, h3⟩
              · simp [Finset.mem_sym2_iff]
            · refine ⟨s(a, c), Finset.mem_sdiff.2 ⟨by simpa [SimpleGraph.mem_edgeFinset] using hac, ?_⟩, ?_⟩
              · dsimp only [E']; simpa [SimpleGraph.mem_edgeFinset] using h2
              · simp [Finset.mem_sym2_iff]
          · refine ⟨s(a, b), Finset.mem_sdiff.2 ⟨by simpa [SimpleGraph.mem_edgeFinset] using hab, ?_⟩, ?_⟩
            · dsimp only [E']; simpa [SimpleGraph.mem_edgeFinset] using h1
            · simp [Finset.mem_sym2_iff]
        obtain ⟨e, hemem, hesym⟩ := hex
        exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨hemem, hesym⟩⟩
    _ = ∑ t ∈ G.cliqueFinset 3, ∑ e ∈ G.edgeFinset \ E', (if e ∈ t.sym2 then 1 else 0) := by
        simp_rw [Finset.card_filter]
    _ = ∑ e ∈ G.edgeFinset \ E', ∑ t ∈ G.cliqueFinset 3, (if e ∈ t.sym2 then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ e ∈ G.edgeFinset \ E', (trianglesContaining G e).card := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [trianglesContaining, Finset.card_filter]
    _ ≤ ∑ _e ∈ G.edgeFinset \ E', (r - 1) :=
        Finset.sum_le_sum fun e he => hMax e (Finset.mem_sdiff.1 he).1
    _ = (r - 1) * (G.edgeFinset \ E').card := by simp [mul_comm]

/-- Unconditional Ruzsa-Szemerédi upper bound: `ρ_r(n) → 0` for every fixed `r ≥ 2`. -/
theorem density_tendsto_zero (r : ℕ) (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ => ρ n r) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
    have : 0 < r - 1 := by omega
    exact Nat.cast_pos.2 this
  let ε : ℝ := min (1 / 2) (δ / (3 * ((r - 1 : ℕ) : ℝ)))
  have hε_pos : 0 < ε := by positivity
  have hB_pos : 0 < SimpleGraph.triangleRemovalBound ε := SimpleGraph.triangleRemovalBound_pos hε_pos
  obtain ⟨N0, hN0⟩ := exists_nat_gt (((r - 1 : ℕ) : ℝ) / (3 * SimpleGraph.triangleRemovalBound ε))
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N0 1) hn)
  have hn_gt : ((r - 1 : ℕ) : ℝ) / (3 * SimpleGraph.triangleRemovalBound ε) < (n : ℝ) :=
    hN0.trans_le (Nat.cast_le.2 (le_trans (le_max_left N0 1) hn))
  obtain ⟨G, hAdm, hExt⟩ := F_spec n r
  have h3T : 3 * (G.cliqueFinset 3).card ≤ (r - 1) * G.edgeFinset.card :=
    three_mul_cliqueFinset_le hAdm.2
  have hE_le : 2 * G.edgeFinset.card ≤ n ^ 2 := by
    have hch : G.edgeFinset.card ≤ n.choose 2 := by
      simpa using G.card_edgeFinset_le_card_choose_two
    have h2 : 2 * n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
      have h3 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      nlinarith
    omega
  have hT_lt : ((G.cliqueFinset 3).card : ℝ) <
      SimpleGraph.triangleRemovalBound ε * (Fintype.card (Fin n) : ℝ) ^ 3 := by
    rw [Fintype.card_fin]
    have h6T : 6 * (G.cliqueFinset 3).card ≤ (r - 1) * n ^ 2 := by nlinarith
    have h6TR : 6 * ((G.cliqueFinset 3).card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
      exact_mod_cast h6T
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
    have hlt_n : ((r - 1 : ℕ) : ℝ) < 3 * SimpleGraph.triangleRemovalBound ε * (n : ℝ) := by
      rw [div_lt_iff₀ (by positivity)] at hn_gt
      linarith
    calc ((G.cliqueFinset 3).card : ℝ)
        ≤ ((r - 1 : ℕ) : ℝ) / 6 * (n : ℝ) ^ 2 := by linarith
      _ < (3 * SimpleGraph.triangleRemovalBound ε * (n : ℝ)) / 6 * (n : ℝ) ^ 2 := by
          gcongr
      _ = (SimpleGraph.triangleRemovalBound ε / 2) * (n : ℝ) ^ 3 := by ring
      _ < SimpleGraph.triangleRemovalBound ε * (n : ℝ) ^ 3 := by
          have : (0 : ℝ) < SimpleGraph.triangleRemovalBound ε * (n : ℝ) ^ 3 := by positivity
          linarith
  obtain ⟨G', hle, d', hdel, hcf⟩ := SimpleGraph.triangle_removal hT_lt
  have hE_T : G.edgeFinset.card ≤ 3 * (G.cliqueFinset 3).card :=
    card_edgeFinset_le_three_mul_cliqueFinset hAdm.1
  have hT_del : (G.cliqueFinset 3).card ≤
      (r - 1) * (G.edgeFinset.card -
        (@SimpleGraph.edgeFinset (Fin n) G' (@SimpleGraph.fintypeEdgeSet _ G' Sym2.instFintype d')).card) :=
    card_cliqueFinset_le_mul_sdiff (d' := d') hle hcf hAdm.2
  let E' := @SimpleGraph.edgeFinset (Fin n) G' (@SimpleGraph.fintypeEdgeSet _ G' Sym2.instFintype d')
  have hF_le : (F n r : ℝ) ≤ 3 * ((r - 1 : ℕ) : ℝ) *
      ((G.edgeFinset.card : ℝ) - (E'.card : ℝ)) := by
    have hnat : F n r ≤ 3 * (r - 1) * (G.edgeFinset.card - E'.card) := by
      rw [← hExt]; nlinarith
    have hsub : E'.card ≤ G.edgeFinset.card := by
      refine Finset.card_le_card ?_
      intro e he
      dsimp only [E'] at he
      have he' : e ∈ G'.edgeSet := by simpa only [SimpleGraph.mem_edgeFinset] using he
      exact SimpleGraph.mem_edgeFinset.2 (SimpleGraph.edgeSet_mono hle he')
    have hcast_sub : ((G.edgeFinset.card - E'.card : ℕ) : ℝ) =
        (G.edgeFinset.card : ℝ) - (E'.card : ℝ) := by
      rw [Nat.cast_sub hsub]
    calc (F n r : ℝ)
        ≤ ((3 * (r - 1) * (G.edgeFinset.card - E'.card) : ℕ) : ℝ) := by
          exact_mod_cast hnat
      _ = 3 * ((r - 1 : ℕ) : ℝ) * ((G.edgeFinset.card : ℝ) - (E'.card : ℝ)) := by
          push_cast; rw [hcast_sub]
  have hdel' : (G.edgeFinset.card : ℝ) - (E'.card : ℝ) < ε * (n : ℝ) ^ 2 := by
    simpa [E', Fintype.card_fin] using hdel
  have hF_lt : (F n r : ℝ) < δ * (n : ℝ) ^ 2 := by
    have hε_le : ε ≤ δ / (3 * ((r - 1 : ℕ) : ℝ)) := min_le_right _ _
    calc (F n r : ℝ)
        ≤ 3 * ((r - 1 : ℕ) : ℝ) * ((G.edgeFinset.card : ℝ) - (E'.card : ℝ)) := hF_le
      _ < 3 * ((r - 1 : ℕ) : ℝ) * (ε * (n : ℝ) ^ 2) := by gcongr
      _ ≤ 3 * ((r - 1 : ℕ) : ℝ) * ((δ / (3 * ((r - 1 : ℕ) : ℝ))) * (n : ℝ) ^ 2) := by gcongr
      _ = δ * (n : ℝ) ^ 2 := by field_simp [hr1_pos.ne']
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hρ_nonneg : 0 ≤ ρ n r := by unfold ρ; positivity
  have hρ_lt : ρ n r < δ := by
    unfold ρ
    rwa [div_lt_iff₀ hn2_pos]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ_nonneg]
  exact hρ_lt

end UpperRemoval

section TailRecords

/-- Infinitely many tail-density record orders exist unconditionally for `ρ_2`. -/
theorem exists_infinitely_many_tail_record_orders :
    ∀ N : ℕ, ∃ n ≥ N, 3 ≤ n ∧ ∀ m ≥ n, ρ m 2 ≤ ρ n 2 := by
  intro N
  let N₀ : ℕ := max N 3
  have hN₀_ge3 : 3 ≤ N₀ := le_max_right N 3
  have hF_pos : (0 : ℝ) < (F N₀ 2 : ℝ) := by
    have h3 : 3 ≤ F N₀ 2 := three_le_F hN₀_ge3 le_rfl
    exact Nat.cast_pos.2 (by omega)
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.2 (by omega)
  have hρ_pos : 0 < ρ N₀ 2 := by
    unfold ρ
    positivity
  have hTend := Metric.tendsto_atTop.1 (density_tendsto_zero 2 le_rfl) (ρ N₀ 2) hρ_pos
  obtain ⟨M, hM⟩ := hTend
  let K : ℕ := max N₀ M
  have hI_nonempty : (Finset.Icc N₀ K).Nonempty :=
    ⟨N₀, Finset.mem_Icc.2 ⟨le_rfl, le_max_left N₀ M⟩⟩
  obtain ⟨n, hn_mem, hn_max⟩ :=
    Finset.exists_max_image (Finset.Icc N₀ K) (fun m => ρ m 2) hI_nonempty
  have hn_ge_N₀ : N₀ ≤ n := (Finset.mem_Icc.1 hn_mem).1
  refine ⟨n, (le_max_left N 3).trans hn_ge_N₀, hN₀_ge3.trans hn_ge_N₀, fun m hm => ?_⟩
  by_cases hmK : m ≤ K
  · exact hn_max m (Finset.mem_Icc.2 ⟨hn_ge_N₀.trans hm, hmK⟩)
  · have hmM : M ≤ m := by omega
    have hdist := hM m hmM
    have hρm_nonneg : 0 ≤ ρ m 2 := by unfold ρ; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hρm_nonneg] at hdist
    have hN₀_le : ρ N₀ 2 ≤ ρ n 2 :=
      hn_max N₀ (Finset.mem_Icc.2 ⟨le_rfl, le_max_left N₀ M⟩)
    exact hdist.le.trans hN₀_le

end TailRecords

end Erdos600InducedMatching
