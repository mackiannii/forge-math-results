module

public import Asymptotics
public import InducedMatching
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Random Vertex-Sampling Bound, Multi-Apex Extension, Telescoping Disproofs, and Two-Edge Replacement

Unconditionally proves all 7 extension theorems for Erdős #600(ii):
1. `random_vertex_sampling_bound`: `F (n + k) r * choose n 3 ≤ choose (n + k) 3 * F n r`.
2. `multi_apex_extension_admissible_and_card` (plus corollary `F_multi_apex_ge`): exact triangle
   multiplicities (`1` and `t + 1`), `F_{t+2}`-admissibility, and exact edge count
   `|E(G)| + 2 * t * ∑ |M_i|`.
3. `telescoping_ratio_identity`: `∏_{j < t} e(m, j + 3) / e(m, j + 2) = (F_m(t + 2) + 1) / (F_m(2) + 1)`.
4. `sublinear_cover_disproves_part_ii_r2`: direct `r = 2` disproof without tail-density records.
5. `generalized_fixed_r_multi_apex_disproof`: fixed-`r` disproof from any positive fraction `α > 0`.
6. `two_edge_triangle_replacement_bound`: `|E(G)| + 3 * Q ≤ F_2(n + k)`.
7. `extremizer_multi_covered_triangles_bound`: `(|E(G)| + 3 * Q) * choose n 3 ≤ choose (n + k) 3 * F_2(n)`.
-/

@[expose] public section

namespace Erdos600InducedMatching

open Filter Topology

section RandomVertexSampling

open Classical

private noncomputable def samplingSubgraph {N : ℕ} (H : SimpleGraph (Fin N)) (S : Finset (Fin N)) :
    SimpleGraph {v : Fin N // v ∈ S} where
  Adj x y := open Classical in
    ∃ t ∈ H.cliqueFinset 3, t ⊆ S ∧ x.val ∈ t ∧ y.val ∈ t ∧ x.val ≠ y.val
  symm _ _ := by
    rintro ⟨t, ht, htS, hx, hy, hne⟩
    exact ⟨t, ht, htS, hy, hx, hne.symm⟩
  loopless := ⟨by rintro _ ⟨_, _, _, _, _, hne⟩; exact hne rfl⟩

private lemma samplingSubgraph_adj_imp {N : ℕ} {H : SimpleGraph (Fin N)} {S : Finset (Fin N)}
    {x y : {v : Fin N // v ∈ S}} (h : (samplingSubgraph H S).Adj x y) : H.Adj x.val y.val := by
  obtain ⟨t, ht, -, hx, hy, hne⟩ := h
  exact (SimpleGraph.mem_cliqueFinset_iff.1 ht).1 hx hy hne

private lemma samplingSubgraph_admissible {N r : ℕ} {H : SimpleGraph (Fin N)}
    (hAdm : Admissible H r) (S : Finset (Fin N)) :
    IsAdmissibleOn r (samplingSubgraph H S) := by
  let HS := samplingSubgraph H S
  constructor
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    have hxy : HS.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
    obtain ⟨t, ht, htS, hx, hy, hne⟩ := hxy
    have ht3 := SimpleGraph.mem_cliqueFinset_iff.1 ht
    have hpair_sub : ({x.val, y.val} : Finset (Fin N)) ⊆ t := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hsdiff_card : (t \ {x.val, y.val}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hpair_sub, ht3.2, Finset.card_pair hne]
    obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.1 hsdiff_card
    have hz₀_mem : z₀ ∈ t \ {x.val, y.val} := by rw [hz₀_eq]; simp
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz₀_mem
    let z : {v : Fin N // v ∈ S} := ⟨z₀, htS hz₀_mem.1⟩
    have hxz : HS.Adj x z := ⟨t, ht, htS, hx, hz₀_mem.1, Ne.symm hz₀_mem.2.1⟩
    have hyz : HS.Adj y z := ⟨t, ht, htS, hy, hz₀_mem.1, Ne.symm hz₀_mem.2.2⟩
    refine ⟨{x, y, z}, ?_⟩
    simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.is3Clique_triple_iff, Finset.mem_sym2_iff, Sym2.mem_iff]
    exact ⟨⟨⟨t, ht, htS, hx, hy, hne⟩, hxz, hyz⟩, fun w hw => by rcases hw with rfl | rfl <;> simp⟩
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    have hxy : HS.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hxyH : H.Adj x.val y.val := samplingSubgraph_adj_imp hxy
    rw [card_trianglesContaining_eq_card_commonNeighbors HS hxy]
    have hle_common :
        (Finset.univ.filter (fun z : {v : Fin N // v ∈ S} => HS.Adj x z ∧ HS.Adj y z)).card ≤
        (Finset.univ.filter (fun w : Fin N => H.Adj x.val w ∧ H.Adj y.val w)).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro z hz
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact ⟨samplingSubgraph_adj_imp hz.1, samplingSubgraph_adj_imp hz.2⟩
      · intro z₁ _ z₂ _ h
        exact Subtype.ext h
    calc (Finset.univ.filter (fun z : {v : Fin N // v ∈ S} => HS.Adj x z ∧ HS.Adj y z)).card
        ≤ (Finset.univ.filter (fun w : Fin N => H.Adj x.val w ∧ H.Adj y.val w)).card :=
          hle_common
      _ = (trianglesContaining H s(x.val, y.val)).card :=
          (card_trianglesContaining_eq_card_commonNeighbors H hxyH).symm
      _ ≤ r - 1 := hAdm.2 s(x.val, y.val) (by simpa [SimpleGraph.mem_edgeFinset] using hxyH)

private lemma card_coveredEdges_eq_samplingSubgraph {N : ℕ} (H : SimpleGraph (Fin N))
    (S : Finset (Fin N)) :
    (H.edgeFinset.filter (fun e => ∃ t ∈ H.cliqueFinset 3, t ⊆ S ∧ e ∈ t.sym2)).card =
      (samplingSubgraph H S).edgeFinset.card := by
  symm
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    have hxy : (samplingSubgraph H S).Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hxyH : H.Adj x.val y.val := samplingSubgraph_adj_imp hxy
    obtain ⟨t, ht, htS, hx, hy, -⟩ := hxy
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.map_pair_eq]
    refine ⟨hxyH, t, ht, htS, ?_⟩
    rw [Finset.mem_sym2_iff]
    intro w hw
    rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rcases he with ⟨huv, t, ht, htS, huv_t⟩
    have hu : u ∈ t := (Finset.mem_sym2_iff.1 huv_t) u (Sym2.mem_iff.2 (Or.inl rfl))
    have hv : v ∈ t := (Finset.mem_sym2_iff.1 huv_t) v (Sym2.mem_iff.2 (Or.inr rfl))
    refine ⟨s(⟨u, htS hu⟩, ⟨v, htS hv⟩), ?_, rfl⟩
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨t, ht, htS, hu, hv, huv.ne⟩

/-- Random vertex-sampling bound for every fixed `r ≥ 2`, `n ≥ 3`, `k ≥ 0`. -/
theorem random_vertex_sampling_bound (n k r : ℕ) (hn : 3 ≤ n) (hr : 2 ≤ r) :
    F (n + k) r * Nat.choose n 3 ≤ Nat.choose (n + k) 3 * F n r := by
  have _ := hr
  obtain ⟨H, hAdm, hExt⟩ := F_spec (n + k) r
  let P : Finset (Finset (Fin (n + k))) :=
    (Finset.univ : Finset (Fin (n + k))).powersetCard n
  let coveredEdges : Finset (Fin (n + k)) → Finset (Sym2 (Fin (n + k))) :=
    fun S => H.edgeFinset.filter (fun e => ∃ t ∈ H.cliqueFinset 3, t ⊆ S ∧ e ∈ t.sym2)
  have hSubBound : ∀ S ∈ P, (coveredEdges S).card ≤ F n r := by
    intro S hS
    have hScard : S.card = n := (Finset.mem_powersetCard.1 hS).2
    rw [card_coveredEdges_eq_samplingSubgraph H S]
    have hEquiv : {v : Fin (n + k) // v ∈ S} ≃ Fin n :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
    exact card_le_F_of_emb (samplingSubgraph_admissible hAdm S) hEquiv.toEmbedding
  have hUpper : ∑ S ∈ P, (coveredEdges S).card ≤ Nat.choose (n + k) n * F n r := by
    calc ∑ S ∈ P, (coveredEdges S).card
        ≤ ∑ _S ∈ P, F n r := Finset.sum_le_sum hSubBound
      _ = P.card * F n r := by simp
      _ = Nat.choose (n + k) n * F n r := by
          simp [P, Finset.card_powersetCard, Fintype.card_fin]
  have hLower : F (n + k) r * Nat.choose (n + k - 3) (n - 3) ≤ ∑ S ∈ P, (coveredEdges S).card := by
    rw [← hExt]
    have hSwap :
        ∑ S ∈ P, (coveredEdges S).card =
          ∑ e ∈ H.edgeFinset,
            (P.filter (fun S => ∃ t ∈ H.cliqueFinset 3, t ⊆ S ∧ e ∈ t.sym2)).card := by
      calc ∑ S ∈ P, (coveredEdges S).card
          = ∑ S ∈ P, ∑ e ∈ H.edgeFinset,
              (if ∃ t ∈ H.cliqueFinset 3, t ⊆ S ∧ e ∈ t.sym2 then 1 else 0) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            dsimp only [coveredEdges]
            rw [Finset.card_filter]
        _ = ∑ e ∈ H.edgeFinset, ∑ S ∈ P,
              (if ∃ t ∈ H.cliqueFinset 3, t ⊆ S ∧ e ∈ t.sym2 then 1 else 0) :=
            Finset.sum_comm
        _ = ∑ e ∈ H.edgeFinset,
              (P.filter (fun S => ∃ t ∈ H.cliqueFinset 3, t ⊆ S ∧ e ∈ t.sym2)).card := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.card_filter]
    rw [hSwap]
    have hEdgeLow : ∀ e ∈ H.edgeFinset,
        Nat.choose (n + k - 3) (n - 3) ≤
          (P.filter (fun S => ∃ t ∈ H.cliqueFinset 3, t ⊆ S ∧ e ∈ t.sym2)).card := by
      intro e he
      obtain ⟨t, ht⟩ := hAdm.1 e he
      simp only [trianglesContaining, Finset.mem_filter] at ht
      have ht_card : t.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.1 ht.1).2
      let comp : Finset (Fin (n + k)) := Finset.univ \ t
      have hcomp_card : comp.card = n + k - 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ,
          Fintype.card_fin, ht_card]
      have hInj :
          (comp.powersetCard (n - 3)).card ≤
            (P.filter (fun S => ∃ t' ∈ H.cliqueFinset 3, t' ⊆ S ∧ e ∈ t'.sym2)).card := by
        refine Finset.card_le_card_of_injOn (fun A => t ∪ A) ?_ ?_
        · intro A hA
          simp only [Finset.mem_coe, Finset.mem_powersetCard] at hA
          have hDisj : Disjoint t A := by
            rw [Finset.disjoint_left]
            intro v hvt hvA
            exact (Finset.mem_sdiff.1 (hA.1 hvA)).2 hvt
          simp only [Finset.mem_coe, Finset.mem_filter, P, Finset.mem_powersetCard,
            Finset.subset_univ, true_and]
          refine ⟨?_, t, ht.1, Finset.subset_union_left, ht.2⟩
          rw [Finset.card_union_of_disjoint hDisj, ht_card, hA.2]
          omega
        · intro A₁ hA₁ A₂ hA₂ hEq
          simp only [Finset.mem_coe, Finset.mem_powersetCard] at hA₁ hA₂
          have hD₁ : Disjoint t A₁ := Finset.disjoint_left.2 fun v hvt hvA =>
            (Finset.mem_sdiff.1 (hA₁.1 hvA)).2 hvt
          have hD₂ : Disjoint t A₂ := Finset.disjoint_left.2 fun v hvt hvA =>
            (Finset.mem_sdiff.1 (hA₂.1 hvA)).2 hvt
          dsimp only at hEq
          have h1 : (t ∪ A₁) \ t = A₁ := by rw [Finset.union_sdiff_cancel_left hD₁]
          have h2 : (t ∪ A₂) \ t = A₂ := by rw [Finset.union_sdiff_cancel_left hD₂]
          rw [← h1, hEq, h2]
      calc Nat.choose (n + k - 3) (n - 3)
          = (comp.powersetCard (n - 3)).card := by
            rw [Finset.card_powersetCard, hcomp_card]
        _ ≤ (P.filter (fun S => ∃ t' ∈ H.cliqueFinset 3, t' ⊆ S ∧ e ∈ t'.sym2)).card := hInj
    calc H.edgeFinset.card * Nat.choose (n + k - 3) (n - 3)
        = ∑ _e ∈ H.edgeFinset, Nat.choose (n + k - 3) (n - 3) := by simp
      _ ≤ ∑ e ∈ H.edgeFinset,
            (P.filter (fun S => ∃ t ∈ H.cliqueFinset 3, t ⊆ S ∧ e ∈ t.sym2)).card :=
          Finset.sum_le_sum hEdgeLow
  have hCombined : F (n + k) r * Nat.choose (n + k - 3) (n - 3) ≤ Nat.choose (n + k) n * F n r :=
    hLower.trans hUpper
  have hBinom : Nat.choose (n + k) n * Nat.choose n 3 =
      Nat.choose (n + k) 3 * Nat.choose (n + k - 3) (n - 3) :=
    Nat.choose_mul (n := n + k) hn
  have hPos : 0 < Nat.choose (n + k - 3) (n - 3) := Nat.choose_pos (by omega)
  have hMul : F (n + k) r * Nat.choose n 3 * Nat.choose (n + k - 3) (n - 3) ≤
      Nat.choose (n + k) 3 * F n r * Nat.choose (n + k - 3) (n - 3) := by
    calc F (n + k) r * Nat.choose n 3 * Nat.choose (n + k - 3) (n - 3)
        = F (n + k) r * Nat.choose (n + k - 3) (n - 3) * Nat.choose n 3 := by ring
      _ ≤ Nat.choose (n + k) n * F n r * Nat.choose n 3 :=
          Nat.mul_le_mul_right _ hCombined
      _ = (Nat.choose (n + k) n * Nat.choose n 3) * F n r := by ring
      _ = (Nat.choose (n + k) 3 * Nat.choose (n + k - 3) (n - 3)) * F n r := by rw [hBinom]
      _ = Nat.choose (n + k) 3 * F n r * Nat.choose (n + k - 3) (n - 3) := by ring
  exact Nat.le_of_mul_le_mul_right hMul hPos

end RandomVertexSampling

section MultiApexConstruction

open Classical

private lemma apexIdx_injective {t k : ℕ} {j₁ j₂ : Fin t} {i₁ i₂ : Fin k}
    (h : apexIdx j₁ i₁ = apexIdx j₂ i₂) : j₁ = j₂ ∧ i₁ = i₂ := by
  have hv : j₁.val * k + i₁.val = j₂.val * k + i₂.val := congrArg Fin.val h
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.isLt
  have hj : j₁.val = j₂.val := by
    have h1 : (j₁.val * k + i₁.val) / k = j₁.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt i₁.isLt, Nat.zero_add]
    have h2 : (j₂.val * k + i₂.val) / k = j₂.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt i₂.isLt, Nat.zero_add]
    rw [← h1, hv, h2]
  have hi : i₁.val = i₂.val := by
    rw [hj] at hv
    exact Nat.add_left_cancel hv
  exact ⟨Fin.ext hj, Fin.ext hi⟩

private lemma fin_add_mul_cases {n t k : ℕ} (a : Fin (n + t * k)) :
    (∃ u : Fin n, a = Fin.castAdd (t * k) u) ∨
    (∃ (j : Fin t) (i : Fin k), a = Fin.natAdd n (apexIdx j i)) := by
  by_cases h : a.val < n
  · exact Or.inl ⟨⟨a.val, h⟩, Fin.ext rfl⟩
  · set d : ℕ := a.val - n
    have htk : d < t * k := by omega
    have hk : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      simp [hk_eq] at htk
    have hj_lt : d / k < t := by
      apply Nat.div_lt_of_lt_mul
      exact lt_of_lt_of_eq htk (mul_comm t k)
    refine Or.inr ⟨⟨d / k, hj_lt⟩, ⟨d % k, Nat.mod_lt _ hk⟩, Fin.ext ?_⟩
    simp only [Fin.val_natAdd, apexIdx]
    have hdm : k * (d / k) + d % k = d := Nat.div_add_mod d k
    have hmul : d / k * k = k * (d / k) := mul_comm _ _
    omega

private lemma multi_adj_castAdd_castAdd {n k t : ℕ} (G : SimpleGraph (Fin n))
    (M : Fin k → Finset (Sym2 (Fin n))) (u v : Fin n) :
    (multiApexExtension G M t).Adj (Fin.castAdd (t * k) u) (Fin.castAdd (t * k) v) ↔ G.Adj u v := by
  constructor
  · rintro (⟨u', v', h1, h2, hadj⟩ | ⟨j, i, _, h1, -, -⟩ | ⟨j, i, _, -, h2, -⟩)
    · rw [Fin.castAdd_injective n (t * k) h1, Fin.castAdd_injective n (t * k) h2]
      exact hadj
    · exact absurd h1 (castAdd_ne_natAdd u (apexIdx j i))
    · exact absurd h2 (castAdd_ne_natAdd v (apexIdx j i))
  · intro huv
    exact Or.inl ⟨u, v, rfl, rfl, huv⟩

private lemma multi_adj_natAdd_castAdd {n k t : ℕ} (G : SimpleGraph (Fin n))
    (M : Fin k → Finset (Sym2 (Fin n))) (j : Fin t) (i : Fin k) (u : Fin n) :
    (multiApexExtension G M t).Adj (Fin.natAdd n (apexIdx j i)) (Fin.castAdd (t * k) u) ↔
      u ∈ edgeSupport (M i) := by
  constructor
  · rintro (⟨u', _, h1, -, -⟩ | ⟨j', i', u', h1, h2, hu⟩ | ⟨_, _, u', h1, -, -⟩)
    · exact absurd h1.symm (castAdd_ne_natAdd u' (apexIdx j i))
    · have hidx := apexIdx_injective (Fin.natAdd_injective (t * k) n h1)
      rw [hidx.2, Fin.castAdd_injective n (t * k) h2]
      exact hu
    · exact absurd h1.symm (castAdd_ne_natAdd u' (apexIdx j i))
  · intro hu
    exact Or.inr (Or.inl ⟨j, i, u, rfl, rfl, hu⟩)

private lemma multi_adj_castAdd_natAdd {n k t : ℕ} (G : SimpleGraph (Fin n))
    (M : Fin k → Finset (Sym2 (Fin n))) (u : Fin n) (j : Fin t) (i : Fin k) :
    (multiApexExtension G M t).Adj (Fin.castAdd (t * k) u) (Fin.natAdd n (apexIdx j i)) ↔
      u ∈ edgeSupport (M i) := by
  rw [SimpleGraph.adj_comm, multi_adj_natAdd_castAdd]

private lemma not_multi_adj_natAdd_natAdd {n k t : ℕ} (G : SimpleGraph (Fin n))
    (M : Fin k → Finset (Sym2 (Fin n))) (idx₁ idx₂ : Fin (t * k)) :
    ¬ (multiApexExtension G M t).Adj (Fin.natAdd n idx₁) (Fin.natAdd n idx₂) := by
  rintro (⟨u, _, h1, -, -⟩ | ⟨_, _, u, -, h2, -⟩ | ⟨_, _, u, h1, -, -⟩)
  · exact castAdd_ne_natAdd u idx₁ h1.symm
  · exact castAdd_ne_natAdd u idx₂ h2.symm
  · exact castAdd_ne_natAdd u idx₁ h1.symm

/-- Multi-apex extension achieves exact triangle multiplicities `1` and `t + 1`, is
`F_{t+2}`-admissible, and adds `2 * t * ∑ |M_i|` edges. -/
theorem multi_apex_extension_admissible_and_card {n k t : ℕ}
    (ht : 1 ≤ t) (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (M : Fin k → Finset (Sym2 (Fin n)))
    (hM : ∀ i : Fin k, IsInducedMatching G (M i))
    (hDisj : Pairwise (fun i j : Fin k => Disjoint (M i) (M j))) :
    let G' := multiApexExtension G M t
    (∀ (j : Fin t) (i : Fin k) (u : Fin n), u ∈ edgeSupport (M i) →
      (trianglesContaining G' s(Fin.natAdd n (apexIdx j i), Fin.castAdd (t * k) u)).card = 1) ∧
    (∀ e ∈ G.edgeFinset,
      (trianglesContaining G' (Sym2.map (Fin.castAdd (t * k)) e)).card =
        if ∃ i : Fin k, e ∈ M i then t + 1 else 1) ∧
    Admissible G' (t + 2) ∧
    G'.edgeFinset.card = G.edgeFinset.card + 2 * t * ∑ i : Fin k, (M i).card := by
  set G' := multiApexExtension G M t
  have hNewTri : ∀ (j : Fin t) (i : Fin k) (u : Fin n), u ∈ edgeSupport (M i) →
      (trianglesContaining G' s(Fin.natAdd n (apexIdx j i), Fin.castAdd (t * k) u)).card = 1 := by
    intro j i u hu
    have hadj : G'.Adj (Fin.natAdd n (apexIdx j i)) (Fin.castAdd (t * k) u) :=
      (multi_adj_natAdd_castAdd G M j i u).2 hu
    obtain ⟨e₀, he₀, hu_e₀⟩ := mem_edgeSupport_iff.1 hu
    obtain ⟨w₀, rfl, huw₀⟩ := exists_adj_of_mem_edge ((hM i).1 he₀) hu_e₀
    have hw₀_supp : w₀ ∈ edgeSupport (M i) :=
      mem_edgeSupport_iff.2 ⟨s(u, w₀), he₀, Sym2.mem_iff.2 (Or.inr rfl)⟩
    have hCommon :
        Finset.univ.filter (fun z : Fin (n + t * k) =>
          G'.Adj (Fin.natAdd n (apexIdx j i)) z ∧ G'.Adj (Fin.castAdd (t * k) u) z) =
        {Fin.castAdd (t * k) w₀} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases fin_add_mul_cases z with ⟨w, rfl⟩ | ⟨j', i', rfl⟩
      · rw [multi_adj_natAdd_castAdd, multi_adj_castAdd_castAdd]
        constructor
        · rintro ⟨hw_supp, huw⟩
          have hmem : s(u, w) ∈ M i := (hM i).2.2 u hu w hw_supp huw
          have heq : s(u, w) = s(u, w₀) :=
            (hM i).2.1 u s(u, w) hmem s(u, w₀) he₀
              (Sym2.mem_iff.2 (Or.inl rfl)) (Sym2.mem_iff.2 (Or.inl rfl))
          rcases Sym2.eq_iff.1 heq with ⟨-, rfl⟩ | ⟨h1, -⟩
          · rfl
          · exact absurd h1 huw₀.ne
        · intro h
          rw [Fin.castAdd_injective n (t * k) h]
          exact ⟨hw₀_supp, huw₀⟩
      · constructor
        · rintro ⟨h, -⟩
          exact absurd h (not_multi_adj_natAdd_natAdd G M _ _)
        · intro h
          exact absurd h.symm (castAdd_ne_natAdd w₀ (apexIdx j' i'))
    rw [card_trianglesContaining_eq_card_commonNeighbors G' hadj, hCommon, Finset.card_singleton]
  have hOldTri : ∀ e ∈ G.edgeFinset,
      (trianglesContaining G' (Sym2.map (Fin.castAdd (t * k)) e)).card =
        if ∃ i : Fin k, e ∈ M i then t + 1 else 1 := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hadj : G'.Adj (Fin.castAdd (t * k) u) (Fin.castAdd (t * k) v) :=
      (multi_adj_castAdd_castAdd G M u v).2 huv
    obtain ⟨w₀, ⟨huw₀, hvw₀⟩, hw₀_uniq⟩ := existsUnique_common_neighbor_of_admissible_two hAdm huv
    change (trianglesContaining G' s(Fin.castAdd (t * k) u, Fin.castAdd (t * k) v)).card =
      if ∃ i : Fin k, s(u, v) ∈ M i then t + 1 else 1
    rw [card_trianglesContaining_eq_card_commonNeighbors G' hadj]
    by_cases hex : ∃ i : Fin k, s(u, v) ∈ M i
    · rw [if_pos hex]
      obtain ⟨i₀, hi₀⟩ := hex
      have hu_i₀ : u ∈ edgeSupport (M i₀) :=
        mem_edgeSupport_iff.2 ⟨s(u, v), hi₀, Sym2.mem_iff.2 (Or.inl rfl)⟩
      have hv_i₀ : v ∈ edgeSupport (M i₀) :=
        mem_edgeSupport_iff.2 ⟨s(u, v), hi₀, Sym2.mem_iff.2 (Or.inr rfl)⟩
      let newCommon : Finset (Fin (n + t * k)) :=
        Finset.univ.image (fun j : Fin t => Fin.natAdd n (apexIdx j i₀))
      have hCommon :
          Finset.univ.filter (fun z : Fin (n + t * k) =>
            G'.Adj (Fin.castAdd (t * k) u) z ∧ G'.Adj (Fin.castAdd (t * k) v) z) =
          insert (Fin.castAdd (t * k) w₀) newCommon := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          newCommon, Finset.mem_image]
        rcases fin_add_mul_cases z with ⟨w, rfl⟩ | ⟨j, i, rfl⟩
        · rw [multi_adj_castAdd_castAdd, multi_adj_castAdd_castAdd]
          constructor
          · intro hw
            exact Or.inl (congrArg (Fin.castAdd (t * k)) (hw₀_uniq w hw))
          · rintro (h | ⟨j', h⟩)
            · rw [Fin.castAdd_injective n (t * k) h]
              exact ⟨huw₀, hvw₀⟩
            · exact absurd h.symm (castAdd_ne_natAdd w (apexIdx j' i₀))
        · rw [multi_adj_castAdd_natAdd, multi_adj_castAdd_natAdd]
          constructor
          · rintro ⟨hu_i, hv_i⟩
            have hmem_i : s(u, v) ∈ M i := (hM i).2.2 u hu_i v hv_i huv
            by_cases hii : i = i₀
            · subst hii
              exact Or.inr ⟨j, rfl⟩
            · exact absurd hi₀ (Finset.disjoint_left.1 (hDisj hii) hmem_i)
          · rintro (h | ⟨j', h⟩)
            · exact absurd h.symm (castAdd_ne_natAdd w₀ (apexIdx j i))
            · have hidx := apexIdx_injective (Fin.natAdd_injective (t * k) n h)
              rw [← hidx.2]
              exact ⟨hu_i₀, hv_i₀⟩
      have hNotMem : Fin.castAdd (t * k) w₀ ∉ newCommon := by
        simp only [newCommon, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j h
        exact castAdd_ne_natAdd w₀ (apexIdx j i₀) h.symm
      have hInj : Function.Injective (fun j : Fin t => Fin.natAdd n (apexIdx j i₀)) := by
        intro j₁ j₂ h
        exact (apexIdx_injective (Fin.natAdd_injective (t * k) n h)).1
      rw [hCommon, Finset.card_insert_of_notMem hNotMem, Finset.card_image_of_injective _ hInj,
        Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hex]
      have hCommon :
          Finset.univ.filter (fun z : Fin (n + t * k) =>
            G'.Adj (Fin.castAdd (t * k) u) z ∧ G'.Adj (Fin.castAdd (t * k) v) z) =
          {Fin.castAdd (t * k) w₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases fin_add_mul_cases z with ⟨w, rfl⟩ | ⟨j, i, rfl⟩
        · rw [multi_adj_castAdd_castAdd, multi_adj_castAdd_castAdd]
          constructor
          · intro hw
            exact congrArg (Fin.castAdd (t * k)) (hw₀_uniq w hw)
          · intro h
            rw [Fin.castAdd_injective n (t * k) h]
            exact ⟨huw₀, hvw₀⟩
        · rw [multi_adj_castAdd_natAdd, multi_adj_castAdd_natAdd]
          constructor
          · rintro ⟨hu_i, hv_i⟩
            exact absurd ⟨i, (hM i).2.2 u hu_i v hv_i huv⟩ hex
          · intro h
            exact absurd h.symm (castAdd_ne_natAdd w₀ (apexIdx j i))
      rw [hCommon, Finset.card_singleton]
  have hTriBounds : ∀ e' ∈ G'.edgeFinset,
      1 ≤ (trianglesContaining G' e').card ∧ (trianglesContaining G' e').card ≤ t + 1 := by
    intro e' he'
    induction e' using Sym2.ind with | _ a b =>
    have hab : G'.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he'
    rcases fin_add_mul_cases a with ⟨u, rfl⟩ | ⟨j, i, rfl⟩ <;>
      rcases fin_add_mul_cases b with ⟨v, rfl⟩ | ⟨j', i', rfl⟩
    · have huv : G.Adj u v := (multi_adj_castAdd_castAdd G M u v).1 hab
      have hcard := hOldTri s(u, v) (by simpa [SimpleGraph.mem_edgeFinset] using huv)
      change (trianglesContaining G' s(Fin.castAdd (t * k) u, Fin.castAdd (t * k) v)).card = _ at hcard
      rw [hcard]
      split_ifs <;> omega
    · have hu : u ∈ edgeSupport (M i') := (multi_adj_castAdd_natAdd G M u j' i').1 hab
      rw [Sym2.eq_swap, hNewTri j' i' u hu]
      omega
    · have hv : v ∈ edgeSupport (M i) := (multi_adj_natAdd_castAdd G M j i v).1 hab
      rw [hNewTri j i v hv]
      omega
    · exact absurd hab (not_multi_adj_natAdd_natAdd G M _ _)
  have hAdm' : Admissible G' (t + 2) := by
    refine ⟨fun e' he' => Finset.card_pos.1 (by have := (hTriBounds e' he').1; omega),
      fun e' he' => by have := (hTriBounds e' he').2; omega⟩
  have hCard : G'.edgeFinset.card = G.edgeFinset.card + 2 * t * ∑ i : Fin k, (M i).card := by
    let castEmb : Sym2 (Fin n) ↪ Sym2 (Fin (n + t * k)) :=
      ⟨Sym2.map (Fin.castAdd (t * k)), Sym2.map.injective (Fin.castAdd_injective n (t * k))⟩
    let oldEdges : Finset (Sym2 (Fin (n + t * k))) := G.edgeFinset.map castEmb
    let newEdgesOf : Fin t × Fin k → Finset (Sym2 (Fin (n + t * k))) :=
      fun p => (edgeSupport (M p.2)).image (fun u => s(Fin.natAdd n (apexIdx p.1 p.2), Fin.castAdd (t * k) u))
    let newEdges : Finset (Sym2 (Fin (n + t * k))) := Finset.univ.biUnion newEdgesOf
    have hEdgeEq : G'.edgeFinset = oldEdges ∪ newEdges := by
      ext e'
      induction e' using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        Finset.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        oldEdges, newEdges, newEdgesOf, castEmb, Function.Embedding.coeFn_mk]
      rcases fin_add_mul_cases a with ⟨u, rfl⟩ | ⟨j, i, rfl⟩ <;>
        rcases fin_add_mul_cases b with ⟨v, rfl⟩ | ⟨j', i', rfl⟩
      · rw [multi_adj_castAdd_castAdd]
        constructor
        · intro huv
          exact Or.inl ⟨s(u, v), by simpa [SimpleGraph.mem_edgeFinset] using huv, rfl⟩
        · rintro (⟨e₀, he₀, heq⟩ | ⟨p, w, -, heq⟩)
          · induction e₀ using Sym2.ind with | _ x y =>
            have hxy : G.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he₀
            change s(Fin.castAdd (t * k) x, Fin.castAdd (t * k) y) =
              s(Fin.castAdd (t * k) u, Fin.castAdd (t * k) v) at heq
            rcases Sym2.eq_iff.1 heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · rw [← Fin.castAdd_injective n (t * k) hx, ← Fin.castAdd_injective n (t * k) hy]; exact hxy
            · rw [← Fin.castAdd_injective n (t * k) hx, ← Fin.castAdd_injective n (t * k) hy]; exact hxy.symm
          · rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩
            · exact absurd h1.symm (castAdd_ne_natAdd u (apexIdx p.1 p.2))
            · exact absurd h1.symm (castAdd_ne_natAdd v (apexIdx p.1 p.2))
      · rw [multi_adj_castAdd_natAdd]
        constructor
        · intro hu
          exact Or.inr ⟨(j', i'), u, hu, Sym2.eq_swap⟩
        · rintro (⟨e₀, -, heq⟩ | ⟨p, w, hw, heq⟩)
          · induction e₀ using Sym2.ind with | _ x y =>
            change s(Fin.castAdd (t * k) x, Fin.castAdd (t * k) y) =
              s(Fin.castAdd (t * k) u, Fin.natAdd n (apexIdx j' i')) at heq
            rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨h1, -⟩
            · exact absurd h2 (castAdd_ne_natAdd y (apexIdx j' i'))
            · exact absurd h1 (castAdd_ne_natAdd x (apexIdx j' i'))
          · rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, h2⟩
            · exact absurd h1.symm (castAdd_ne_natAdd u (apexIdx p.1 p.2))
            · have hidx := apexIdx_injective (Fin.natAdd_injective (t * k) n h1)
              rw [← hidx.2, ← Fin.castAdd_injective n (t * k) h2]
              exact hw
      · rw [multi_adj_natAdd_castAdd]
        constructor
        · intro hv
          exact Or.inr ⟨(j, i), v, hv, rfl⟩
        · rintro (⟨e₀, -, heq⟩ | ⟨p, w, hw, heq⟩)
          · induction e₀ using Sym2.ind with | _ x y =>
            change s(Fin.castAdd (t * k) x, Fin.castAdd (t * k) y) =
              s(Fin.natAdd n (apexIdx j i), Fin.castAdd (t * k) v) at heq
            rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨-, h2⟩
            · exact absurd h1 (castAdd_ne_natAdd x (apexIdx j i))
            · exact absurd h2 (castAdd_ne_natAdd y (apexIdx j i))
          · rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨-, h2⟩
            · have hidx := apexIdx_injective (Fin.natAdd_injective (t * k) n h1)
              rw [← hidx.2, ← Fin.castAdd_injective n (t * k) h2]
              exact hw
            · exact absurd h2 (castAdd_ne_natAdd w (apexIdx j i))
      · constructor
        · intro h
          exact absurd h (not_multi_adj_natAdd_natAdd G M _ _)
        · rintro (⟨e₀, -, heq⟩ | ⟨p, w, -, heq⟩)
          · induction e₀ using Sym2.ind with | _ x y =>
            change s(Fin.castAdd (t * k) x, Fin.castAdd (t * k) y) =
              s(Fin.natAdd n (apexIdx j i), Fin.natAdd n (apexIdx j' i')) at heq
            rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩
            · exact absurd h1 (castAdd_ne_natAdd x (apexIdx j i))
            · exact absurd h1 (castAdd_ne_natAdd x (apexIdx j' i'))
          · rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨-, h2⟩
            · exact absurd h2 (castAdd_ne_natAdd w (apexIdx j' i'))
            · exact absurd h2 (castAdd_ne_natAdd w (apexIdx j i))
    have hDisjOldNew : Disjoint oldEdges newEdges := by
      rw [Finset.disjoint_left]
      intro e' heOld heNew
      simp only [oldEdges, Finset.mem_map, castEmb, Function.Embedding.coeFn_mk] at heOld
      simp only [newEdges, newEdgesOf, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image] at heNew
      obtain ⟨e₀, -, rfl⟩ := heOld
      obtain ⟨p, w, -, heq⟩ := heNew
      induction e₀ using Sym2.ind with | _ x y =>
      change s(Fin.natAdd n (apexIdx p.1 p.2), Fin.castAdd (t * k) w) =
        s(Fin.castAdd (t * k) x, Fin.castAdd (t * k) y) at heq
      rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact castAdd_ne_natAdd x (apexIdx p.1 p.2) h1.symm
      · exact castAdd_ne_natAdd y (apexIdx p.1 p.2) h1.symm
    have hPairNew :
        ((Finset.univ : Finset (Fin t × Fin k)) : Set (Fin t × Fin k)).PairwiseDisjoint newEdgesOf := by
      intro p₁ _ p₂ _ hp
      show Disjoint (newEdgesOf p₁) (newEdgesOf p₂)
      rw [Finset.disjoint_left]
      intro e' he₁ he₂
      simp only [newEdgesOf, Finset.mem_image] at he₁ he₂
      obtain ⟨u, -, rfl⟩ := he₁
      obtain ⟨v, -, heq⟩ := he₂
      rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩
      · have hidx := apexIdx_injective (Fin.natAdd_injective (t * k) n h1)
        exact hp (Prod.ext hidx.1.symm hidx.2.symm)
      · exact castAdd_ne_natAdd u (apexIdx p₂.1 p₂.2) h1.symm
    have hNewCard : ∀ p : Fin t × Fin k, (newEdgesOf p).card = 2 * (M p.2).card := by
      intro p
      have hinj : Function.Injective
          (fun u : Fin n => s(Fin.natAdd n (apexIdx p.1 p.2), Fin.castAdd (t * k) u)) := by
        intro u v huv
        rcases Sym2.eq_iff.1 huv with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact Fin.castAdd_injective n (t * k) h2
        · exact absurd h1.symm (castAdd_ne_natAdd v (apexIdx p.1 p.2))
      rw [Finset.card_image_of_injective _ hinj,
        card_edgeSupport_of_matching (hM p.2).1 (hM p.2).2.1]
    rw [hEdgeEq, Finset.card_union_of_disjoint hDisjOldNew, Finset.card_map,
      Finset.card_biUnion hPairNew]
    have hSumProd : ∑ p : Fin t × Fin k, (newEdgesOf p).card = 2 * t * ∑ i : Fin k, (M i).card := by
      calc ∑ p : Fin t × Fin k, (newEdgesOf p).card
          = ∑ p : Fin t × Fin k, 2 * (M p.2).card :=
            Finset.sum_congr rfl (fun p _ => hNewCard p)
        _ = ∑ _j : Fin t, ∑ i : Fin k, 2 * (M i).card :=
            Fintype.sum_prod_type _
        _ = t * (2 * ∑ i : Fin k, (M i).card) := by
            simp [Finset.mul_sum]
        _ = 2 * t * ∑ i : Fin k, (M i).card := by ring
    rw [hSumProd]
  exact ⟨hNewTri, hOldTri, hAdm', hCard⟩

/-- Extremal lower bound `F_{t+2}(n + t * k) ≥ |E(G)| + 2 * t * ∑ |M_i|`. -/
theorem F_multi_apex_ge {n k t : ℕ}
    (ht : 1 ≤ t) (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (M : Fin k → Finset (Sym2 (Fin n)))
    (hM : ∀ i : Fin k, IsInducedMatching G (M i))
    (hDisj : Pairwise (fun i j : Fin k => Disjoint (M i) (M j))) :
    G.edgeFinset.card + 2 * t * ∑ i : Fin k, (M i).card ≤ F (n + t * k) (t + 2) := by
  have hExt := multi_apex_extension_admissible_and_card ht G hAdm M hM hDisj
  rw [← hExt.2.2.2]
  exact card_le_F hExt.2.2.1

end MultiApexConstruction

section TelescopingAndSublinearDisproofs

open Classical

/-- Exact `+1` telescoping product identity for successive Erdős #600 thresholds. -/
theorem telescoping_ratio_identity (m t : ℕ) :
    (∏ j ∈ Finset.range t, ((e m (j + 3) : ℝ) / (e m (j + 2) : ℝ))) =
      ((F m (t + 2) : ℝ) + 1) / ((F m 2 : ℝ) + 1) := by
  induction t with
  | zero =>
    have hpos : (0 : ℝ) < (F m 2 : ℝ) + 1 := by positivity
    simp [div_self hpos.ne']
  | succ t ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (0 : ℝ) < (F m (t + 2) : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (F m 2 : ℝ) + 1 := by positivity
    have he2 : (e m (t + 2) : ℝ) = (F m (t + 2) : ℝ) + 1 := by unfold e; push_cast; rfl
    have he3 : (e m (t + 3) : ℝ) = (F m (t + 3) : ℝ) + 1 := by unfold e; push_cast; rfl
    rw [he2, he3]
    field_simp [h1.ne', h2.ne']

private lemma six_mul_choose_three (m : ℕ) :
    6 * Nat.choose m 3 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ m =>
        have h2 : 2 * Nat.choose (m + 2) 2 = (m + 2) * (m + 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 2)).two_dvd]
          rfl
        have hsucc := Nat.choose_succ_succ (m + 2) 2
        have hih' : 6 * Nat.choose (m + 2) 3 = (m + 2) * (m + 1) * m := by
          simpa using ih
        have hgoal : 6 * Nat.choose (m + 3) 3 = (m + 3) * (m + 2) * (m + 1) := by
          nlinarith
        simpa using hgoal

private lemma choose_three_ratio_le_cube {n d : ℕ} (hn : 4 ≤ n) :
    (Nat.choose (n + d) 3 : ℝ) / (Nat.choose n 3 : ℝ) ≤ (1 + 2 * (d : ℝ) / (n : ℝ)) ^ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hch_n : 6 * (Nat.choose n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hnat := six_mul_choose_three n
    have hcast : ((6 * Nat.choose n 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hcast
    simpa using hcast
  have hch_nd : 6 * (Nat.choose (n + d) 3 : ℝ) =
      ((n : ℝ) + (d : ℝ)) * (((n : ℝ) + (d : ℝ)) - 1) * (((n : ℝ) + (d : ℝ)) - 2) := by
    have hnat := six_mul_choose_three (n + d)
    have hcast : ((6 * Nat.choose (n + d) 3 : ℕ) : ℝ) =
        (((n + d) * (n + d - 1) * (n + d - 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rw [Nat.cast_sub (by omega : 1 ≤ n + d), Nat.cast_sub (by omega : 2 ≤ n + d)] at hcast
    push_cast at hcast
    simpa using hcast
  have hch_pos : (0 : ℝ) < (Nat.choose n 3 : ℝ) := by
    have : 0 < Nat.choose n 3 := Nat.choose_pos (by omega)
    exact Nat.cast_pos.2 this
  have h1 : ((n : ℝ) + (d : ℝ)) / (n : ℝ) ≤ 1 + 2 * (d : ℝ) / (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have hmul : (1 + 2 * (d : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) + 2 * (d : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hmul]
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have h2 : (((n : ℝ) + (d : ℝ)) - 1) / ((n : ℝ) - 1) ≤ 1 + 2 * (d : ℝ) / (n : ℝ) := by
    rw [div_le_iff₀ hn1_pos]
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd_div : (d : ℝ) / (n : ℝ) ≤ (d : ℝ) / 2 := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    have hrhs : (1 + 2 * (d : ℝ) / (n : ℝ)) * ((n : ℝ) - 1) =
        ((n : ℝ) - 1) + 2 * ((d : ℝ) - (d : ℝ) / (n : ℝ)) := by
      field_simp [hn_pos.ne']
    linarith
  have h3 : (((n : ℝ) + (d : ℝ)) - 2) / ((n : ℝ) - 2) ≤ 1 + 2 * (d : ℝ) / (n : ℝ) := by
    rw [div_le_iff₀ hn2_pos]
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hmul : (1 + 2 * (d : ℝ) / (n : ℝ)) * ((n : ℝ) - 2) - (((n : ℝ) + (d : ℝ)) - 2) =
        (d : ℝ) * ((n : ℝ) - 4) / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    have hnonneg : 0 ≤ (d : ℝ) * ((n : ℝ) - 4) / (n : ℝ) := by
      apply div_nonneg
      · exact mul_nonneg hd_nonneg (by linarith)
      · exact hn_pos.le
    linarith
  have hprod_eq : (Nat.choose (n + d) 3 : ℝ) / (Nat.choose n 3 : ℝ) =
      (((n : ℝ) + (d : ℝ)) / (n : ℝ)) *
      ((((n : ℝ) + (d : ℝ)) - 1) / ((n : ℝ) - 1)) *
      ((((n : ℝ) + (d : ℝ)) - 2) / ((n : ℝ) - 2)) := by
    have hch_n_eq : (Nat.choose n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
      linarith
    have hch_nd_eq : (Nat.choose (n + d) 3 : ℝ) =
        ((n : ℝ) + (d : ℝ)) * (((n : ℝ) + (d : ℝ)) - 1) * (((n : ℝ) + (d : ℝ)) - 2) / 6 := by
      linarith
    rw [hch_nd_eq, hch_n_eq]
    field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne']
  rw [hprod_eq]
  have hq1_nonneg : 0 ≤ ((n : ℝ) + (d : ℝ)) / (n : ℝ) := by positivity
  have hq2_nonneg : 0 ≤ (((n : ℝ) + (d : ℝ)) - 1) / ((n : ℝ) - 1) := by
    have : 0 ≤ ((n : ℝ) + (d : ℝ)) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact div_nonneg this hn1_pos.le
  have hq3_nonneg : 0 ≤ (((n : ℝ) + (d : ℝ)) - 2) / ((n : ℝ) - 2) := by
    have : 0 ≤ ((n : ℝ) + (d : ℝ)) - 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact div_nonneg this hn2_pos.le
  have h12 : (((n : ℝ) + (d : ℝ)) / (n : ℝ)) * ((((n : ℝ) + (d : ℝ)) - 1) / ((n : ℝ) - 1)) ≤
      (1 + 2 * (d : ℝ) / (n : ℝ)) * (1 + 2 * (d : ℝ) / (n : ℝ)) :=
    mul_le_mul h1 h2 hq2_nonneg (by positivity)
  calc (((n : ℝ) + (d : ℝ)) / (n : ℝ)) *
        ((((n : ℝ) + (d : ℝ)) - 1) / ((n : ℝ) - 1)) *
        ((((n : ℝ) + (d : ℝ)) - 2) / ((n : ℝ) - 2))
      ≤ ((1 + 2 * (d : ℝ) / (n : ℝ)) * (1 + 2 * (d : ℝ) / (n : ℝ))) *
        (1 + 2 * (d : ℝ) / (n : ℝ)) :=
        mul_le_mul h12 h3 hq3_nonneg (by positivity)
    _ = (1 + 2 * (d : ℝ) / (n : ℝ)) ^ 3 := by ring

private lemma F_two_sampling_real {n d : ℕ} (hn : 4 ≤ n) :
    (F (n + d) 2 : ℝ) ≤ (1 + 2 * (d : ℝ) / (n : ℝ)) ^ 3 * (F n 2 : ℝ) := by
  have hSamp : F (n + d) 2 * Nat.choose n 3 ≤ Nat.choose (n + d) 3 * F n 2 :=
    random_vertex_sampling_bound n d 2 (by omega) le_rfl
  have hSampR : (F (n + d) 2 : ℝ) * (Nat.choose n 3 : ℝ) ≤
      (Nat.choose (n + d) 3 : ℝ) * (F n 2 : ℝ) := by
    exact_mod_cast hSamp
  have hch_pos : (0 : ℝ) < (Nat.choose n 3 : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hFn_nonneg : (0 : ℝ) ≤ (F n 2 : ℝ) := Nat.cast_nonneg _
  have hDiv : (F (n + d) 2 : ℝ) ≤
      ((Nat.choose (n + d) 3 : ℝ) / (Nat.choose n 3 : ℝ)) * (F n 2 : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hch_pos]
    exact hSampR
  exact hDiv.trans (mul_le_mul_of_nonneg_right (choose_three_ratio_le_cube hn) hFn_nonneg)

/-- Direct `r = 2` disproof criterion from sublinear induced-matching covers without tail records. -/
theorem sublinear_cover_disproves_part_ii_r2
    (hHyp : ∃ ε : ℝ, 0 < ε ∧ ∀ (N : ℕ) (η : ℝ), 0 < η →
        ∃ n ≥ N, ∃ k : ℕ, ∃ G : SimpleGraph (Fin n), ∃ M : Fin k → Finset (Sym2 (Fin n)),
          3 ≤ n ∧ (k : ℝ) ≤ η * (n : ℝ) ∧ Admissible G 2 ∧
          (∀ i : Fin k, IsInducedMatching G (M i)) ∧
          Pairwise (fun i j : Fin k => Disjoint (M i) (M j)) ∧
          (1 + ε) * (F n 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) + 2 * ((∑ i : Fin k, (M i).card : ℕ) : ℝ)) :
    ¬ Filter.Tendsto (fun m : ℕ => (e m 3 : ℝ) / (e m 2 : ℝ)) Filter.atTop (nhds 1) := by
  intro hTend
  obtain ⟨ε, hε, hFam⟩ := hHyp
  let γ : ℝ := (ε / 2) / (1 + ε / 2)
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hTend (γ / 2) (by linarith)
  let η : ℝ := min (1 / 2) (ε / 28)
  have hη_pos : 0 < η := by positivity
  obtain ⟨n, hnN, k, G, M, hn3, hk_le, hAdm, hM, hDisj, hCover⟩ := hFam (max N₁ 4) η hη_pos
  have hn4 : 4 ≤ n := (le_max_right N₁ 4).trans hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  set m : ℕ := n + k
  have hm3 : 3 ≤ m := by omega
  have hFm2_ge1 : (1 : ℝ) ≤ (F m 2 : ℝ) := by
    have : 1 ≤ F m 2 := by have := three_le_F hm3 le_rfl; omega
    exact_mod_cast this
  have hFm3_ge : (1 + ε) * (F n 2 : ℝ) ≤ (F m 3 : ℝ) := by
    have hnat : G.edgeFinset.card + 2 * ∑ i : Fin k, (M i).card ≤ F m 3 :=
      F3_ge_of_induced_matchings G hAdm M hM hDisj
    have hcast : (G.edgeFinset.card : ℝ) + 2 * ((∑ i : Fin k, (M i).card : ℕ) : ℝ) ≤ (F m 3 : ℝ) := by
      exact_mod_cast hnat
    exact hCover.trans hcast
  have hk_div : (k : ℝ) / (n : ℝ) ≤ η := (div_le_iff₀ hn_pos).2 hk_le
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_eps : η ≤ ε / 28 := min_le_right _ _
  have hcube : (1 + 2 * (k : ℝ) / (n : ℝ)) ^ 3 ≤ 1 + ε / 2 := by
    have h1 : 1 + 2 * (k : ℝ) / (n : ℝ) ≤ 1 + 2 * η := by
      rw [mul_div_assoc]; linarith
    have hnonneg : 0 ≤ 1 + 2 * (k : ℝ) / (n : ℝ) := by positivity
    have hsq : (1 + 2 * (k : ℝ) / (n : ℝ)) ^ 2 ≤ (1 + 2 * η) ^ 2 := by nlinarith
    have hcb : (1 + 2 * (k : ℝ) / (n : ℝ)) ^ 3 ≤ (1 + 2 * η) ^ 3 := by nlinarith
    have hη2 : η ^ 2 ≤ η / 2 := by nlinarith
    have hη3 : η ^ 3 ≤ η / 4 := by nlinarith
    have hpoly : (1 + 2 * η) ^ 3 ≤ 1 + 14 * η := by nlinarith
    linarith
  have hFm2_le : (F m 2 : ℝ) ≤ (1 + ε / 2) * (F n 2 : ℝ) :=
    (F_two_sampling_real hn4).trans (mul_le_mul_of_nonneg_right hcube (Nat.cast_nonneg _))
  have h1γ_eq : (1 + γ) * (1 + ε / 2) = 1 + ε := by
    dsimp only [γ]
    have hden : (0 : ℝ) < 1 + ε / 2 := by linarith
    field_simp [hden.ne']
    ring
  have hFm3_ratio : (1 + γ) * (F m 2 : ℝ) ≤ (F m 3 : ℝ) := by
    calc (1 + γ) * (F m 2 : ℝ)
        ≤ (1 + γ) * ((1 + ε / 2) * (F n 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hFm2_le (by linarith)
      _ = (1 + ε) * (F n 2 : ℝ) := by rw [← mul_assoc, h1γ_eq]
      _ ≤ (F m 3 : ℝ) := hFm3_ge
  have hem2_cast : (e m 2 : ℝ) = (F m 2 : ℝ) + 1 := by unfold e; push_cast; rfl
  have hem3_cast : (e m 3 : ℝ) = (F m 3 : ℝ) + 1 := by unfold e; push_cast; rfl
  have hem2_pos : (0 : ℝ) < (e m 2 : ℝ) := by rw [hem2_cast]; linarith
  have he_ge : 1 + γ / 2 ≤ (e m 3 : ℝ) / (e m 2 : ℝ) := by
    rw [le_div_iff₀ hem2_pos, hem2_cast, hem3_cast]
    nlinarith
  have hmN₁ : N₁ ≤ m := ((le_max_left N₁ 4).trans hnN).trans (Nat.le_add_right n k)
  have hdist := hN₁ m hmN₁
  rw [Real.dist_eq, abs_lt] at hdist
  linarith

/-- Generalized fixed-`r` multi-apex disproof criterion for any positive constant fraction `α > 0`. -/
theorem generalized_fixed_r_multi_apex_disproof
    (hHyp : ∃ α : ℝ, 0 < α ∧ ∀ (N : ℕ) (η : ℝ), 0 < η →
        ∃ n ≥ N, ∃ k : ℕ, ∃ G : SimpleGraph (Fin n), ∃ M : Fin k → Finset (Sym2 (Fin n)),
          3 ≤ n ∧ (k : ℝ) ≤ η * (n : ℝ) ∧ Admissible G 2 ∧
          (∀ i : Fin k, IsInducedMatching G (M i)) ∧
          Pairwise (fun i j : Fin k => Disjoint (M i) (M j)) ∧
          α * (F n 2 : ℝ) ≤ ((∑ i : Fin k, (M i).card : ℕ) : ℝ)) :
    ∃ r : ℕ, 2 ≤ r ∧ ¬ Filter.Tendsto (fun m : ℕ => (e m (r + 1) : ℝ) / (e m r : ℝ)) Filter.atTop (nhds 1) := by
  obtain ⟨α, hα, hFam⟩ := hHyp
  by_contra hAll
  push_neg at hAll
  obtain ⟨t₀, ht₀⟩ := exists_nat_gt (1 / α)
  let t : ℕ := max t₀ 1
  have ht1 : 1 ≤ t := le_max_right t₀ 1
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
  have htα : 1 ≤ (t : ℝ) * α := by
    have h1 : 1 / α < (t : ℝ) := ht₀.trans_le (Nat.cast_le.2 (le_max_left t₀ 1))
    have h2 := (div_lt_iff₀ hα).1 h1
    linarith
  have hProdTend :
      Tendsto (fun m : ℕ => ∏ j ∈ Finset.range t, ((e m (j + 3) : ℝ) / (e m (j + 2) : ℝ)))
        atTop (nhds 1) := by
    have h := tendsto_finset_prod (Finset.range t)
      (fun j _ => hAll (j + 2) (by omega))
    simpa using h
  have hRatioTend :
      Tendsto (fun m : ℕ => ((F m (t + 2) : ℝ) + 1) / ((F m 2 : ℝ) + 1)) atTop (nhds 1) := by
    refine hProdTend.congr (fun m => telescoping_ratio_identity m t)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hRatioTend (1 / 8) (by positivity)
  let η : ℝ := 1 / (42 * (t : ℝ))
  have hη_pos : 0 < η := by positivity
  obtain ⟨n, hnN, k, G, M, hn3, hk_le, hAdm, hM, hDisj, hP_ge⟩ := hFam (max N₁ 4) η hη_pos
  have hn4 : 4 ≤ n := (le_max_right N₁ 4).trans hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  set m : ℕ := n + t * k
  have hm3 : 3 ≤ m := by omega
  have hFm2_ge1 : (1 : ℝ) ≤ (F m 2 : ℝ) := by
    have : 1 ≤ F m 2 := by have := three_le_F hm3 le_rfl; omega
    exact_mod_cast this
  have hFmt_ge : 2 * (F n 2 : ℝ) ≤ (F m (t + 2) : ℝ) := by
    have hnat : 2 * t * ∑ i : Fin k, (M i).card ≤ F m (t + 2) :=
      (Nat.le_add_left _ _).trans (F_multi_apex_ge ht1 G hAdm M hM hDisj)
    have hcast : 2 * (t : ℝ) * ((∑ i : Fin k, (M i).card : ℕ) : ℝ) ≤ (F m (t + 2) : ℝ) := by
      exact_mod_cast hnat
    have hFn_nonneg : (0 : ℝ) ≤ (F n 2 : ℝ) := Nat.cast_nonneg _
    calc 2 * (F n 2 : ℝ)
        ≤ 2 * ((t : ℝ) * α) * (F n 2 : ℝ) := by nlinarith
      _ = 2 * (t : ℝ) * (α * (F n 2 : ℝ)) := by ring
      _ ≤ 2 * (t : ℝ) * ((∑ i : Fin k, (M i).card : ℕ) : ℝ) := by
          exact mul_le_mul_of_nonneg_left hP_ge (by positivity)
      _ ≤ (F m (t + 2) : ℝ) := hcast
  have htk_div : ((t * k : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 42 := by
    rw [Nat.cast_mul, div_le_iff₀ hn_pos]
    have h1 : (t : ℝ) * (k : ℝ) ≤ (t : ℝ) * (η * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hk_le ht_pos.le
    have h2 : (t : ℝ) * (η * (n : ℝ)) = 1 / 42 * (n : ℝ) := by
      dsimp only [η]
      field_simp [ht_pos.ne']
    linarith
  have hcube : (1 + 2 * ((t * k : ℕ) : ℝ) / (n : ℝ)) ^ 3 ≤ 4 / 3 := by
    have h1 : 1 + 2 * ((t * k : ℕ) : ℝ) / (n : ℝ) ≤ 1 + 2 * (1 / 42 : ℝ) := by
      rw [mul_div_assoc]; linarith
    have hnonneg : 0 ≤ 1 + 2 * ((t * k : ℕ) : ℝ) / (n : ℝ) := by positivity
    have hsq : (1 + 2 * ((t * k : ℕ) : ℝ) / (n : ℝ)) ^ 2 ≤ (1 + 2 * (1 / 42 : ℝ)) ^ 2 := by
      nlinarith
    have hcb : (1 + 2 * ((t * k : ℕ) : ℝ) / (n : ℝ)) ^ 3 ≤ (1 + 2 * (1 / 42 : ℝ)) ^ 3 := by
      nlinarith
    linarith
  have hFm2_le : (F m 2 : ℝ) ≤ (4 / 3) * (F n 2 : ℝ) :=
    (F_two_sampling_real hn4).trans (mul_le_mul_of_nonneg_right hcube (Nat.cast_nonneg _))
  have hFmt_ratio : (3 / 2) * (F m 2 : ℝ) ≤ (F m (t + 2) : ℝ) := by linarith
  have hDen_pos : (0 : ℝ) < (F m 2 : ℝ) + 1 := by linarith
  have hRatio_ge : 5 / 4 ≤ ((F m (t + 2) : ℝ) + 1) / ((F m 2 : ℝ) + 1) := by
    rw [le_div_iff₀ hDen_pos]
    linarith
  have hmN₁ : N₁ ≤ m := ((le_max_left N₁ 4).trans hnN).trans (Nat.le_add_right n (t * k))
  have hdist := hN₁ m hmN₁
  rw [Real.dist_eq, abs_lt] at hdist
  linarith

end TelescopingAndSublinearDisproofs

section TwoEdgeReplacement

open Classical

private lemma triangle_eq_of_edge_mem {n : ℕ} {G : SimpleGraph (Fin n)} (hAdm : Admissible G 2)
    {t₁ t₂ : Finset (Fin n)} (ht₁ : t₁ ∈ G.cliqueFinset 3) (ht₂ : t₂ ∈ G.cliqueFinset 3)
    {e : Sym2 (Fin n)} (heG : e ∈ G.edgeFinset) (he₁ : e ∈ t₁.sym2) (he₂ : e ∈ t₂.sym2) :
    t₁ = t₂ := by
  have hle1 : (trianglesContaining G e).card ≤ 1 := hAdm.2 e heG
  have hm₁ : t₁ ∈ trianglesContaining G e := Finset.mem_filter.2 ⟨ht₁, he₁⟩
  have hm₂ : t₂ ∈ trianglesContaining G e := Finset.mem_filter.2 ⟨ht₂, he₂⟩
  exact Finset.card_le_one.1 hle1 t₁ hm₁ t₂ hm₂

private lemma card_triangle_edges {n : ℕ} {G : SimpleGraph (Fin n)}
    {t : Finset (Fin n)} (ht : t ∈ G.cliqueFinset 3) :
    (G.edgeFinset.filter (fun e => e ∈ t.sym2)).card = 3 := by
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

private lemma exists_triple_of_mem_coveredTrianglesGe2 {n k : ℕ}
    {G : SimpleGraph (Fin n)} {M : Fin k → Finset (Sym2 (Fin n))}
    (hM : ∀ i : Fin k, IsInducedMatching G (M i))
    {t : Finset (Fin n)} (ht : t ∈ coveredTrianglesGe2 G M) :
    ∃ p : Sym2 (Fin n) × Sym2 (Fin n) × Sym2 (Fin n),
      p.1 ∈ Finset.univ.biUnion M ∧
      p.2.1 ∈ Finset.univ.biUnion M ∧
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
      G.edgeFinset.filter (fun e => e ∈ t.sym2) = {p.1, p.2.1, p.2.2} := by
  simp only [coveredTrianglesGe2, Finset.mem_filter] at ht
  have h1lt : 1 < ((Finset.univ.biUnion M).filter (fun e => e ∈ t.sym2)).card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.1 h1lt
  simp only [Finset.mem_filter] at he₁ he₂
  have hU_sub : Finset.univ.biUnion M ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨i, -, hei⟩ := Finset.mem_biUnion.1 he
    exact (hM i).1 hei
  let Et := G.edgeFinset.filter (fun e => e ∈ t.sym2)
  have he₁_Et : e₁ ∈ Et := Finset.mem_filter.2 ⟨hU_sub he₁.1, he₁.2⟩
  have he₂_Et : e₂ ∈ Et := Finset.mem_filter.2 ⟨hU_sub he₂.1, he₂.2⟩
  have hpair_sub : ({e₁, e₂} : Finset (Sym2 (Fin n))) ⊆ Et := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hsdiff_card : (Et \ {e₁, e₂}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hpair_sub, card_triangle_edges ht.1, Finset.card_pair hne12]
  obtain ⟨e₃, he₃_eq⟩ := Finset.card_eq_one.1 hsdiff_card
  have he₃_mem : e₃ ∈ Et \ {e₁, e₂} := by rw [he₃_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at he₃_mem
  refine ⟨(e₁, e₂, e₃), he₁.1, he₂.1, hne12, Ne.symm he₃_mem.2.1, Ne.symm he₃_mem.2.2, ?_⟩
  ext e
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro he
    by_cases h1 : e = e₁
    · exact Or.inl h1
    · by_cases h2 : e = e₂
      · exact Or.inr (Or.inl h2)
      · have hs : e ∈ Et \ {e₁, e₂} := Finset.mem_sdiff.2 ⟨he, by simp [h1, h2]⟩
        rw [he₃_eq, Finset.mem_singleton] at hs
        exact Or.inr (Or.inr hs)
  · rintro (rfl | rfl | rfl)
    · exact he₁_Et
    · exact he₂_Et
    · exact he₃_mem.1

/-- Two-edge triangle replacement bound: `|E(G)| + 3 * Q ≤ F_2(n + k)`. -/
theorem two_edge_triangle_replacement_bound {n k : ℕ}
    (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (M : Fin k → Finset (Sym2 (Fin n)))
    (hM : ∀ i : Fin k, IsInducedMatching G (M i))
    (hDisj : Pairwise (fun i j : Fin k => Disjoint (M i) (M j))) :
    G.edgeFinset.card + 3 * (coveredTrianglesGe2 G M).card ≤ F (n + k) 2 := by
  set T2 := coveredTrianglesGe2 G M
  let U : Finset (Sym2 (Fin n)) := Finset.univ.biUnion M
  let f : {t : Finset (Fin n) // t ∈ T2} → Sym2 (Fin n) × Sym2 (Fin n) × Sym2 (Fin n) :=
    fun x => (exists_triple_of_mem_coveredTrianglesGe2 hM x.2).choose
  have hf : ∀ x : {t : Finset (Fin n) // t ∈ T2},
      (f x).1 ∈ U ∧ (f x).2.1 ∈ U ∧
      (f x).1 ≠ (f x).2.1 ∧ (f x).1 ≠ (f x).2.2 ∧ (f x).2.1 ≠ (f x).2.2 ∧
      G.edgeFinset.filter (fun e => e ∈ x.1.sym2) = {(f x).1, (f x).2.1, (f x).2.2} :=
    fun x => (exists_triple_of_mem_coveredTrianglesGe2 hM x.2).choose_spec
  have hmem1 : ∀ x, (f x).1 ∈ G.edgeFinset ∧ (f x).1 ∈ x.1.sym2 := fun x => by
    have : (f x).1 ∈ G.edgeFinset.filter (fun e => e ∈ x.1.sym2) := by rw [(hf x).2.2.2.2.2]; simp
    exact Finset.mem_filter.1 this
  have hmem2 : ∀ x, (f x).2.1 ∈ G.edgeFinset ∧ (f x).2.1 ∈ x.1.sym2 := fun x => by
    have : (f x).2.1 ∈ G.edgeFinset.filter (fun e => e ∈ x.1.sym2) := by rw [(hf x).2.2.2.2.2]; simp
    exact Finset.mem_filter.1 this
  have hmem3 : ∀ x, (f x).2.2 ∈ G.edgeFinset ∧ (f x).2.2 ∈ x.1.sym2 := fun x => by
    have : (f x).2.2 ∈ G.edgeFinset.filter (fun e => e ∈ x.1.sym2) := by rw [(hf x).2.2.2.2.2]; simp
    exact Finset.mem_filter.1 this
  have hT2_clique : ∀ x : {t : Finset (Fin n) // t ∈ T2}, x.1 ∈ G.cliqueFinset 3 :=
    fun x => (Finset.mem_filter.1 x.2).1
  let K1 : Finset (Sym2 (Fin n)) := T2.attach.image (fun x => (f x).1)
  let K2 : Finset (Sym2 (Fin n)) := T2.attach.image (fun x => (f x).2.1)
  let D : Finset (Sym2 (Fin n)) := T2.attach.image (fun x => (f x).2.2)
  let K : Finset (Sym2 (Fin n)) := K1 ∪ K2
  have hinj1 : Function.Injective (fun x : {t : Finset (Fin n) // t ∈ T2} => (f x).1) := by
    intro x y h
    dsimp only at h
    apply Subtype.ext
    exact triangle_eq_of_edge_mem hAdm (hT2_clique x) (hT2_clique y)
      (hmem1 x).1 (hmem1 x).2 (by rw [h]; exact (hmem1 y).2)
  have hinj2 : Function.Injective (fun x : {t : Finset (Fin n) // t ∈ T2} => (f x).2.1) := by
    intro x y h
    dsimp only at h
    apply Subtype.ext
    exact triangle_eq_of_edge_mem hAdm (hT2_clique x) (hT2_clique y)
      (hmem2 x).1 (hmem2 x).2 (by rw [h]; exact (hmem2 y).2)
  have hinj3 : Function.Injective (fun x : {t : Finset (Fin n) // t ∈ T2} => (f x).2.2) := by
    intro x y h
    dsimp only at h
    apply Subtype.ext
    exact triangle_eq_of_edge_mem hAdm (hT2_clique x) (hT2_clique y)
      (hmem3 x).1 (hmem3 x).2 (by rw [h]; exact (hmem3 y).2)
  have hDisjK1K2 : Disjoint K1 K2 := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he₁
    obtain ⟨y, -, heq⟩ := Finset.mem_image.1 he₂
    have hxy : x = y := Subtype.ext <|
      triangle_eq_of_edge_mem hAdm (hT2_clique x) (hT2_clique y)
        (hmem1 x).1 (hmem1 x).2 (heq ▸ (hmem2 y).2)
    subst hxy
    exact (hf x).2.2.1 heq.symm
  have hDisjKD : Disjoint K D := by
    rw [Finset.disjoint_left]
    intro e heK heD
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 heD
    rcases Finset.mem_union.1 heK with he₁ | he₂
    · obtain ⟨x, -, heq⟩ := Finset.mem_image.1 he₁
      have hxy : x = y := Subtype.ext <|
        triangle_eq_of_edge_mem hAdm (hT2_clique x) (hT2_clique y)
          (hmem1 x).1 (hmem1 x).2 (heq ▸ (hmem3 y).2)
      subst hxy
      exact (hf x).2.2.2.1 heq
    · obtain ⟨x, -, heq⟩ := Finset.mem_image.1 he₂
      have hxy : x = y := Subtype.ext <|
        triangle_eq_of_edge_mem hAdm (hT2_clique x) (hT2_clique y)
          (hmem2 x).1 (hmem2 x).2 (heq ▸ (hmem3 y).2)
      subst hxy
      exact (hf x).2.2.2.2.1 heq
  have hD_sub : D ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he
    exact (hmem3 x).1
  have hK_sub_U : K ⊆ U := by
    intro e he
    rcases Finset.mem_union.1 he with he₁ | he₂
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he₁
      exact (hf x).1
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he₂
      exact (hf x).2.1
  have hD_card : D.card = T2.card := by
    rw [Finset.card_image_of_injective _ hinj3, Finset.card_attach]
  have hK_card : K.card = 2 * T2.card := by
    rw [Finset.card_union_of_disjoint hDisjK1K2, Finset.card_image_of_injective _ hinj1,
      Finset.card_image_of_injective _ hinj2, Finset.card_attach]
    omega
  -- Delete D from G to form G', and restrict M to K to form M'
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ s(u, v) ∉ D
      symm := fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  let M' : Fin k → Finset (Sym2 (Fin n)) := fun i => M i ∩ K
  have hM'_ind : ∀ i : Fin k, IsInducedMatching G' (M' i) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_inter.1 he with ⟨heM, heK⟩
      have heG : e ∈ G.edgeFinset := (hM i).1 heM
      have heNotD : e ∉ D := Finset.disjoint_left.1 hDisjKD heK
      induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG ⊢
      exact ⟨heG, heNotD⟩
    · intro u e₁ he₁ e₂ he₂ hu₁ hu₂
      exact (hM i).2.1 u e₁ (Finset.mem_inter.1 he₁).1 e₂ (Finset.mem_inter.1 he₂).1 hu₁ hu₂
    · intro u hu w hw huw
      obtain ⟨e', he', hue'⟩ := mem_edgeSupport_iff.1 hu
      have huM : u ∈ edgeSupport (M i) :=
        mem_edgeSupport_iff.2 ⟨e', (Finset.mem_inter.1 he').1, hue'⟩
      obtain ⟨e'', he'', hwe''⟩ := mem_edgeSupport_iff.1 hw
      have hwM : w ∈ edgeSupport (M i) :=
        mem_edgeSupport_iff.2 ⟨e'', (Finset.mem_inter.1 he'').1, hwe''⟩
      have hswM : s(u, w) ∈ M i := (hM i).2.2 u huM w hwM huw.1
      have heq : s(u, w) = e' :=
        (hM i).2.1 u s(u, w) hswM e' (Finset.mem_inter.1 he').1
          (Sym2.mem_iff.2 (Or.inl rfl)) hue'
      exact heq.symm ▸ he'
  have hM'_disj : Pairwise (fun i j : Fin k => Disjoint (M' i) (M' j)) := fun i j hij =>
    (hDisj hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hM'_biUnion : Finset.univ.biUnion M' = K := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, M', Finset.mem_inter]
    constructor
    · rintro ⟨_, -, heK⟩; exact heK
    · intro heK
      obtain ⟨i, -, heM⟩ := Finset.mem_biUnion.1 (hK_sub_U heK)
      exact ⟨i, heM, heK⟩
  have hM'_sum : ∑ i : Fin k, (M' i).card = 2 * T2.card := by
    have hPair : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint M' :=
      fun i _ j _ hij => hM'_disj hij
    rw [← Finset.card_biUnion hPair, hM'_biUnion, hK_card]
  -- Form H := inducedMatchingExtension G' M' and prove Admissible H 2
  let H : SimpleGraph (Fin (n + k)) := inducedMatchingExtension G' M'
  have hH_tri_one : ∀ e' ∈ H.edgeFinset, (trianglesContaining H e').card = 1 := by
    intro e' he'
    induction e' using Sym2.ind with | _ a b =>
    have hab : H.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he'
    rcases fin_add_cases a with ⟨u, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases fin_add_cases b with ⟨v, rfl⟩ | ⟨j, rfl⟩
    · -- Old edge s(Fin.castAdd k u, Fin.castAdd k v)
      have huv' : G'.Adj u v := (ext_adj_castAdd_castAdd G' M' u v).1 hab
      have huvG : G.Adj u v := huv'.1
      have huv_notD : s(u, v) ∉ D := huv'.2
      obtain ⟨w₀, ⟨huw₀, hvw₀⟩, hw₀_uniq⟩ := existsUnique_common_neighbor_of_admissible_two hAdm huvG
      have ht0_clique : ({u, v, w₀} : Finset (Fin n)) ∈ G.cliqueFinset 3 :=
        SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨huvG, huw₀, hvw₀⟩)
      rw [card_trianglesContaining_eq_card_commonNeighbors H hab]
      by_cases hK : s(u, v) ∈ K
      · -- Type B: covered old edge in K -> unique new common neighbor, zero old common neighbors
        have hmem_bi : s(u, v) ∈ Finset.univ.biUnion M' := by rwa [hM'_biUnion]
        obtain ⟨i₀, -, hi₀⟩ := Finset.mem_biUnion.1 hmem_bi
        have hu_i₀ : u ∈ edgeSupport (M' i₀) :=
          mem_edgeSupport_iff.2 ⟨s(u, v), hi₀, Sym2.mem_iff.2 (Or.inl rfl)⟩
        have hv_i₀ : v ∈ edgeSupport (M' i₀) :=
          mem_edgeSupport_iff.2 ⟨s(u, v), hi₀, Sym2.mem_iff.2 (Or.inr rfl)⟩
        have hCommon :
            Finset.univ.filter (fun z : Fin (n + k) =>
              H.Adj (Fin.castAdd k u) z ∧ H.Adj (Fin.castAdd k v) z) =
            {Fin.natAdd n i₀} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rcases fin_add_cases z with ⟨w, rfl⟩ | ⟨j, rfl⟩
          · rw [ext_adj_castAdd_castAdd, ext_adj_castAdd_castAdd]
            constructor
            · rintro ⟨huw', hvw'⟩
              have hw_eq : w = w₀ := hw₀_uniq w ⟨huw'.1, hvw'.1⟩
              subst w
              -- Identify the unique T2-triangle containing s(u, v)
              have hx_exists : ∃ x : {t : Finset (Fin n) // t ∈ T2}, x.1 = {u, v, w₀} := by
                rcases Finset.mem_union.1 hK with he₁ | he₂
                · obtain ⟨x, -, heq⟩ := Finset.mem_image.1 he₁
                  refine ⟨x, triangle_eq_of_edge_mem hAdm (hT2_clique x) ht0_clique
                    (hmem1 x).1 (hmem1 x).2 ?_⟩
                  rw [heq, Finset.mem_sym2_iff]
                  intro q hq; rcases Sym2.mem_iff.1 hq with rfl | rfl <;> simp
                · obtain ⟨x, -, heq⟩ := Finset.mem_image.1 he₂
                  refine ⟨x, triangle_eq_of_edge_mem hAdm (hT2_clique x) ht0_clique
                    (hmem2 x).1 (hmem2 x).2 ?_⟩
                  rw [heq, Finset.mem_sym2_iff]
                  intro q hq; rcases Sym2.mem_iff.1 hq with rfl | rfl <;> simp
              obtain ⟨x, hx_eq⟩ := hx_exists
              have he3_D : (f x).2.2 ∈ D := Finset.mem_image.2 ⟨x, Finset.mem_attach _ _, rfl⟩
              have he3_sym : (f x).2.2 ∈ ({u, v, w₀} : Finset (Fin n)).sym2 := hx_eq ▸ (hmem3 x).2
              have he3_edge : (f x).2.2 ∈ G.edgeFinset := (hmem3 x).1
              have he3_cases : (f x).2.2 = s(u, v) ∨ (f x).2.2 = s(u, w₀) ∨ (f x).2.2 = s(v, w₀) := by
                generalize he3_def : (f x).2.2 = e₃ at he3_sym he3_edge
                induction e₃ using Sym2.ind with | _ p q =>
                have hpq : G.Adj p q := by simpa [SimpleGraph.mem_edgeFinset] using he3_edge
                have hp : p ∈ ({u, v, w₀} : Finset (Fin n)) :=
                  (Finset.mem_sym2_iff.1 he3_sym) p (Sym2.mem_iff.2 (Or.inl rfl))
                have hq : q ∈ ({u, v, w₀} : Finset (Fin n)) :=
                  (Finset.mem_sym2_iff.1 he3_sym) q (Sym2.mem_iff.2 (Or.inr rfl))
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
                rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
                all_goals try exact absurd rfl hpq.ne
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl Sym2.eq_swap
                · exact Or.inr (Or.inr rfl)
                · exact Or.inr (Or.inl Sym2.eq_swap)
                · exact Or.inr (Or.inr Sym2.eq_swap)
              rcases he3_cases with h | h | h
              · exact absurd (h ▸ he3_D) huv_notD
              · exact absurd (h ▸ he3_D) huw'.2
              · exact absurd (h ▸ he3_D) hvw'.2
            · intro h
              exact absurd h (castAdd_ne_natAdd w i₀)
          · rw [ext_adj_castAdd_natAdd, ext_adj_castAdd_natAdd]
            constructor
            · rintro ⟨hu_j, hv_j⟩
              have hmem_j : s(u, v) ∈ M' j := (hM'_ind j).2.2 u hu_j v hv_j huv'
              by_cases hji : j = i₀
              · exact congrArg (Fin.natAdd n) hji
              · exact absurd hi₀ (Finset.disjoint_left.1 (hM'_disj hji) hmem_j)
            · intro h
              rw [Fin.natAdd_injective k n h]
              exact ⟨hu_i₀, hv_i₀⟩
        rw [hCommon, Finset.card_singleton]
      · -- Type C: uncovered old edge not in K -> unique old common neighbor, zero new common neighbors
        have ht0_notT2 : ({u, v, w₀} : Finset (Fin n)) ∉ T2 := by
          intro ht0_in
          let x : {t : Finset (Fin n) // t ∈ T2} := ⟨{u, v, w₀}, ht0_in⟩
          have huv_in_Et : s(u, v) ∈ G.edgeFinset.filter (fun e => e ∈ x.1.sym2) := by
            refine Finset.mem_filter.2 ⟨by simpa [SimpleGraph.mem_edgeFinset] using huvG, ?_⟩
            rw [Finset.mem_sym2_iff]
            intro q hq; rcases Sym2.mem_iff.1 hq with rfl | rfl <;> simp [x]
          rw [(hf x).2.2.2.2.2] at huv_in_Et
          simp only [Finset.mem_insert, Finset.mem_singleton] at huv_in_Et
          rcases huv_in_Et with h | h | h
          · exact hK (Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, Finset.mem_attach _ _, h.symm⟩))
          · exact hK (Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, Finset.mem_attach _ _, h.symm⟩))
          · exact huv_notD (Finset.mem_image.2 ⟨x, Finset.mem_attach _ _, h.symm⟩)
        have huw₀_notD : s(u, w₀) ∉ D := by
          intro hD
          obtain ⟨x, -, heq⟩ := Finset.mem_image.1 hD
          have hx_eq : x.1 = {u, v, w₀} :=
            triangle_eq_of_edge_mem hAdm (hT2_clique x) ht0_clique
              (hmem3 x).1 (hmem3 x).2 (by
                rw [heq, Finset.mem_sym2_iff]
                intro q hq; rcases Sym2.mem_iff.1 hq with rfl | rfl <;> simp)
          exact ht0_notT2 (hx_eq ▸ x.2)
        have hvw₀_notD : s(v, w₀) ∉ D := by
          intro hD
          obtain ⟨x, -, heq⟩ := Finset.mem_image.1 hD
          have hx_eq : x.1 = {u, v, w₀} :=
            triangle_eq_of_edge_mem hAdm (hT2_clique x) ht0_clique
              (hmem3 x).1 (hmem3 x).2 (by
                rw [heq, Finset.mem_sym2_iff]
                intro q hq; rcases Sym2.mem_iff.1 hq with rfl | rfl <;> simp)
          exact ht0_notT2 (hx_eq ▸ x.2)
        have hCommon :
            Finset.univ.filter (fun z : Fin (n + k) =>
              H.Adj (Fin.castAdd k u) z ∧ H.Adj (Fin.castAdd k v) z) =
            {Fin.castAdd k w₀} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rcases fin_add_cases z with ⟨w, rfl⟩ | ⟨j, rfl⟩
          · rw [ext_adj_castAdd_castAdd, ext_adj_castAdd_castAdd]
            constructor
            · rintro ⟨huw', hvw'⟩
              exact congrArg (Fin.castAdd k) (hw₀_uniq w ⟨huw'.1, hvw'.1⟩)
            · intro h
              rw [Fin.castAdd_injective n k h]
              exact ⟨⟨huw₀, huw₀_notD⟩, ⟨hvw₀, hvw₀_notD⟩⟩
          · rw [ext_adj_castAdd_natAdd, ext_adj_castAdd_natAdd]
            constructor
            · rintro ⟨hu_j, hv_j⟩
              have hmem : s(u, v) ∈ M' j := (hM'_ind j).2.2 u hu_j v hv_j huv'
              exact absurd (Finset.mem_inter.1 hmem).2 hK
            · intro h
              exact absurd h.symm (castAdd_ne_natAdd w₀ j)
        rw [hCommon, Finset.card_singleton]
    · -- New edge s(Fin.castAdd k u, Fin.natAdd n j)
      have hu : u ∈ edgeSupport (M' j) := (ext_adj_castAdd_natAdd G' M' u j).1 hab
      rw [Sym2.eq_swap]
      exact new_edge_triangles_eq_one_of_inducedMatching G' M' hM'_ind j u hu
    · -- New edge s(Fin.natAdd n i, Fin.castAdd k v)
      have hv : v ∈ edgeSupport (M' i) := (ext_adj_natAdd_castAdd G' M' i v).1 hab
      exact new_edge_triangles_eq_one_of_inducedMatching G' M' hM'_ind i v hv
    · exact absurd hab (not_ext_adj_natAdd_natAdd G' M' i j)
  have hH_adm : Admissible H 2 :=
    ⟨fun e' he' => Finset.card_pos.1 (by rw [hH_tri_one e' he']; omega),
     fun e' he' => by rw [hH_tri_one e' he']⟩
  have hH_card : H.edgeFinset.card = G.edgeFinset.card + 3 * T2.card := by
    have hG'_card :
        (@SimpleGraph.edgeFinset (Fin n) G'
          (@SimpleGraph.fintypeEdgeSet _ G' Sym2.instFintype (Classical.decRel _))).card =
          (G.edgeFinset \ D).card := by
      refine Finset.card_bij (fun e _ => e) ?_ (fun _ _ _ _ h => h) ?_
      · intro e he
        induction e using Sym2.ind with | _ u v =>
        have huv : G'.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using he
        exact Finset.mem_sdiff.2 ⟨by simpa [SimpleGraph.mem_edgeFinset] using huv.1, huv.2⟩
      · intro e he
        induction e using Sym2.ind with | _ u v =>
        rcases Finset.mem_sdiff.1 he with ⟨heG, heNotD⟩
        have huvG : G.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using heG
        exact ⟨s(u, v), by simpa [SimpleGraph.mem_edgeFinset] using And.intro huvG heNotD, rfl⟩
    rw [card_edgeFinset_inducedMatchingExtension G' M' hM'_ind, hG'_card,
      Finset.card_sdiff_of_subset hD_sub, hD_card, hM'_sum]
    have hT2_le : T2.card ≤ G.edgeFinset.card := hD_card ▸ Finset.card_le_card hD_sub
    omega
  rw [← hH_card]
  exact card_le_F hH_adm

/-- Combined replacement and sampling bound yielding `Q = o(F_2(n))` and the `1/2`-ceiling. -/
theorem extremizer_multi_covered_triangles_bound {n k : ℕ}
    (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (M : Fin k → Finset (Sym2 (Fin n)))
    (hM : ∀ i : Fin k, IsInducedMatching G (M i))
    (hDisj : Pairwise (fun i j : Fin k => Disjoint (M i) (M j))) :
    (G.edgeFinset.card + 3 * (coveredTrianglesGe2 G M).card) * Nat.choose n 3 ≤
      Nat.choose (n + k) 3 * F n 2 :=
  calc (G.edgeFinset.card + 3 * (coveredTrianglesGe2 G M).card) * Nat.choose n 3
      ≤ F (n + k) 2 * Nat.choose n 3 :=
        Nat.mul_le_mul_right _ (two_edge_triangle_replacement_bound G hAdm M hM hDisj)
    _ ≤ Nat.choose (n + k) 3 * F n 2 :=
        random_vertex_sampling_bound n k 2 hn le_rfl

end TwoEdgeReplacement

end Erdos600InducedMatching
