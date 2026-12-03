module

public import Defs
import RepairLemma
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Structural Reductions for Erdős #600 Extremizers

Proves two unconditional structural reductions:
1. `structural_reduction_vertex_deletion`: `2 * (F_r(n) - F_r(n - 1)) ≤ (r + 1) * δ(G)`
   for any `F_r(n)`-extremizer `G` (`n ≥ 2`, `r ≥ 2`).
2. `structural_reduction_far_pair`: if an `F_r(n)`-extremizer `G` has distinct vertices
   `u ≠ v` with no walk of length `≤ 3`, then `2 * F_r(n) ≤ n * (e(n, r + 1) - e(n, r))`.
-/

@[expose] public section

namespace Erdos600Intervals

section VertexDeletion

open Classical

private noncomputable def delGraph {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    SimpleGraph {x : Fin n // x ≠ v} where
  Adj x y :=
    G.Adj x.1 y.1 ∧ ¬ (G.Adj v x.1 ∧ G.Adj v y.1 ∧ (trianglesContaining G s(x.1, y.1)).card = 1)
  symm _ _ h := ⟨G.symm h.1, fun ⟨hvx, hvy, hc⟩ =>
    h.2 ⟨hvy, hvx, by simpa [Sym2.eq_swap] using hc⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h.1⟩

private lemma delGraph_adm {n r : ℕ} {G : SimpleGraph (Fin n)} (hAdm : IsAdmissible n r G)
    (v : Fin n) : IsAdmissibleOn r (delGraph G v) := by
  constructor
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    have h1 : (delGraph G v).Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hG : G.Adj x.1 y.1 := h1.1
    have heG : s(x.1, y.1) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hG
    have hcn_pos : 0 < (commonNeighborsEdge G s(x.1, y.1)).card := by
      rw [← card_trianglesContaining_eq_card_commonNeighborsEdge G hG]
      exact Finset.card_pos.2 (hAdm.1 s(x.1, y.1) heG)
    have hw_ex : ∃ w ∈ commonNeighborsEdge G s(x.1, y.1), w ≠ v := by
      by_cases hvmem : v ∈ commonNeighborsEdge G s(x.1, y.1)
      · have hvadj : G.Adj v x.1 ∧ G.Adj v y.1 := by
          rw [mem_commonNeighborsEdge] at hvmem
          exact ⟨hvmem.1.symm, hvmem.2.symm⟩
        have hne1 : (trianglesContaining G s(x.1, y.1)).card ≠ 1 :=
          fun hcard => h1.2 ⟨hvadj.1, hvadj.2, hcard⟩
        have hge1 : 1 ≤ (commonNeighborsEdge G s(x.1, y.1)).card := hcn_pos
        have hne1' : (commonNeighborsEdge G s(x.1, y.1)).card ≠ 1 := by
          rwa [← card_trianglesContaining_eq_card_commonNeighborsEdge G hG]
        have hge2 : 2 ≤ (commonNeighborsEdge G s(x.1, y.1)).card := by omega
        have hsub : ((commonNeighborsEdge G s(x.1, y.1)).erase v).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hvmem]
          omega
        obtain ⟨w, hw⟩ := hsub
        exact ⟨w, Finset.erase_subset _ _ hw, (Finset.mem_erase.1 hw).1⟩
      · obtain ⟨w, hw⟩ := Finset.card_pos.1 hcn_pos
        exact ⟨w, hw, fun heq => hvmem (heq ▸ hw)⟩
    obtain ⟨w, hw, hwv⟩ := hw_ex
    rw [mem_commonNeighborsEdge] at hw
    let z : {x : Fin n // x ≠ v} := ⟨w, hwv⟩
    have hxz : (delGraph G v).Adj x z := by
      refine ⟨hw.1, ?_⟩
      rintro ⟨hvx, hvw, hc1⟩
      have hcn_eq : (commonNeighborsEdge G s(x.1, w)).card = 1 := by
        rw [← card_trianglesContaining_eq_card_commonNeighborsEdge G hw.1]
        exact hc1
      have hv_mem : v ∈ commonNeighborsEdge G s(x.1, w) := by
        simpa [mem_commonNeighborsEdge] using ⟨hvx.symm, hvw.symm⟩
      have hy_mem : y.1 ∈ commonNeighborsEdge G s(x.1, w) := by
        simpa [mem_commonNeighborsEdge] using ⟨hG, hw.2.symm⟩
      have hy_ne_v : y.1 ≠ v := y.2
      have h2 : 2 ≤ (commonNeighborsEdge G s(x.1, w)).card := by
        calc 2 = ({v, y.1} : Finset (Fin n)).card := (Finset.card_pair hy_ne_v.symm).symm
          _ ≤ (commonNeighborsEdge G s(x.1, w)).card := by
            refine Finset.card_le_card ?_
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption
      omega
    have hyz : (delGraph G v).Adj y z := by
      refine ⟨hw.2, ?_⟩
      rintro ⟨hvy, hvw, hc1⟩
      have hcn_eq : (commonNeighborsEdge G s(y.1, w)).card = 1 := by
        rw [← card_trianglesContaining_eq_card_commonNeighborsEdge G hw.2]
        exact hc1
      have hv_mem : v ∈ commonNeighborsEdge G s(y.1, w) := by
        simpa [mem_commonNeighborsEdge] using ⟨hvy.symm, hvw.symm⟩
      have hx_mem : x.1 ∈ commonNeighborsEdge G s(y.1, w) := by
        simpa [mem_commonNeighborsEdge] using ⟨hG.symm, hw.1.symm⟩
      have hx_ne_v : x.1 ≠ v := x.2
      have h2 : 2 ≤ (commonNeighborsEdge G s(y.1, w)).card := by
        calc 2 = ({v, x.1} : Finset (Fin n)).card := (Finset.card_pair hx_ne_v.symm).symm
          _ ≤ (commonNeighborsEdge G s(y.1, w)).card := by
            refine Finset.card_le_card ?_
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption
      omega
    refine ⟨{x, y, z}, ?_⟩
    simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.is3Clique_triple_iff, Finset.mem_sym2_iff, Sym2.mem_iff]
    exact ⟨⟨h1, hxz, hyz⟩, fun a ha => by rcases ha with rfl | rfl <;> simp⟩
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    have h1 : (delGraph G v).Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hG : G.Adj x.1 y.1 := h1.1
    rw [card_trianglesContaining_eq_card_commonNeighborsEdge (delGraph G v) h1]
    have hinj : (commonNeighborsEdge (delGraph G v) s(x, y)).card ≤
        (commonNeighborsEdge G s(x.1, y.1)).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro z hz
        simp only [Finset.mem_coe, mem_commonNeighborsEdge] at hz ⊢
        exact ⟨hz.1.1, hz.2.1⟩
      · intro a _ b _ hab
        exact Subtype.ext hab
    have heG : s(x.1, y.1) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hG
    calc (commonNeighborsEdge (delGraph G v) s(x, y)).card
        ≤ (commonNeighborsEdge G s(x.1, y.1)).card := hinj
      _ = (trianglesContaining G s(x.1, y.1)).card :=
          (card_trianglesContaining_eq_card_commonNeighborsEdge G hG).symm
      _ ≤ r - 1 := hAdm.2 s(x.1, y.1) heG

private noncomputable def nbrSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    SimpleGraph (G.neighborFinset v) where
  Adj a b := G.Adj a.1 b.1
  symm _ _ h := G.symm h
  loopless := ⟨fun a h => G.loopless.irrefl a.1 h⟩

private lemma nbrSubgraph_edges_le {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hAdm : IsAdmissible n r G) (v : Fin n) :
    2 * (nbrSubgraph G v).edgeFinset.card ≤ (r - 1) * G.degree v := by
  have hH_deg : ∀ a : G.neighborFinset v, (nbrSubgraph G v).degree a ≤ r - 1 := by
    intro a
    have hva : G.Adj v a.1 := (G.mem_neighborFinset v a.1).1 a.2
    have heva : s(v, a.1) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hva
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc ((nbrSubgraph G v).neighborFinset a).card
        ≤ (commonNeighborsEdge G s(v, a.1)).card := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro b hb
            simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, nbrSubgraph] at hb
            have hvb : G.Adj v b.1 := (G.mem_neighborFinset v b.1).1 b.2
            simpa [mem_commonNeighborsEdge] using ⟨hvb, hb⟩
          · intro x _ y _ hxy; exact Subtype.ext hxy
      _ = (trianglesContaining G s(v, a.1)).card :=
          (card_trianglesContaining_eq_card_commonNeighborsEdge G hva).symm
      _ ≤ r - 1 := hAdm.2 s(v, a.1) heva
  have hhand := (nbrSubgraph G v).sum_degrees_eq_twice_card_edges
  calc 2 * (nbrSubgraph G v).edgeFinset.card
      = ∑ a : G.neighborFinset v, (nbrSubgraph G v).degree a := hhand.symm
    _ ≤ ∑ _a : G.neighborFinset v, (r - 1) := Finset.sum_le_sum fun a _ => hH_deg a
    _ = Fintype.card (G.neighborFinset v) * (r - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = (r - 1) * G.degree v := by
        rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]

private lemma delGraph_card_diff {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.edgeFinset.card - (delGraph G v).edgeFinset.card ≤
      G.degree v + (nbrSubgraph G v).edgeFinset.card := by
  let emb : {x : Fin n // x ≠ v} ↪ Fin n := Function.Embedding.subtype _
  let G1mapped : Finset (Sym2 (Fin n)) := (delGraph G v).edgeFinset.map emb.sym2Map
  have hG1_sub : G1mapped ⊆ G.edgeFinset := by
    intro e he
    rw [Finset.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.ind with | _ x y =>
    have h1 : (delGraph G v).Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he'
    simpa [SimpleGraph.mem_edgeFinset, emb] using h1.1
  let incV : Finset (Sym2 (Fin n)) := (G.neighborFinset v).image (fun w => s(v, w))
  let embH : (G.neighborFinset v) ↪ Fin n := Function.Embedding.subtype _
  let Hmapped : Finset (Sym2 (Fin n)) := (nbrSubgraph G v).edgeFinset.map embH.sym2Map
  have hdiff_sub : G.edgeFinset \ G1mapped ⊆ incV ∪ Hmapped := by
    intro e he
    rw [Finset.mem_sdiff] at he
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he.1
    by_cases ha : a = v
    · subst ha
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨b, (G.mem_neighborFinset a b).2 hab, rfl⟩)
    · by_cases hb : b = v
      · subst hb
        refine Finset.mem_union_left _ (Finset.mem_image.2
          ⟨a, (G.mem_neighborFinset b a).2 hab.symm, Sym2.eq_swap⟩)
      · have hnot1 : ¬ (delGraph G v).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro h1
          apply he.2
          refine Finset.mem_map.2 ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
          simpa [SimpleGraph.mem_edgeFinset] using h1
        have hbad : G.Adj v a ∧ G.Adj v b ∧ (trianglesContaining G s(a, b)).card = 1 := by
          by_contra hnb
          exact hnot1 ⟨hab, hnb⟩
        refine Finset.mem_union_right _ (Finset.mem_map.2
          ⟨s(⟨a, (G.mem_neighborFinset v a).2 hbad.1⟩, ⟨b, (G.mem_neighborFinset v b).2 hbad.2.1⟩),
            ?_, rfl⟩)
        simpa [SimpleGraph.mem_edgeFinset, nbrSubgraph] using hab
  have hincV_card : incV.card ≤ G.degree v := by
    calc incV.card ≤ (G.neighborFinset v).card := Finset.card_image_le
      _ = G.degree v := SimpleGraph.card_neighborFinset_eq_degree G v
  have hHmapped_card : Hmapped.card = (nbrSubgraph G v).edgeFinset.card := Finset.card_map _
  have hcard_eq : G.edgeFinset.card - (delGraph G v).edgeFinset.card =
      (G.edgeFinset \ G1mapped).card := by
    rw [Finset.card_sdiff_of_subset hG1_sub, Finset.card_map]
  rw [hcard_eq]
  calc (G.edgeFinset \ G1mapped).card
      ≤ (incV ∪ Hmapped).card := Finset.card_le_card hdiff_sub
    _ ≤ incV.card + Hmapped.card := Finset.card_union_le _ _
    _ ≤ G.degree v + (nbrSubgraph G v).edgeFinset.card := Nat.add_le_add hincV_card hHmapped_card.le

/-- Vertex-deletion structural reduction for any `F_r(n)`-extremizer (`n ≥ 2`). -/
theorem structural_reduction_vertex_deletion (n r : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (G : SimpleGraph (Fin n)) (hAdm : IsAdmissible n r G)
    (hExt : open Classical in G.edgeFinset.card = F n r) :
    open Classical in 2 * (F n r - F (n - 1) r) ≤ (r + 1) * G.minDegree := by
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (by omega)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hV'_card : Fintype.card {x : Fin n // x ≠ v} = n - 1 := by
    simp [Fintype.card_subtype_compl]
  have hF1 : (delGraph G v).edgeFinset.card ≤ F (n - 1) r :=
    card_le_F_of_equiv (delGraph_adm hAdm v) (Fintype.equivFinOfCardEq hV'_card)
  have hdiff_card := delGraph_card_diff G v
  have hH_edges := nbrSubgraph_edges_le hAdm v
  rw [hv, ← hExt]
  have h2 : 2 * (G.edgeFinset.card - F (n - 1) r) ≤
      2 * (G.edgeFinset.card - (delGraph G v).edgeFinset.card) := by
    omega
  calc 2 * (G.edgeFinset.card - F (n - 1) r)
      ≤ 2 * (G.edgeFinset.card - (delGraph G v).edgeFinset.card) := h2
    _ ≤ 2 * (G.degree v + (nbrSubgraph G v).edgeFinset.card) := Nat.mul_le_mul_left 2 hdiff_card
    _ = 2 * G.degree v + 2 * (nbrSubgraph G v).edgeFinset.card := by ring
    _ ≤ 2 * G.degree v + (r - 1) * G.degree v := Nat.add_le_add_left hH_edges _
    _ = (2 + (r - 1)) * G.degree v := by ring
    _ = (r + 1) * G.degree v := by
        have : 2 + (r - 1) = r + 1 := by omega
        rw [this]

end VertexDeletion

section FarPair

open Classical

private lemma no_adj_of_far {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hfar : ∀ p : G.Walk u v, 3 < p.length) : ¬ G.Adj u v := by
  intro hadj
  have h := hfar (.cons hadj .nil)
  simp at h

private lemma no_commonNeighbor_of_far {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hfar : ∀ p : G.Walk u v, 3 < p.length) (w : Fin n) : ¬ (G.Adj u w ∧ G.Adj v w) := by
  rintro ⟨huw, hvw⟩
  have h := hfar (.cons huw (.cons hvw.symm .nil))
  simp at h

private lemma no_crossEdge_of_far {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hfar : ∀ p : G.Walk u v, 3 < p.length) {x y : Fin n}
    (hux : G.Adj u x) (hvy : G.Adj v y) : ¬ G.Adj x y := by
  intro hxy
  have h := hfar (.cons hux (.cons hxy (.cons hvy.symm .nil)))
  simp at h

private def mergedGraph {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (h_noadj : ¬ G.Adj u v) (huv : u ≠ v) : SimpleGraph {x : Fin n // x ≠ u} where
  Adj x y :=
    G.Adj x.1 y.1 ∨ (x = ⟨v, huv.symm⟩ ∧ G.Adj u y.1) ∨ (y = ⟨v, huv.symm⟩ ∧ G.Adj u x.1)
  symm _ _ h := by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl (G.symm h)
    · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
  loopless := ⟨fun x h => by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact G.loopless.irrefl x.1 h
    · exact h_noadj h
    · exact h_noadj h⟩

private noncomputable def mergeMap {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    Fin n → {x : Fin n // x ≠ u} :=
  fun x => if hx : x = u then ⟨v, huv.symm⟩ else ⟨x, hx⟩

private lemma mergedGraph_card {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (huv : u ≠ v) (hfar : ∀ p : G.Walk u v, 3 < p.length) :
    (mergedGraph G (no_adj_of_far hfar) huv).edgeFinset.card = G.edgeFinset.card := by
  have h_noadj := no_adj_of_far hfar
  have h_nocn := no_commonNeighbor_of_far hfar
  let φ := mergeMap u v huv
  let v' : {x : Fin n // x ≠ u} := ⟨v, huv.symm⟩
  have hφ_u : φ u = v' := by simp [φ, mergeMap, v']
  symm
  refine Finset.card_bij (fun e _ => Sym2.map φ e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.map_pair_eq]
    by_cases ha : a = u
    · subst ha
      have hb : b ≠ a := hab.ne.symm
      rw [hφ_u]
      exact Or.inr (Or.inl ⟨rfl, by simpa [φ, mergeMap, hb] using hab⟩)
    · by_cases hb : b = u
      · subst hb
        rw [hφ_u]
        exact Or.inr (Or.inr ⟨rfl, by simpa [φ, mergeMap, ha] using hab.symm⟩)
      · exact Or.inl (by simpa [φ, mergeMap, ha, hb] using hab)
  · intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    have ha1b1 : G.Adj a₁ b₁ := by simpa [SimpleGraph.mem_edgeFinset] using he₁
    have ha2b2 : G.Adj a₂ b₂ := by simpa [SimpleGraph.mem_edgeFinset] using he₂
    simp only [Sym2.map_pair_eq, Sym2.eq_iff] at heq
    have hφ_eq : ∀ x y w z : Fin n, G.Adj x w → G.Adj y z →
        φ x = φ y → φ w = φ z → x = y ∧ w = z := by
      intro x y w z hxw hyz hxy hwz
      have hxy' : x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
        by_cases hx : x = u <;> by_cases hy : y = u
        · exact Or.inl (hx.trans hy.symm)
        · subst hx
          have hvy : v' = ⟨y, hy⟩ := by simpa [φ, mergeMap, hy, v'] using hxy
          exact Or.inr (Or.inl ⟨rfl, (congrArg Subtype.val hvy).symm⟩)
        · subst hy
          have hxv : ⟨x, hx⟩ = v' := by simpa [φ, mergeMap, hx, v'] using hxy
          exact Or.inr (Or.inr ⟨congrArg Subtype.val hxv, rfl⟩)
        · left
          have h1 : (φ x).1 = (φ y).1 := congrArg Subtype.val hxy
          simpa [φ, mergeMap, hx, hy] using h1
      have hwz' : w = z ∨ (w = u ∧ z = v) ∨ (w = v ∧ z = u) := by
        by_cases hw : w = u <;> by_cases hz : z = u
        · exact Or.inl (hw.trans hz.symm)
        · subst hw
          have hvz : v' = ⟨z, hz⟩ := by simpa [φ, mergeMap, hz, v'] using hwz
          exact Or.inr (Or.inl ⟨rfl, (congrArg Subtype.val hvz).symm⟩)
        · subst hz
          have hwu : ⟨w, hw⟩ = v' := by simpa [φ, mergeMap, hw, v'] using hwz
          exact Or.inr (Or.inr ⟨congrArg Subtype.val hwu, rfl⟩)
        · left
          have h1 : (φ w).1 = (φ z).1 := congrArg Subtype.val hwz
          simpa [φ, mergeMap, hw, hz] using h1
      rcases hxy' with rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rcases hwz' with rfl | ⟨hw, hz⟩ | ⟨hw, hz⟩
        · exact ⟨rfl, rfl⟩
        · rw [hw] at hxw; rw [hz] at hyz; exact absurd ⟨hxw.symm, hyz.symm⟩ (h_nocn x)
        · rw [hw] at hxw; rw [hz] at hyz; exact absurd ⟨hyz.symm, hxw.symm⟩ (h_nocn x)
      · rcases hwz' with rfl | ⟨hw, hz⟩ | ⟨hw, hz⟩
        · rw [hx] at hxw; rw [hy] at hyz; exact absurd ⟨hxw, hyz⟩ (h_nocn w)
        · rw [hx, hw] at hxw; exact absurd hxw (G.loopless.irrefl u)
        · rw [hx, hw] at hxw; exact absurd hxw h_noadj
      · rcases hwz' with rfl | ⟨hw, hz⟩ | ⟨hw, hz⟩
        · rw [hx] at hxw; rw [hy] at hyz; exact absurd ⟨hyz, hxw⟩ (h_nocn w)
        · rw [hx, hw] at hxw; exact absurd hxw (fun h => h_noadj h.symm)
        · rw [hx, hw] at hxw; exact absurd hxw (G.loopless.irrefl v)
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := hφ_eq a₁ a₂ b₁ b₂ ha1b1 ha2b2 h1 h2
      rfl
    · obtain ⟨rfl, rfl⟩ := hφ_eq a₁ b₂ b₁ a₂ ha1b1 ha2b2.symm h1 h2
      exact Sym2.eq_swap
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    have hxy : (mergedGraph G h_noadj huv).Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
    rcases hxy with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine ⟨s(x.1, y.1), ?_, ?_⟩
      · simpa [SimpleGraph.mem_edgeFinset] using h
      · simp [φ, mergeMap, x.2, y.2]
    · refine ⟨s(u, y.1), ?_, ?_⟩
      · simpa [SimpleGraph.mem_edgeFinset] using h
      · simp [φ, mergeMap, y.2]
    · refine ⟨s(x.1, u), ?_, ?_⟩
      · simpa [SimpleGraph.mem_edgeFinset] using h.symm
      · simp [φ, mergeMap, x.2]

private lemma mergedGraph_adm {n r : ℕ} {G : SimpleGraph (Fin n)} (hAdm : IsAdmissible n r G)
    {u v : Fin n} (huv : u ≠ v) (hfar : ∀ p : G.Walk u v, 3 < p.length) :
    IsAdmissibleOn r (mergedGraph G (no_adj_of_far hfar) huv) := by
  have h_noadj := no_adj_of_far hfar
  have h_nocn := no_commonNeighbor_of_far hfar
  have h_nocross : ∀ {x y : Fin n}, G.Adj u x → G.Adj v y → ¬ G.Adj x y :=
    fun hux hvy => no_crossEdge_of_far hfar hux hvy
  let V' := {x : Fin n // x ≠ u}
  let v' : V' := ⟨v, huv.symm⟩
  let G' := mergedGraph G h_noadj huv
  let φ := mergeMap u v huv
  have hφ_u : φ u = v' := by simp [φ, mergeMap, v']
  have hφ_v : φ v = v' := by simp [φ, mergeMap, huv.symm, v']
  have hφ_eq_v' : ∀ w : Fin n, w ≠ u → φ w = v' → w = v := by
    intro w hwu hEq
    have h1 := congrArg Subtype.val hEq
    simpa [φ, mergeMap, hwu, v'] using h1
  have h_adj_v' : ∀ {y : V'}, y ≠ v' → (G'.Adj v' y ↔ G.Adj v y.1 ∨ G.Adj u y.1) := by
    intro y hy
    dsimp only [G', mergedGraph]
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨hyv, _⟩)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hyv hy
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
  have h_adj_ne : ∀ {x y : V'}, x ≠ v' → y ≠ v' → (G'.Adj x y ↔ G.Adj x.1 y.1) := by
    intro x y hx hy
    simp [G', mergedGraph, hx, hy, v']
  have h_bij_common : ∀ (a b : Fin n) (x y : V'),
      G.Adj a b → φ a = x → φ b = y →
      (∀ w ∈ commonNeighborsEdge G s(a, b), G'.Adj x (φ w) ∧ G'.Adj y (φ w)) →
      (∀ z ∈ commonNeighborsEdge G' s(x, y), ∃ w ∈ commonNeighborsEdge G s(a, b), φ w = z) →
      (commonNeighborsEdge G' s(x, y)).card = (commonNeighborsEdge G s(a, b)).card := by
    intro a b x y _ _ _ hmap hsurj
    symm
    refine Finset.card_bij (fun w _ => φ w) ?_ ?_ ?_
    · intro w hw
      rw [mem_commonNeighborsEdge]
      exact hmap w hw
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [mem_commonNeighborsEdge] at hw₁ hw₂
      by_contra hne
      by_cases h1 : w₁ = u <;> by_cases h2 : w₂ = u
      · exact hne (h1.trans h2.symm)
      · subst h1
        dsimp only at heq
        rw [hφ_u] at heq
        have hw2v : w₂ = v := hφ_eq_v' w₂ h2 heq.symm
        subst hw2v
        exact h_nocn a ⟨hw₁.1.symm, hw₂.1.symm⟩
      · subst h2
        dsimp only at heq
        rw [hφ_u] at heq
        have hw1v : w₁ = v := hφ_eq_v' w₁ h1 heq
        subst hw1v
        exact h_nocn a ⟨hw₂.1.symm, hw₁.1.symm⟩
      · have h12 : (φ w₁).1 = (φ w₂).1 := congrArg Subtype.val heq
        simp only [φ, mergeMap, h1, h2, dite_false] at h12
        exact hne h12
    · intro z hz
      obtain ⟨w, hw, hzw⟩ := hsurj z hz
      exact ⟨w, hw, hzw⟩
  have hcard_cn : ∀ {x y : V'}, G'.Adj x y →
      ∃ a b : Fin n, G.Adj a b ∧ (commonNeighborsEdge G' s(x, y)).card =
        (commonNeighborsEdge G s(a, b)).card := by
    intro x y hxy
    rcases hxy with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · by_cases hx : x = v'
      · subst hx
        have hy : y ≠ v' := fun hy => by subst hy; exact G.loopless.irrefl v h
        refine ⟨v, y.1, h, h_bij_common v y.1 v' y h hφ_v (by simp [φ, mergeMap, y.2]) ?_ ?_⟩
        · intro w hw
          rw [mem_commonNeighborsEdge] at hw
          have hwu : w ≠ u := fun hwu => by subst hwu; exact h_noadj hw.1.symm
          have hwv : w ≠ v := hw.1.ne.symm
          have hφw_ne : φ w ≠ v' := fun hEq => hwv (hφ_eq_v' w hwu hEq)
          refine ⟨(h_adj_v' hφw_ne).2 (Or.inl (by simpa [φ, mergeMap, hwu] using hw.1)),
            (h_adj_ne hy hφw_ne).2 (by simpa [φ, mergeMap, hwu] using hw.2)⟩
        · intro z hz
          rw [mem_commonNeighborsEdge] at hz
          have hzv : z ≠ v' := fun hzv => by subst hzv; exact G'.loopless.irrefl v' hz.1
          have hzy : G.Adj y.1 z.1 := (h_adj_ne hy hzv).1 hz.2
          rcases (h_adj_v' hzv).1 hz.1 with hvz | huz
          · exact ⟨z.1, by simp [mem_commonNeighborsEdge, hvz, hzy], by simp [φ, mergeMap, z.2]⟩
          · exact absurd hzy.symm (h_nocross huz h)
      · by_cases hy : y = v'
        · subst hy
          refine ⟨x.1, v, h, h_bij_common x.1 v x v' h (by simp [φ, mergeMap, x.2]) hφ_v ?_ ?_⟩
          · intro w hw
            rw [mem_commonNeighborsEdge] at hw
            have hwu : w ≠ u := fun hwu => by subst hwu; exact h_noadj hw.2.symm
            have hwv : w ≠ v := hw.2.ne.symm
            have hφw_ne : φ w ≠ v' := fun hEq => hwv (hφ_eq_v' w hwu hEq)
            refine ⟨(h_adj_ne hx hφw_ne).2 (by simpa [φ, mergeMap, hwu] using hw.1),
              (h_adj_v' hφw_ne).2 (Or.inl (by simpa [φ, mergeMap, hwu] using hw.2))⟩
          · intro z hz
            rw [mem_commonNeighborsEdge] at hz
            have hzv : z ≠ v' := fun hzv => by subst hzv; exact G'.loopless.irrefl v' hz.2
            have hxz : G.Adj x.1 z.1 := (h_adj_ne hx hzv).1 hz.1
            rcases (h_adj_v' hzv).1 hz.2 with hvz | huz
            · exact ⟨z.1, by simp [mem_commonNeighborsEdge, hxz, hvz], by simp [φ, mergeMap, z.2]⟩
            · exact absurd hxz.symm (h_nocross huz h.symm)
        · refine ⟨x.1, y.1, h, h_bij_common x.1 y.1 x y h
              (by simp [φ, mergeMap, x.2]) (by simp [φ, mergeMap, y.2]) ?_ ?_⟩
          · intro w hw
            rw [mem_commonNeighborsEdge] at hw
            by_cases hwu : w = u
            · subst hwu
              rw [hφ_u]
              exact ⟨G'.symm ((h_adj_v' hx).2 (Or.inr hw.1.symm)),
                G'.symm ((h_adj_v' hy).2 (Or.inr hw.2.symm))⟩
            · by_cases hwv : w = v
              · subst hwv
                rw [hφ_v]
                exact ⟨G'.symm ((h_adj_v' hx).2 (Or.inl hw.1.symm)),
                  G'.symm ((h_adj_v' hy).2 (Or.inl hw.2.symm))⟩
              · have hφw_ne : φ w ≠ v' := fun hEq => hwv (hφ_eq_v' w hwu hEq)
                exact ⟨(h_adj_ne hx hφw_ne).2 (by simpa [φ, mergeMap, hwu] using hw.1),
                  (h_adj_ne hy hφw_ne).2 (by simpa [φ, mergeMap, hwu] using hw.2)⟩
          · intro z hz
            rw [mem_commonNeighborsEdge] at hz
            by_cases hzv : z = v'
            · subst hzv
              rcases (h_adj_v' hx).1 (G'.symm hz.1) with hxv | hxu <;>
                rcases (h_adj_v' hy).1 (G'.symm hz.2) with hyv | hyu
              · exact ⟨v, by simp [mem_commonNeighborsEdge, hxv.symm, hyv.symm], hφ_v⟩
              · exact absurd h.symm (h_nocross hyu hxv)
              · exact absurd h (h_nocross hxu hyv)
              · exact ⟨u, by simp [mem_commonNeighborsEdge, hxu.symm, hyu.symm], hφ_u⟩
            · exact ⟨z.1, by simp [mem_commonNeighborsEdge,
                  (h_adj_ne hx hzv).1 hz.1, (h_adj_ne hy hzv).1 hz.2], by simp [φ, mergeMap, z.2]⟩
    · have hy : y ≠ v' := fun hy => by subst hy; exact h_noadj h
      refine ⟨u, y.1, h, h_bij_common u y.1 v' y h hφ_u (by simp [φ, mergeMap, y.2]) ?_ ?_⟩
      · intro w hw
        rw [mem_commonNeighborsEdge] at hw
        have hwu : w ≠ u := hw.1.ne.symm
        have hwv : w ≠ v := fun hwv => by subst hwv; exact h_noadj hw.1
        have hφw_ne : φ w ≠ v' := fun hEq => hwv (hφ_eq_v' w hwu hEq)
        exact ⟨(h_adj_v' hφw_ne).2 (Or.inr (by simpa [φ, mergeMap, hwu] using hw.1)),
          (h_adj_ne hy hφw_ne).2 (by simpa [φ, mergeMap, hwu] using hw.2)⟩
      · intro z hz
        rw [mem_commonNeighborsEdge] at hz
        have hzv : z ≠ v' := fun hzv => by subst hzv; exact G'.loopless.irrefl v' hz.1
        have hyz : G.Adj y.1 z.1 := (h_adj_ne hy hzv).1 hz.2
        rcases (h_adj_v' hzv).1 hz.1 with hvz | huz
        · exact absurd hyz (h_nocross h hvz)
        · exact ⟨z.1, by simp [mem_commonNeighborsEdge, huz, hyz], by simp [φ, mergeMap, z.2]⟩
    · have hx : x ≠ v' := fun hx => by subst hx; exact h_noadj h
      refine ⟨x.1, u, h.symm, h_bij_common x.1 u x v' h.symm (by simp [φ, mergeMap, x.2]) hφ_u ?_ ?_⟩
      · intro w hw
        rw [mem_commonNeighborsEdge] at hw
        have hwu : w ≠ u := hw.2.ne.symm
        have hwv : w ≠ v := fun hwv => by subst hwv; exact h_noadj hw.2
        have hφw_ne : φ w ≠ v' := fun hEq => hwv (hφ_eq_v' w hwu hEq)
        exact ⟨(h_adj_ne hx hφw_ne).2 (by simpa [φ, mergeMap, hwu] using hw.1),
          (h_adj_v' hφw_ne).2 (Or.inr (by simpa [φ, mergeMap, hwu] using hw.2))⟩
      · intro z hz
        rw [mem_commonNeighborsEdge] at hz
        have hzv : z ≠ v' := fun hzv => by subst hzv; exact G'.loopless.irrefl v' hz.2
        have hxz : G.Adj x.1 z.1 := (h_adj_ne hx hzv).1 hz.1
        rcases (h_adj_v' hzv).1 hz.2 with hvz | huz
        · exact absurd hxz (h_nocross h hvz)
        · exact ⟨z.1, by simp [mem_commonNeighborsEdge, hxz, huz], by simp [φ, mergeMap, z.2]⟩
  constructor
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    have hxy : G'.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
    obtain ⟨a, b, hab, hcn_eq⟩ := hcard_cn hxy
    have hab_mem : s(a, b) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hab
    rw [← Finset.card_pos, card_trianglesContaining_eq_card_commonNeighborsEdge G' hxy, hcn_eq,
      ← card_trianglesContaining_eq_card_commonNeighborsEdge G hab]
    exact Finset.card_pos.2 (hAdm.1 s(a, b) hab_mem)
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    have hxy : G'.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
    obtain ⟨a, b, hab, hcn_eq⟩ := hcard_cn hxy
    have hab_mem : s(a, b) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hab
    rw [card_trianglesContaining_eq_card_commonNeighborsEdge G' hxy, hcn_eq,
      ← card_trianglesContaining_eq_card_commonNeighborsEdge G hab]
    exact hAdm.2 s(a, b) hab_mem

private def cloneGraph {V' : Type} (G' : SimpleGraph V') (w0 : V') :
    SimpleGraph (V' ⊕ Unit) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G'.Adj x y
    | Sum.inl x, Sum.inr () => G'.Adj x w0
    | Sum.inr (), Sum.inl y => G'.Adj w0 y
    | Sum.inr (), Sum.inr () => False
  symm a b h := by
    rcases a with x | ⟨⟩ <;> rcases b with y | ⟨⟩
    · exact G'.symm h
    · exact G'.symm h
    · exact G'.symm h
    · exact False.elim h
  loopless := ⟨fun a h => by
    rcases a with x | ⟨⟩
    · exact G'.loopless.irrefl x h
    · exact False.elim h⟩

private lemma cloneGraph_adm {V' : Type} [Fintype V'] [DecidableEq V'] {r : ℕ}
    (hr : 1 ≤ r) {G' : SimpleGraph V'} (hG'_adm : IsAdmissibleOn r G') (w0 : V') :
    IsAdmissibleOn (r + 1) (cloneGraph G' w0) := by
  let πc : V' ⊕ Unit → V' := Sum.elim id (fun _ => w0)
  let Gclone := cloneGraph G' w0
  have hproj_adj : ∀ {a b : V' ⊕ Unit}, Gclone.Adj a b → G'.Adj (πc a) (πc b) := by
    intro a b h
    rcases a with x | ⟨⟩ <;> rcases b with y | ⟨⟩ <;> simp [Gclone, cloneGraph, πc] at h ⊢ <;> exact h
  have hcn_clone : ∀ {a b : V' ⊕ Unit}, Gclone.Adj a b →
      (commonNeighborsEdge Gclone s(a, b)).card =
        (commonNeighborsEdge G' s(πc a, πc b)).card +
          (if w0 ∈ commonNeighborsEdge G' s(πc a, πc b) then 1 else 0) := by
    intro a b hab
    have hmaps : ∀ z ∈ commonNeighborsEdge Gclone s(a, b),
        πc z ∈ commonNeighborsEdge G' s(πc a, πc b) := by
      intro z hz
      rw [mem_commonNeighborsEdge] at hz ⊢
      exact ⟨hproj_adj hz.1, hproj_adj hz.2⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := πc) (t := commonNeighborsEdge G' s(πc a, πc b))
      (fun z hz => hmaps z hz)]
    have hfib : ∀ w ∈ commonNeighborsEdge G' s(πc a, πc b),
        ((commonNeighborsEdge Gclone s(a, b)).filter (fun z => πc z = w)).card =
          (if w = w0 then 2 else 1) := by
      intro w hw
      rw [mem_commonNeighborsEdge] at hw
      have hadj_of_proj : ∀ {p q : V' ⊕ Unit}, G'.Adj (πc p) (πc q) → Gclone.Adj p q := by
        intro p q hpq
        rcases p with xp | ⟨⟩ <;> rcases q with yq | ⟨⟩
        · exact hpq
        · exact hpq
        · exact hpq
        · exact absurd hpq (G'.loopless.irrefl w0)
      have hadj_lift : ∀ z : V' ⊕ Unit, πc z = w → Gclone.Adj a z ∧ Gclone.Adj b z := by
        intro z hz
        have hw' : G'.Adj (πc a) (πc z) ∧ G'.Adj (πc b) (πc z) := by simpa [hz] using hw
        exact ⟨hadj_of_proj hw'.1, hadj_of_proj hw'.2⟩
      by_cases hww0 : w = w0
      · rw [if_pos hww0]
        have hset : (commonNeighborsEdge Gclone s(a, b)).filter (fun z => πc z = w) =
            {Sum.inl w0, Sum.inr ()} := by
          ext z
          rcases z with z' | ⟨⟩
          · simp only [Finset.mem_filter, mem_commonNeighborsEdge, Finset.mem_insert,
              Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
            constructor
            · rintro ⟨_, hz⟩; exact hz.trans hww0
            · intro hz; subst hz; exact ⟨hadj_lift _ hww0.symm, hww0.symm⟩
          · simp only [Finset.mem_filter, mem_commonNeighborsEdge, Finset.mem_insert,
              Finset.mem_singleton, reduceCtorEq, or_true, iff_true]
            exact ⟨hadj_lift _ hww0.symm, hww0.symm⟩
        rw [hset, Finset.card_pair (by simp)]
      · rw [if_neg hww0]
        have hset : (commonNeighborsEdge Gclone s(a, b)).filter (fun z => πc z = w) =
            {Sum.inl w} := by
          ext z
          rcases z with z' | ⟨⟩
          · simp only [Finset.mem_filter, mem_commonNeighborsEdge, Finset.mem_singleton,
              Sum.inl.injEq]
            constructor
            · rintro ⟨_, hz⟩; exact hz
            · intro hz; subst hz; exact ⟨hadj_lift _ rfl, rfl⟩
          · simp only [Finset.mem_filter, mem_commonNeighborsEdge, Finset.mem_singleton,
              reduceCtorEq, iff_false]
            rintro ⟨_, hz⟩; exact hww0 hz.symm
        rw [hset, Finset.card_singleton]
    rw [Finset.sum_congr rfl hfib]
    have hsplit : ∀ w : V', (if w = w0 then 2 else 1) = 1 + (if w = w0 then 1 else 0) := by
      intro w; split_ifs <;> rfl
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_ite_eq']
  constructor
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    have hab : Gclone.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hpab : G'.Adj (πc a) (πc b) := hproj_adj hab
    have hge1 : 1 ≤ (commonNeighborsEdge G' s(πc a, πc b)).card := by
      rw [← card_trianglesContaining_eq_card_commonNeighborsEdge G' hpab]
      exact Finset.card_pos.2 (hG'_adm.1 s(πc a, πc b) (by simpa [SimpleGraph.mem_edgeFinset] using hpab))
    rw [← Finset.card_pos, card_trianglesContaining_eq_card_commonNeighborsEdge Gclone hab,
      hcn_clone hab]
    omega
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    have hab : Gclone.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hpab : G'.Adj (πc a) (πc b) := hproj_adj hab
    have hle : (commonNeighborsEdge G' s(πc a, πc b)).card ≤ r - 1 := by
      rw [← card_trianglesContaining_eq_card_commonNeighborsEdge G' hpab]
      exact hG'_adm.2 s(πc a, πc b) (by simpa [SimpleGraph.mem_edgeFinset] using hpab)
    rw [card_trianglesContaining_eq_card_commonNeighborsEdge Gclone hab, hcn_clone hab,
      Nat.add_sub_cancel]
    split_ifs <;> omega

private lemma cloneGraph_card {V' : Type} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') (w0 : V') :
    G'.edgeFinset.card + G'.degree w0 ≤ (cloneGraph G' w0).edgeFinset.card := by
  let Gclone := cloneGraph G' w0
  let emb : V' ↪ V' ⊕ Unit := Function.Embedding.inl
  let E1 := G'.edgeFinset.map emb.sym2Map
  let E2 := (G'.neighborFinset w0).image (fun x => s(Sum.inl x, Sum.inr ()))
  have hE1_sub : E1 ⊆ Gclone.edgeFinset := by
    intro e he
    rw [Finset.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.ind with | _ x y =>
    simpa [SimpleGraph.mem_edgeFinset, Gclone, cloneGraph, emb] using he'
  have hE2_sub : E2 ⊆ Gclone.edgeFinset := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨x, hx, rfl⟩ := he
    simpa [SimpleGraph.mem_edgeFinset, Gclone, cloneGraph] using
      (G'.mem_neighborFinset w0 x).1 hx |>.symm
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_map] at he1
    rw [Finset.mem_image] at he2
    obtain ⟨e', -, rfl⟩ := he1
    obtain ⟨x, -, hEq⟩ := he2
    induction e' using Sym2.ind with | _ a b =>
    change s(Sum.inl x, Sum.inr ()) = s(Sum.inl a, Sum.inl b) at hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by simp)
  have hE2_card : E2.card = G'.degree w0 := by
    rw [Finset.card_image_of_injective _ (fun x y h => by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Sum.inl.inj h1
      · exact False.elim (Sum.inl_ne_inr h1)), SimpleGraph.card_neighborFinset_eq_degree]
  calc G'.edgeFinset.card + G'.degree w0
      = E1.card + E2.card := by rw [Finset.card_map, hE2_card]
    _ = (E1 ∪ E2).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ Gclone.edgeFinset.card := Finset.card_le_card (Finset.union_subset hE1_sub hE2_sub)

/-- Far-pair / diameter `≥ 4` structural reduction for any `F_r(n)`-extremizer. -/
theorem structural_reduction_far_pair (n r : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (G : SimpleGraph (Fin n)) (hAdm : IsAdmissible n r G)
    (hExt : open Classical in G.edgeFinset.card = F n r)
    (u v : Fin n) (huv : u ≠ v) (hfar : ∀ p : G.Walk u v, 3 < p.length) :
    2 * F n r ≤ n * (e n (r + 1) - e n r) := by
  let V' := {x : Fin n // x ≠ u}
  let v' : V' := ⟨v, huv.symm⟩
  let G' := mergedGraph G (no_adj_of_far hfar) huv
  have hG'_card : G'.edgeFinset.card = G.edgeFinset.card := mergedGraph_card G huv hfar
  have hG'_adm : IsAdmissibleOn r G' := mergedGraph_adm hAdm huv hfar
  haveI : Nonempty V' := ⟨v'⟩
  obtain ⟨w0, hw0⟩ := G'.exists_maximal_degree_vertex
  have hV'_card : Fintype.card V' = n - 1 := by
    simp [V', Fintype.card_subtype_compl]
  have hdeg_bound : 2 * F n r ≤ (n - 1) * G'.degree w0 := by
    have hhand := G'.sum_degrees_eq_twice_card_edges
    calc 2 * F n r
        = 2 * G.edgeFinset.card := by rw [hExt]
      _ = 2 * G'.edgeFinset.card := by rw [hG'_card]
      _ = ∑ x : V', G'.degree x := hhand.symm
      _ ≤ ∑ _x : V', G'.degree w0 :=
          Finset.sum_le_sum fun x _ => hw0 ▸ G'.degree_le_maxDegree x
      _ = (n - 1) * G'.degree w0 := by simp [hV'_card]
  let Gclone := cloneGraph G' w0
  have hclone_adm : IsAdmissibleOn (r + 1) Gclone := cloneGraph_adm (by omega) hG'_adm w0
  have hclone_card : G'.edgeFinset.card + G'.degree w0 ≤ Gclone.edgeFinset.card :=
    cloneGraph_card G' w0
  have hclone_V : Fintype.card (V' ⊕ Unit) = n := by
    rw [Fintype.card_sum, hV'_card, Fintype.card_unit]
    omega
  have hF_r1 : Gclone.edgeFinset.card ≤ F n (r + 1) :=
    card_le_F_of_equiv hclone_adm (Fintype.equivFinOfCardEq hclone_V)
  have hgap : G'.degree w0 ≤ e n (r + 1) - e n r := by
    have h1 : F n r + G'.degree w0 ≤ F n (r + 1) := by
      calc F n r + G'.degree w0
          = G.edgeFinset.card + G'.degree w0 := by rw [hExt]
        _ = G'.edgeFinset.card + G'.degree w0 := by rw [hG'_card]
        _ ≤ Gclone.edgeFinset.card := hclone_card
        _ ≤ F n (r + 1) := hF_r1
    simp only [e]
    omega
  calc 2 * F n r
      ≤ (n - 1) * G'.degree w0 := hdeg_bound
    _ ≤ n * G'.degree w0 := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
    _ ≤ n * (e n (r + 1) - e n r) := Nat.mul_le_mul_left n hgap

end FarPair

end Erdos600Intervals
