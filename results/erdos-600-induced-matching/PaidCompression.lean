module

public import Defs
public import Asymptotics
public import InducedMatching
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Same-Order Paid Compression Theorem for Erdős #600(ii)

Unconditionally formalizes the four pillars of the Same-Order Paid Compression Theorem:
1. `compressed_cap_one_admissible_and_card`: deleting `S : Finset V` from an `F_2`-admissible graph
   `G`, retaining intact triangles disjoint from `S`, and restoring selected orphaned edges via
   `k` fresh apices attached to pairwise edge-disjoint matchings `M i` that are induced in
   `compressedBaseGraph G S M` produces an `F_2`-admissible graph `compressedGraph G S M` on
   `{v : V // v ∉ S} ⊕ Fin k` with `|V| - |S| + k` vertices and `|E(G)| - 3 * B` edges.
2. `uniform_subset_cloning_admissible_and_avg` and `paid_compression_bound`: duplicating every
   vertex in an `s`-subset `U ⊆ W` of an `F_2`-admissible graph `H` on `N ≥ 2` vertices produces
   an `F_3`-admissible graph `clonedGraph H U` with triangle multiplicity in `[1, 2]`, `N + s`
   vertices, and edge count `∑ e ∈ H.edgeFinset, cloneEdgeWeight U e`; averaging over all
   `s`-subsets yields the exact cleared-denominator and real bounds on `F (N + s) 3`.
3. `lossless_compression_part_i_divergence` (Target A): eventually lossless compression (`B = 0`,
   `s ≥ 1`) gives `F_3(n) - F_2(n) ≥ 2 * F_2(n) / (n - 1)`, which with `F_2(n) / n → ∞` implies
   `F_3(n) - F_2(n) → ∞`.
4. `paid_compression_part_ii_disproof` and `paid_compression_e_part_ii_disproof` (Target B):
   infinitely often paid compression with `s / n ≥ δ ∈ (0, 1/2]` and `3B / m ≤ 2δ - δ^2 - ε`
   directly disproves `F_3(n) / F_2(n) → 1` and `e(n, 3) / e(n, 2) → 1` without tail-density
   record orders.
-/

@[expose] public section

namespace Erdos600InducedMatching

open Filter Topology

section GeneralAdmissibleHelpers

open Classical

private lemma existsUnique_common_neighbor_of_isAdmissibleOn_two {V : Type} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hAdm : IsAdmissibleOn 2 G) {x y : V} (hxy : G.Adj x y) :
    ∃! z : V, G.Adj x z ∧ G.Adj y z := by
  have he : s(x, y) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hxy
  have hge : 1 ≤ (trianglesContaining G s(x, y)).card := Finset.card_pos.2 (hAdm.1 s(x, y) he)
  have hle : (trianglesContaining G s(x, y)).card ≤ 1 := hAdm.2 s(x, y) he
  have hcard : (Finset.univ.filter (fun z : V => G.Adj x z ∧ G.Adj y z)).card = 1 := by
    rw [← card_trianglesContaining_eq_card_commonNeighbors G hxy]
    omega
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.1 hcard
  refine ⟨z, ?_, ?_⟩
  · have : z ∈ Finset.univ.filter (fun w : V => G.Adj x w ∧ G.Adj y w) := by
      rw [hz_eq]; simp
    simpa using this
  · intro w hw
    have : w ∈ Finset.univ.filter (fun u : V => G.Adj x u ∧ G.Adj y u) := by
      simpa using hw
    rw [hz_eq, Finset.mem_singleton] at this
    exact this

private lemma unique_triangle_of_isAdmissibleOn_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hAdm : IsAdmissibleOn 2 G) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ∃! t : Finset V, t ∈ G.cliqueFinset 3 ∧ e ∈ t.sym2 := by
  have hge : 1 ≤ (trianglesContaining G e).card := Finset.card_pos.2 (hAdm.1 e he)
  have hle : (trianglesContaining G e).card ≤ 1 := hAdm.2 e he
  have hcard : (trianglesContaining G e).card = 1 := by omega
  obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.1 hcard
  refine ⟨t, ?_, ?_⟩
  · have ht : t ∈ trianglesContaining G e := by rw [ht_eq]; simp
    simpa [trianglesContaining] using ht
  · intro t' ht'
    have ht'' : t' ∈ trianglesContaining G e := by simpa [trianglesContaining] using ht'
    rw [ht_eq, Finset.mem_singleton] at ht''
    exact ht''

private lemma card_triangle_edges_on {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : Finset V} (ht : t ∈ G.cliqueFinset 3) :
    (G.edgeFinset.filter (fun e => e ∈ t.sym2)).card = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
    SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
  have hset : G.edgeFinset.filter (fun e => e ∈ ({a, b, c} : Finset V).sym2) =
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

private lemma sum_edges_in_triangles_eq_on {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    3 * (G.cliqueFinset 3).card = ∑ e ∈ G.edgeFinset, (trianglesContaining G e).card := by
  calc 3 * (G.cliqueFinset 3).card
      = ∑ _t ∈ G.cliqueFinset 3, 3 := by simp [mul_comm]
    _ = ∑ t ∈ G.cliqueFinset 3, (G.edgeFinset.filter (fun e => e ∈ t.sym2)).card :=
        Finset.sum_congr rfl (fun t ht => (card_triangle_edges_on G ht).symm)
    _ = ∑ t ∈ G.cliqueFinset 3, ∑ e ∈ G.edgeFinset, (if e ∈ t.sym2 then 1 else 0) := by
        simp_rw [Finset.card_filter]
    _ = ∑ e ∈ G.edgeFinset, ∑ t ∈ G.cliqueFinset 3, (if e ∈ t.sym2 then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ e ∈ G.edgeFinset, (trianglesContaining G e).card := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [trianglesContaining, Finset.card_filter]

private lemma card_edgeFinset_eq_three_mul_cliqueFinset_on {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hAdm : IsAdmissibleOn 2 G) :
    G.edgeFinset.card = 3 * (G.cliqueFinset 3).card := by
  have hsum : ∑ e ∈ G.edgeFinset, (trianglesContaining G e).card = G.edgeFinset.card := by
    calc ∑ e ∈ G.edgeFinset, (trianglesContaining G e).card
        = ∑ _e ∈ G.edgeFinset, 1 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hge : 1 ≤ (trianglesContaining G e).card := Finset.card_pos.2 (hAdm.1 e he)
          have hle : (trianglesContaining G e).card ≤ 1 := hAdm.2 e he
          omega
      _ = G.edgeFinset.card := by simp
  linarith [sum_edges_in_triangles_eq_on G]

end GeneralAdmissibleHelpers

section PaidCapOneCompression

open Classical

private lemma mem_orphanedEdges_common_neighbor {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V}
    {u v : {v : V // v ∉ S}} (h : s(u, v) ∈ orphanedEdges G S) :
    G.Adj u.1 v.1 ∧ ∃ z ∈ S, G.Adj u.1 z ∧ G.Adj v.1 z := by
  simp only [orphanedEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.map_pair_eq] at h
  rcases h with ⟨huv, t, ht, huv_t, hcard1⟩
  have ht3 := SimpleGraph.mem_cliqueFinset_iff.1 ht
  have hu_t : u.1 ∈ t := (Finset.mem_sym2_iff.1 huv_t) u.1 (Sym2.mem_iff.2 (Or.inl rfl))
  have hv_t : v.1 ∈ t := (Finset.mem_sym2_iff.1 huv_t) v.1 (Sym2.mem_iff.2 (Or.inr rfl))
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.1 hcard1
  have hz_mem : z ∈ t ∩ S := by rw [hz_eq]; simp
  rcases Finset.mem_inter.1 hz_mem with ⟨hz_t, hz_S⟩
  have hzu : u.1 ≠ z := fun heq => u.2 (heq ▸ hz_S)
  have hzv : v.1 ≠ z := fun heq => v.2 (heq ▸ hz_S)
  exact ⟨huv, z, hz_S, ht3.1 hu_t hz_t hzu, ht3.1 hv_t hz_t hzv⟩

private lemma disjoint_retainedGraph_orphanedEdges {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hAdm : IsAdmissibleOn 2 G) (S : Finset V) :
    Disjoint (retainedGraph G S).edgeFinset (orphanedEdges G S) := by
  rw [Finset.disjoint_left]
  intro e heRet heOrph
  induction e using Sym2.ind with | _ u v =>
  have hret : (retainedGraph G S).Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using heRet
  have ⟨huv, z, hzS, huz, hvz⟩ := mem_orphanedEdges_common_neighbor heOrph
  obtain ⟨w, huw, hvw⟩ := hret.2
  obtain ⟨w₀, -, hw₀_uniq⟩ := existsUnique_common_neighbor_of_isAdmissibleOn_two hAdm huv
  have hzw : z = w.1 := (hw₀_uniq z ⟨huz, hvz⟩).trans (hw₀_uniq w.1 ⟨huw, hvw⟩).symm
  exact w.2 (hzw ▸ hzS)

private lemma compressedBaseGraph_adj_imp {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    {M : Fin k → Finset (Sym2 {v : V // v ∉ S})}
    (hOrph : ∀ i : Fin k, M i ⊆ orphanedEdges G S)
    {u v : {v : V // v ∉ S}} (h : (compressedBaseGraph G S M).Adj u v) :
    G.Adj u.1 v.1 := by
  rcases h with hret | ⟨_, i, hi⟩
  · exact hret.1
  · have hmem := hOrph i hi
    simp only [orphanedEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.map_pair_eq] at hmem
    exact hmem.1

private lemma retainedGraph_admissible {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hAdm : IsAdmissibleOn 2 G) (S : Finset V) :
    IsAdmissibleOn 2 (retainedGraph G S) := by
  let R := retainedGraph G S
  have hTriOne : ∀ e ∈ R.edgeFinset, (trianglesContaining R e).card = 1 := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huvR : R.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using he
    have huvR' := huvR
    obtain ⟨huvG, w₀, huw₀, hvw₀⟩ := huvR
    obtain ⟨z₀, -, hz₀_uniq⟩ := existsUnique_common_neighbor_of_isAdmissibleOn_two hAdm huvG
    have hw₀_eq : w₀.1 = z₀ := hz₀_uniq w₀.1 ⟨huw₀, hvw₀⟩
    have hRuw₀ : R.Adj u w₀ := ⟨huw₀, v, huvG, hvw₀.symm⟩
    have hRvw₀ : R.Adj v w₀ := ⟨hvw₀, u, huvG.symm, huw₀.symm⟩
    have hCommon :
        Finset.univ.filter (fun z : {v : V // v ∉ S} => R.Adj u z ∧ R.Adj v z) = {w₀} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨huz, hvz⟩
        have hz_eq : z.1 = z₀ := hz₀_uniq z.1 ⟨huz.1, hvz.1⟩
        exact Subtype.ext (hz_eq.trans hw₀_eq.symm)
      · rintro rfl
        exact ⟨hRuw₀, hRvw₀⟩
    rw [card_trianglesContaining_eq_card_commonNeighbors R huvR', hCommon, Finset.card_singleton]
  exact ⟨fun e he => Finset.card_pos.1 (by rw [hTriOne e he]; omega),
    fun e he => by rw [hTriOne e he]⟩

private lemma card_retainedGraph_eq_three_mul_intactTriangles {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hAdm : IsAdmissibleOn 2 G) (S : Finset V) :
    (retainedGraph G S).edgeFinset.card = 3 * (intactTriangles G S).card := by
  let R := retainedGraph G S
  rw [card_edgeFinset_eq_three_mul_cliqueFinset_on (retainedGraph_admissible hAdm S)]
  congr 1
  refine Finset.card_bij (fun t _ => t.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_
  · intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
      SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
    simp only [intactTriangles, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
      Finset.map_insert, Finset.map_singleton, Function.Embedding.coeFn_mk]
    refine ⟨SimpleGraph.is3Clique_triple_iff.2 ⟨hab.1, hac.1, hbc.1⟩, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact a.2
    · exact b.2
    · exact c.2
  · intro t₁ _ t₂ _ h
    exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ h
  · intro t ht
    simp only [intactTriangles, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht
    rcases ht with ⟨ht3, hdisj⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht3
    have ha : a ∉ S := Finset.disjoint_left.1 hdisj (by simp)
    have hb : b ∉ S := Finset.disjoint_left.1 hdisj (by simp)
    have hc : c ∉ S := Finset.disjoint_left.1 hdisj (by simp)
    let a' : {v : V // v ∉ S} := ⟨a, ha⟩
    let b' : {v : V // v ∉ S} := ⟨b, hb⟩
    let c' : {v : V // v ∉ S} := ⟨c, hc⟩
    refine ⟨{a', b', c'}, ?_, ?_⟩
    · simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
      exact ⟨⟨hab, c', hac, hbc⟩, ⟨hac, b', hab, hbc.symm⟩, ⟨hbc, a', hab.symm, hac.symm⟩⟩
    · ext x
      simp [a', b', c']

private noncomputable def restoredTriangles {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) (S : Finset V)
    (M : Fin k → Finset (Sym2 {v : V // v ∉ S})) : Finset (Finset V) :=
  (G.cliqueFinset 3).filter (fun t =>
    ¬ Disjoint t S ∧ ∃ i : Fin k, ∃ e ∈ M i, Sym2.map Subtype.val e ∈ t.sym2)

private lemma exists_triangle_of_mem_orphaned {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {e : Sym2 {v : V // v ∉ S}}
    (he : e ∈ orphanedEdges G S) :
    ∃ t : Finset V, t ∈ G.cliqueFinset 3 ∧ Sym2.map Subtype.val e ∈ t.sym2 ∧ (t ∩ S).card = 1 := by
  simp only [orphanedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact he.2

private lemma card_biUnion_M_eq_card_restoredTriangles {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hAdm : IsAdmissibleOn 2 G) (S : Finset V) {k : ℕ}
    (M : Fin k → Finset (Sym2 {v : V // v ∉ S}))
    (hOrph : ∀ i : Fin k, M i ⊆ orphanedEdges G S) :
    (Finset.univ.biUnion M).card = (restoredTriangles G S M).card := by
  have hMemOrph : ∀ e ∈ Finset.univ.biUnion M, e ∈ orphanedEdges G S := by
    intro e he
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 he
    exact hOrph i hi
  let triOf : Sym2 {v : V // v ∉ S} → Finset V := fun e =>
    if h : e ∈ orphanedEdges G S then (exists_triangle_of_mem_orphaned h).choose else ∅
  have htriOf_spec : ∀ {e : Sym2 {v : V // v ∉ S}} (h : e ∈ orphanedEdges G S),
      triOf e ∈ G.cliqueFinset 3 ∧ Sym2.map Subtype.val e ∈ (triOf e).sym2 ∧
        ((triOf e) ∩ S).card = 1 := by
    intro e h
    simpa [triOf, dif_pos h] using (exists_triangle_of_mem_orphaned h).choose_spec
  refine Finset.card_bij (fun e _ => triOf e) ?_ ?_ ?_
  · intro e he
    have heO := hMemOrph e he
    obtain ⟨ht3, het, hcard1⟩ := htriOf_spec heO
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 he
    have hnotDisj : ¬ Disjoint (triOf e) S := by
      intro hdisj
      have hinter : (triOf e) ∩ S = ∅ := Finset.disjoint_iff_inter_eq_empty.1 hdisj
      rw [hinter, Finset.card_empty] at hcard1
      omega
    exact Finset.mem_filter.2 ⟨ht3, hnotDisj, i, e, hi, het⟩
  · intro e₁ he₁ e₂ he₂ heq
    have heO₁ := hMemOrph e₁ he₁
    have heO₂ := hMemOrph e₂ he₂
    obtain ⟨ht3₁, het₁, hcard1⟩ := htriOf_spec heO₁
    obtain ⟨-, het₂, -⟩ := htriOf_spec heO₂
    set t₁ := triOf e₁
    have het₂' : Sym2.map Subtype.val e₂ ∈ t₁.sym2 := by
      change triOf e₁ = triOf e₂ at heq
      dsimp only [t₁]
      rw [heq]
      exact het₂
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have he₁G : s(u₁.1, v₁.1) ∈ G.edgeFinset := by
      have h := (Finset.mem_filter.1 heO₁).2.1
      simpa using h
    have he₂G : s(u₂.1, v₂.1) ∈ G.edgeFinset := by
      have h := (Finset.mem_filter.1 heO₂).2.1
      simpa using h
    have huv₁ : u₁.1 ≠ v₁.1 := (by simpa [SimpleGraph.mem_edgeFinset] using he₁G : G.Adj u₁.1 v₁.1).ne
    have huv₂ : u₂.1 ≠ v₂.1 := (by simpa [SimpleGraph.mem_edgeFinset] using he₂G : G.Adj u₂.1 v₂.1).ne
    have hsub₁ : ({u₁.1, v₁.1} : Finset V) ⊆ t₁ \ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_sdiff.2 ?_
      rcases hx with rfl | rfl
      · exact ⟨(Finset.mem_sym2_iff.1 het₁) u₁.1 (by simp), u₁.2⟩
      · exact ⟨(Finset.mem_sym2_iff.1 het₁) v₁.1 (by simp), v₁.2⟩
    have hsub₂ : ({u₂.1, v₂.1} : Finset V) ⊆ t₁ \ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_sdiff.2 ?_
      rcases hx with rfl | rfl
      · exact ⟨(Finset.mem_sym2_iff.1 het₂') u₂.1 (by simp), u₂.2⟩
      · exact ⟨(Finset.mem_sym2_iff.1 het₂') v₂.1 (by simp), v₂.2⟩
    have hsdiff_card : (t₁ \ S).card = 2 := by
      have hpart := Finset.card_sdiff_add_card_inter t₁ S
      rw [(SimpleGraph.mem_cliqueFinset_iff.1 ht3₁).2, hcard1] at hpart
      omega
    have heq₁ : ({u₁.1, v₁.1} : Finset V) = t₁ \ S :=
      Finset.eq_of_subset_of_card_le hsub₁ (by rw [Finset.card_pair huv₁, hsdiff_card])
    have heq₂ : ({u₂.1, v₂.1} : Finset V) = t₁ \ S :=
      Finset.eq_of_subset_of_card_le hsub₂ (by rw [Finset.card_pair huv₂, hsdiff_card])
    have hpair : ({u₁.1, v₁.1} : Finset V) = {u₂.1, v₂.1} := heq₁.trans heq₂.symm
    have hu₁_mem : u₁.1 ∈ ({u₂.1, v₂.1} : Finset V) := by rw [← hpair]; simp
    have hv₁_mem : v₁.1 ∈ ({u₂.1, v₂.1} : Finset V) := by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_mem hv₁_mem
    rcases hu₁_mem with h1 | h1 <;> rcases hv₁_mem with h2 | h2
    · exact absurd (h1.trans h2.symm) huv₁
    · rw [Subtype.ext h1, Subtype.ext h2]
    · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
    · exact absurd (h1.trans h2.symm) huv₁
  · intro t ht
    simp only [restoredTriangles, Finset.mem_filter] at ht
    rcases ht with ⟨ht3, -, i, e, hi, het⟩
    have he_bi : e ∈ Finset.univ.biUnion M := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩
    have heO := hMemOrph e he_bi
    obtain ⟨ht3', het', -⟩ := htriOf_spec heO
    have heG : Sym2.map Subtype.val e ∈ G.edgeFinset := (Finset.mem_filter.1 heO).2.1
    obtain ⟨t₀, -, ht₀_uniq⟩ := unique_triangle_of_isAdmissibleOn_two hAdm heG
    refine ⟨e, he_bi, (ht₀_uniq (triOf e) ⟨ht3', het'⟩).trans (ht₀_uniq t ⟨ht3, het⟩).symm⟩

/-- Paid cap-1 compression: deleting `S`, retaining intact triangles disjoint from `S`, and
restoring selected orphaned edges via `k` apices attached to pairwise disjoint matchings `M i`
that are induced in `compressedBaseGraph G S M` yields an `F_2`-admissible graph on
`{v : V // v ∉ S} ⊕ Fin k` with `|V| - |S| + k` vertices and `|E(G)| - 3 * B` edges. -/
theorem compressed_cap_one_admissible_and_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hAdm : IsAdmissibleOn 2 G)
    (S : Finset V) {k : ℕ} (M : Fin k → Finset (Sym2 {v : V // v ∉ S}))
    (hOrph : ∀ i : Fin k, M i ⊆ orphanedEdges G S)
    (hInd : ∀ i : Fin k, IsInducedMatching (compressedBaseGraph G S M) (M i))
    (hDisj : Pairwise (fun i j : Fin k => Disjoint (M i) (M j))) :
    let H := compressedGraph G S M
    let B := (sacrificedTriangles G S M).card
    IsAdmissibleOn 2 H ∧
    Fintype.card ({v : V // v ∉ S} ⊕ Fin k) = Fintype.card V - S.card + k ∧
    (k ≤ S.card → Fintype.card ({v : V // v ∉ S} ⊕ Fin k) = Fintype.card V - (S.card - k)) ∧
    H.edgeFinset.card + 3 * B = G.edgeFinset.card ∧
    H.edgeFinset.card = G.edgeFinset.card - 3 * B := by
  set H := compressedGraph G S M
  set G0 := compressedBaseGraph G S M
  set B := (sacrificedTriangles G S M).card
  have hTriOne : ∀ e' ∈ H.edgeFinset, (trianglesContaining H e').card = 1 := by
    intro e' he'
    induction e' using Sym2.ind with | _ a b =>
    have hab : H.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he'
    rw [card_trianglesContaining_eq_card_commonNeighbors H hab]
    rcases a with u | i <;> rcases b with v | j
    · -- Old/restored edge s(Sum.inl u, Sum.inl v)
      have huv0 : G0.Adj u v := hab
      have huvG : G.Adj u.1 v.1 := compressedBaseGraph_adj_imp hOrph huv0
      obtain ⟨w₀, ⟨huw₀, hvw₀⟩, hw₀_uniq⟩ := existsUnique_common_neighbor_of_isAdmissibleOn_two hAdm huvG
      by_cases hret : (retainedGraph G S).Adj u v
      · obtain ⟨w, huw, hvw⟩ := hret.2
        have hw_eq : w.1 = w₀ := hw₀_uniq w.1 ⟨huw, hvw⟩
        have hw₀_notS : w₀ ∉ S := hw_eq ▸ w.2
        let w' : {v : V // v ∉ S} := ⟨w₀, hw₀_notS⟩
        have huw' : G0.Adj u w' := Or.inl ⟨huw₀, v, huvG, hvw₀.symm⟩
        have hvw' : G0.Adj v w' := Or.inl ⟨hvw₀, u, huvG.symm, huw₀.symm⟩
        have hCommon :
            Finset.univ.filter (fun z : {v : V // v ∉ S} ⊕ Fin k =>
              H.Adj (Sum.inl u) z ∧ H.Adj (Sum.inl v) z) = {Sum.inl w'} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rcases z with z | m
          · constructor
            · rintro ⟨huz, hvz⟩
              have hzG1 : G.Adj u.1 z.1 := compressedBaseGraph_adj_imp hOrph huz
              have hzG2 : G.Adj v.1 z.1 := compressedBaseGraph_adj_imp hOrph hvz
              exact congrArg Sum.inl (Subtype.ext (hw₀_uniq z.1 ⟨hzG1, hzG2⟩))
            · intro h
              obtain rfl := Sum.inl.inj h
              exact ⟨huw', hvw'⟩
          · constructor
            · rintro ⟨hu_m, hv_m⟩
              have hmem : s(u, v) ∈ M m := (hInd m).2.2 u hu_m v hv_m huv0
              have hOrph_uv : s(u, v) ∈ orphanedEdges G S := hOrph m hmem
              have hRet_uv : s(u, v) ∈ (retainedGraph G S).edgeFinset := by
                simpa [SimpleGraph.mem_edgeFinset] using hret
              exact absurd hOrph_uv (Finset.disjoint_left.1 (disjoint_retainedGraph_orphanedEdges hAdm S) hRet_uv)
            · intro h
              exact absurd h.symm Sum.inl_ne_inr
        rw [hCommon, Finset.card_singleton]
      · have hG0_uv : G0.Adj u v := huv0
        rcases huv0 with hret' | ⟨_, i₀, hi₀⟩
        · exact absurd hret' hret
        · have hw₀_inS : w₀ ∈ S := by
            obtain ⟨_, z, hzS, huz, hvz⟩ := mem_orphanedEdges_common_neighbor (hOrph i₀ hi₀)
            exact (hw₀_uniq z ⟨huz, hvz⟩).symm ▸ hzS
          have hu_i₀ : u ∈ edgeSupport (M i₀) :=
            mem_edgeSupport_iff.2 ⟨s(u, v), hi₀, Sym2.mem_iff.2 (Or.inl rfl)⟩
          have hv_i₀ : v ∈ edgeSupport (M i₀) :=
            mem_edgeSupport_iff.2 ⟨s(u, v), hi₀, Sym2.mem_iff.2 (Or.inr rfl)⟩
          have hCommon :
              Finset.univ.filter (fun z : {v : V // v ∉ S} ⊕ Fin k =>
                H.Adj (Sum.inl u) z ∧ H.Adj (Sum.inl v) z) = {Sum.inr i₀} := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            rcases z with w | m
            · constructor
              · rintro ⟨huw, hvw⟩
                have hw_eq : w.1 = w₀ :=
                  hw₀_uniq w.1 ⟨compressedBaseGraph_adj_imp hOrph huw, compressedBaseGraph_adj_imp hOrph hvw⟩
                exact absurd (hw_eq ▸ hw₀_inS) w.2
              · intro h
                exact absurd h (Sum.inl_ne_inr)
            · constructor
              · rintro ⟨hu_m, hv_m⟩
                have hmem : s(u, v) ∈ M m := (hInd m).2.2 u hu_m v hv_m hG0_uv
                by_cases hmi : m = i₀
                · exact congrArg Sum.inr hmi
                · exact absurd hi₀ (Finset.disjoint_left.1 (hDisj hmi) hmem)
              · intro h
                obtain rfl := Sum.inr.inj h
                exact ⟨hu_i₀, hv_i₀⟩
          rw [hCommon, Finset.card_singleton]
    · -- Edge s(Sum.inl u, Sum.inr j)
      have hu : u ∈ edgeSupport (M j) := hab
      obtain ⟨e₀, he₀, hu_e₀⟩ := mem_edgeSupport_iff.1 hu
      obtain ⟨w₀, rfl, huw₀⟩ := exists_adj_of_mem_edge ((hInd j).1 he₀) hu_e₀
      have hw₀_supp : w₀ ∈ edgeSupport (M j) :=
        mem_edgeSupport_iff.2 ⟨s(u, w₀), he₀, Sym2.mem_iff.2 (Or.inr rfl)⟩
      have hCommon :
          Finset.univ.filter (fun z : {v : V // v ∉ S} ⊕ Fin k =>
            H.Adj (Sum.inl u) z ∧ H.Adj (Sum.inr j) z) = {Sum.inl w₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases z with w | m
        · constructor
          · rintro ⟨huw, hw_j⟩
            have hmem : s(u, w) ∈ M j := (hInd j).2.2 u hu w hw_j huw
            have heq : s(u, w) = s(u, w₀) :=
              (hInd j).2.1 u s(u, w) hmem s(u, w₀) he₀
                (Sym2.mem_iff.2 (Or.inl rfl)) (Sym2.mem_iff.2 (Or.inl rfl))
            rcases Sym2.eq_iff.1 heq with ⟨-, rfl⟩ | ⟨h1, -⟩
            · rfl
            · exact absurd h1 huw₀.ne
          · intro h
            obtain rfl := Sum.inl.inj h
            exact ⟨huw₀, hw₀_supp⟩
        · constructor
          · rintro ⟨-, h⟩
            exact absurd h (by simp [H, compressedGraph])
          · intro h
            exact absurd h.symm Sum.inl_ne_inr
      rw [hCommon, Finset.card_singleton]
    · -- Edge s(Sum.inr i, Sum.inl v)
      have hv : v ∈ edgeSupport (M i) := hab
      obtain ⟨e₀, he₀, hv_e₀⟩ := mem_edgeSupport_iff.1 hv
      obtain ⟨w₀, rfl, hvw₀⟩ := exists_adj_of_mem_edge ((hInd i).1 he₀) hv_e₀
      have hw₀_supp : w₀ ∈ edgeSupport (M i) :=
        mem_edgeSupport_iff.2 ⟨s(v, w₀), he₀, Sym2.mem_iff.2 (Or.inr rfl)⟩
      have hCommon :
          Finset.univ.filter (fun z : {v : V // v ∉ S} ⊕ Fin k =>
            H.Adj (Sum.inr i) z ∧ H.Adj (Sum.inl v) z) = {Sum.inl w₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases z with w | m
        · constructor
          · rintro ⟨hw_i, hvw⟩
            have hmem : s(v, w) ∈ M i := (hInd i).2.2 v hv w hw_i hvw
            have heq : s(v, w) = s(v, w₀) :=
              (hInd i).2.1 v s(v, w) hmem s(v, w₀) he₀
                (Sym2.mem_iff.2 (Or.inl rfl)) (Sym2.mem_iff.2 (Or.inl rfl))
            rcases Sym2.eq_iff.1 heq with ⟨-, rfl⟩ | ⟨h1, -⟩
            · rfl
            · exact absurd h1 hvw₀.ne
          · intro h
            obtain rfl := Sum.inl.inj h
            exact ⟨hw₀_supp, hvw₀⟩
        · constructor
          · rintro ⟨h, -⟩
            exact absurd h (by simp [H, compressedGraph])
          · intro h
            exact absurd h.symm Sum.inl_ne_inr
      rw [hCommon, Finset.card_singleton]
    · exact absurd hab (by simp [H, compressedGraph])
  have hH_adm : IsAdmissibleOn 2 H :=
    ⟨fun e' he' => Finset.card_pos.1 (by rw [hTriOne e' he']; omega),
     fun e' he' => by rw [hTriOne e' he']⟩
  have hCardVert : Fintype.card ({v : V // v ∉ S} ⊕ Fin k) = Fintype.card V - S.card + k := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype]
    have hEq : Finset.univ.filter (fun v : V => v ∉ S) = Finset.univ \ S := by
      ext v; simp
    rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have hCardVertSub :
      k ≤ S.card → Fintype.card ({v : V // v ∉ S} ⊕ Fin k) = Fintype.card V - (S.card - k) := by
    intro hk
    have hSle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    omega
  -- Edge count via partition of H.edgeFinset
  let inlEmb : Sym2 {v : V // v ∉ S} ↪ Sym2 ({v : V // v ∉ S} ⊕ Fin k) :=
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let baseEdges : Finset (Sym2 ({v : V // v ∉ S} ⊕ Fin k)) := G0.edgeFinset.map inlEmb
  let apexEdgesOf : Fin k → Finset (Sym2 ({v : V // v ∉ S} ⊕ Fin k)) :=
    fun i => (edgeSupport (M i)).image (fun u => s(Sum.inr i, Sum.inl u))
  let apexEdges : Finset (Sym2 ({v : V // v ∉ S} ⊕ Fin k)) := Finset.univ.biUnion apexEdgesOf
  have hHEdgeEq : H.edgeFinset = baseEdges ∪ apexEdges := by
    ext e'
    induction e' using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      Finset.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      baseEdges, apexEdges, apexEdgesOf, inlEmb, Function.Embedding.coeFn_mk]
    rcases a with u | i <;> rcases b with v | j
    · constructor
      · intro huv
        exact Or.inl ⟨s(u, v), by simpa [SimpleGraph.mem_edgeFinset] using huv, rfl⟩
      · rintro (⟨e₀, he₀, heq⟩ | ⟨i, w, -, heq⟩)
        · induction e₀ using Sym2.ind with | _ x y =>
          have hxy : G0.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he₀
          change s(Sum.inl x, Sum.inl y) = s(Sum.inl u, Sum.inl v) at heq
          rcases Sym2.eq_iff.1 heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [← Sum.inl.inj hx, ← Sum.inl.inj hy]; exact hxy
          · rw [← Sum.inl.inj hx, ← Sum.inl.inj hy]; exact hxy.symm
        · rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd h1.symm Sum.inl_ne_inr
          · exact absurd h1.symm Sum.inl_ne_inr
    · constructor
      · intro hu
        exact Or.inr ⟨j, u, hu, Sym2.eq_swap⟩
      · rintro (⟨e₀, -, heq⟩ | ⟨i, w, hw, heq⟩)
        · induction e₀ using Sym2.ind with | _ x y =>
          change s(Sum.inl x, Sum.inl y) = s(Sum.inl u, Sum.inr j) at heq
          rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact absurd h2 Sum.inl_ne_inr
          · exact absurd h1 Sum.inl_ne_inr
        · rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, h2⟩
          · exact absurd h1.symm Sum.inl_ne_inr
          · rw [← Sum.inr.inj h1, ← Sum.inl.inj h2]; exact hw
    · constructor
      · intro hv
        exact Or.inr ⟨i, v, hv, rfl⟩
      · rintro (⟨e₀, -, heq⟩ | ⟨j, w, hw, heq⟩)
        · induction e₀ using Sym2.ind with | _ x y =>
          change s(Sum.inl x, Sum.inl y) = s(Sum.inr i, Sum.inl v) at heq
          rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd h1 Sum.inl_ne_inr
          · exact absurd h2 Sum.inl_ne_inr
        · rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨-, h2⟩
          · rw [← Sum.inr.inj h1, ← Sum.inl.inj h2]; exact hw
          · exact absurd h2 Sum.inl_ne_inr
    · constructor
      · intro h; exact False.elim h
      · rintro (⟨e₀, -, heq⟩ | ⟨r, w, -, heq⟩)
        · induction e₀ using Sym2.ind with | _ x y =>
          change s(Sum.inl x, Sum.inl y) = s(Sum.inr i, Sum.inr j) at heq
          rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact absurd h1 Sum.inl_ne_inr
        · rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨-, h2⟩ <;> exact absurd h2 Sum.inl_ne_inr
  have hDisjBA : Disjoint baseEdges apexEdges := by
    rw [Finset.disjoint_left]
    intro e' heB heA
    obtain ⟨e₀, -, rfl⟩ := Finset.mem_map.1 heB
    simp only [apexEdges, apexEdgesOf, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at heA
    obtain ⟨i, w, -, heq⟩ := heA
    induction e₀ using Sym2.ind with | _ x y =>
    change s(Sum.inr i, Sum.inl w) = s(Sum.inl x, Sum.inl y) at heq
    rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact absurd h1.symm Sum.inl_ne_inr
  have hPairApex : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint apexEdgesOf := by
    intro i _ j _ hij
    show Disjoint (apexEdgesOf i) (apexEdgesOf j)
    rw [Finset.disjoint_left]
    intro e' hei hej
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hei
    obtain ⟨v, -, heq⟩ := Finset.mem_image.1 hej
    rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hij (Sum.inr.inj h1).symm
    · exact absurd h1.symm Sum.inl_ne_inr
  have hApexCard : ∀ i : Fin k, (apexEdgesOf i).card = 2 * (M i).card := by
    intro i
    have hinj : Function.Injective (fun u : {v : V // v ∉ S} => s(Sum.inr i, Sum.inl u)) := by
      intro u v huv
      rcases Sym2.eq_iff.1 huv with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact Sum.inl.inj h2
      · exact absurd h1.symm Sum.inl_ne_inr
    rw [Finset.card_image_of_injective _ hinj,
      card_edgeSupport_of_matching (hInd i).1 (hInd i).2.1]
  have hG0EdgeEq : G0.edgeFinset = (retainedGraph G S).edgeFinset ∪ (Finset.univ.biUnion M) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (hret | ⟨_, i, hi⟩)
      · exact Or.inl hret
      · exact Or.inr ⟨i, hi⟩
    · rintro (hret | ⟨i, hi⟩)
      · exact Or.inl hret
      · have hne : u ≠ v := by
          have heG := (Finset.mem_filter.1 (hOrph i hi)).2.1
          have hadj : G.Adj u.1 v.1 := by simpa using heG
          exact fun h => hadj.ne (congrArg Subtype.val h)
        exact Or.inr ⟨hne, i, hi⟩
  have hDisjRetM : Disjoint (retainedGraph G S).edgeFinset (Finset.univ.biUnion M) := by
    rw [Finset.disjoint_left]
    intro e heRet heM
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 heM
    exact Finset.disjoint_left.1 (disjoint_retainedGraph_orphanedEdges hAdm S) heRet (hOrph i hi)
  have hPairM : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint M :=
    fun i _ j _ hij => hDisj hij
  have hG0Card : G0.edgeFinset.card =
      3 * (intactTriangles G S).card + (restoredTriangles G S M).card := by
    rw [hG0EdgeEq, Finset.card_union_of_disjoint hDisjRetM,
      card_retainedGraph_eq_three_mul_intactTriangles hAdm S,
      card_biUnion_M_eq_card_restoredTriangles hAdm S M hOrph]
  have hApexSum : apexEdges.card = 2 * (restoredTriangles G S M).card := by
    rw [Finset.card_biUnion hPairApex]
    calc ∑ i : Fin k, (apexEdgesOf i).card
        = ∑ i : Fin k, 2 * (M i).card := Finset.sum_congr rfl fun i _ => hApexCard i
      _ = 2 * ∑ i : Fin k, (M i).card := (Finset.mul_sum _ _ _).symm
      _ = 2 * (Finset.univ.biUnion M).card := by rw [Finset.card_biUnion hPairM]
      _ = 2 * (restoredTriangles G S M).card := by
          rw [card_biUnion_M_eq_card_restoredTriangles hAdm S M hOrph]
  have hHCard : H.edgeFinset.card =
      3 * (intactTriangles G S).card + 3 * (restoredTriangles G S M).card := by
    rw [hHEdgeEq, Finset.card_union_of_disjoint hDisjBA, Finset.card_map, hG0Card, hApexSum]
    omega
  -- Partition G.cliqueFinset 3 into intactTriangles, restoredTriangles, and sacrificedTriangles
  have hTriPart :
      (G.cliqueFinset 3).card =
        (intactTriangles G S).card + (restoredTriangles G S M).card + B := by
    have hU1 : (intactTriangles G S) ∪ (restoredTriangles G S M) ∪ (sacrificedTriangles G S M) =
        G.cliqueFinset 3 := by
      ext t
      simp only [Finset.mem_union, intactTriangles, restoredTriangles, sacrificedTriangles,
        Finset.mem_filter]
      constructor
      · rintro ((⟨ht, -⟩ | ⟨ht, -⟩) | ⟨ht, -⟩) <;> exact ht
      · intro ht
        by_cases hds : Disjoint t S
        · exact Or.inl (Or.inl ⟨ht, hds⟩)
        · by_cases hex : ∃ i : Fin k, ∃ e ∈ M i, Sym2.map Subtype.val e ∈ t.sym2
          · exact Or.inl (Or.inr ⟨ht, hds, hex⟩)
          · exact Or.inr ⟨ht, hds, hex⟩
    have hD12 : Disjoint (intactTriangles G S) (restoredTriangles G S M) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      exact (Finset.mem_filter.1 ht2).2.1 (Finset.mem_filter.1 ht1).2
    have hD123 : Disjoint (intactTriangles G S ∪ restoredTriangles G S M)
        (sacrificedTriangles G S M) := by
      rw [Finset.disjoint_left]
      intro t ht12 ht3
      have ht3' := Finset.mem_filter.1 ht3
      rcases Finset.mem_union.1 ht12 with ht1 | ht2
      · exact ht3'.2.1 (Finset.mem_filter.1 ht1).2
      · exact ht3'.2.2 (Finset.mem_filter.1 ht2).2.2
    rw [← hU1, Finset.card_union_of_disjoint hD123, Finset.card_union_of_disjoint hD12]
  have hGCard : G.edgeFinset.card = H.edgeFinset.card + 3 * B := by
    rw [card_edgeFinset_eq_three_mul_cliqueFinset_on hAdm, hTriPart, hHCard]
    omega
  exact ⟨hH_adm, hCardVert, hCardVertSub, hGCard.symm, by omega⟩

end PaidCapOneCompression

section UniformSubsetCloning

open Classical

private lemma clonedGraph_admissible_and_card {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hAdm : IsAdmissibleOn 2 H) (U : Finset W) :
    let HU := clonedGraph H U
    (∀ e' ∈ HU.edgeFinset,
      1 ≤ (trianglesContaining HU e').card ∧ (trianglesContaining HU e').card ≤ 2) ∧
    IsAdmissibleOn 3 HU ∧
    Fintype.card (W ⊕ {w : W // w ∈ U}) = Fintype.card W + U.card ∧
    HU.edgeFinset.card = ∑ e ∈ H.edgeFinset, cloneEdgeWeight U e := by
  set HU := clonedGraph H U
  have hTriBounds : ∀ e' ∈ HU.edgeFinset,
      1 ≤ (trianglesContaining HU e').card ∧ (trianglesContaining HU e').card ≤ 2 := by
    intro e' he'
    induction e' using Sym2.ind with | _ x y =>
    have hxy : HU.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he'
    have hxyH : H.Adj (cloneProj x) (cloneProj y) := hxy
    obtain ⟨w₀, ⟨hxw₀, hyw₀⟩, hw₀_uniq⟩ := existsUnique_common_neighbor_of_isAdmissibleOn_two hAdm hxyH
    rw [card_trianglesContaining_eq_card_commonNeighbors HU hxy]
    by_cases hw₀U : w₀ ∈ U
    · have hCommon :
          Finset.univ.filter (fun z : W ⊕ {w : W // w ∈ U} => HU.Adj x z ∧ HU.Adj y z) =
            {Sum.inl w₀, Sum.inr ⟨w₀, hw₀U⟩} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hxz, hyz⟩
          have hz_eq : cloneProj z = w₀ := hw₀_uniq (cloneProj z) ⟨hxz, hyz⟩
          rcases z with w | ⟨w, hw⟩
          · exact Or.inl (congrArg Sum.inl hz_eq)
          · exact Or.inr (congrArg Sum.inr (Subtype.ext hz_eq))
        · rintro (rfl | rfl)
          · exact ⟨hxw₀, hyw₀⟩
          · exact ⟨hxw₀, hyw₀⟩
      rw [hCommon, Finset.card_pair Sum.inl_ne_inr]
      omega
    · have hCommon :
          Finset.univ.filter (fun z : W ⊕ {w : W // w ∈ U} => HU.Adj x z ∧ HU.Adj y z) =
            {Sum.inl w₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hxz, hyz⟩
          have hz_eq : cloneProj z = w₀ := hw₀_uniq (cloneProj z) ⟨hxz, hyz⟩
          rcases z with w | ⟨w, hw⟩
          · exact congrArg Sum.inl hz_eq
          · exact absurd (hz_eq ▸ hw) hw₀U
        · rintro rfl
          exact ⟨hxw₀, hyw₀⟩
      rw [hCommon, Finset.card_singleton]
      omega
  have hAdm3 : IsAdmissibleOn 3 HU :=
    ⟨fun e' he' => Finset.card_pos.1 (by have := (hTriBounds e' he').1; omega),
     fun e' he' => (hTriBounds e' he').2⟩
  have hVertCard : Fintype.card (W ⊕ {w : W // w ∈ U}) = Fintype.card W + U.card := by
    rw [Fintype.card_sum, Fintype.card_coe]
  let fiber : Sym2 W → Finset (Sym2 (W ⊕ {w : W // w ∈ U})) :=
    fun e => HU.edgeFinset.filter (fun e' => Sym2.map cloneProj e' = e)
  have hEdgeBi : HU.edgeFinset = H.edgeFinset.biUnion fiber := by
    ext e'
    simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
    constructor
    · intro he'
      refine ⟨Sym2.map cloneProj e', ?_, he', rfl⟩
      induction e' using Sym2.ind with | _ x y =>
      have hxy : HU.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he'
      simpa [SimpleGraph.mem_edgeFinset] using hxy
    · rintro ⟨_, -, he', -⟩
      exact he'
  have hFiberDisj : (H.edgeFinset : Set (Sym2 W)).PairwiseDisjoint fiber := by
    intro e₁ _ e₂ _ hne
    show Disjoint (fiber e₁) (fiber e₂)
    rw [Finset.disjoint_left]
    intro e' he₁ he₂
    exact hne ((Finset.mem_filter.1 he₁).2.symm.trans (Finset.mem_filter.1 he₂).2)
  have hFiberCard : ∀ e ∈ H.edgeFinset, (fiber e).card = cloneEdgeWeight U e := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : H.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using he
    let copySet : W → Finset (W ⊕ {w : W // w ∈ U}) :=
      fun w => if h : w ∈ U then {Sum.inl w, Sum.inr ⟨w, h⟩} else {Sum.inl w}
    have hcopy_proj : ∀ {w : W} {x : W ⊕ {w' : W // w' ∈ U}},
        x ∈ copySet w ↔ cloneProj x = w := by
      intro w x
      by_cases hw : w ∈ U
      · simp only [copySet, dif_pos hw, Finset.mem_insert, Finset.mem_singleton]
        rcases x with w' | ⟨w', hw'⟩
        · simp [cloneProj]
        · simp only [cloneProj, reduceCtorEq, Sum.inr.injEq, false_or]
          exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      · simp only [copySet, dif_neg hw, Finset.mem_singleton]
        rcases x with w' | ⟨w', hw'⟩
        · simp [cloneProj]
        · simp only [cloneProj, reduceCtorEq, false_iff]
          intro h; exact hw (h ▸ hw')
    have hcopy_card : ∀ w : W, (copySet w).card = 1 + if w ∈ U then 1 else 0 := by
      intro w
      by_cases hw : w ∈ U
      · simp [copySet, hw, Finset.card_pair Sum.inl_ne_inr]
      · simp [copySet, hw]
    have hBij : (copySet u ×ˢ copySet v).card = (fiber s(u, v)).card := by
      refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
      · rintro ⟨x, y⟩ hp
        rcases Finset.mem_product.1 hp with ⟨hx, hy⟩
        rw [hcopy_proj] at hx hy
        simp only [fiber, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Sym2.map_pair_eq]
        exact ⟨by show H.Adj (cloneProj x) (cloneProj y); rw [hx, hy]; exact huv, by rw [hx, hy]⟩
      · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
        rcases Finset.mem_product.1 hp₁ with ⟨hx₁, hy₁⟩
        rcases Finset.mem_product.1 hp₂ with ⟨hx₂, hy₂⟩
        rw [hcopy_proj] at hx₁ hy₁ hx₂ hy₂
        dsimp only at hEq
        rcases Sym2.eq_iff.1 hEq with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
        · rfl
        · exact absurd (hx₁.symm.trans (congrArg cloneProj h1) |>.trans hy₂) huv.ne
      · intro e' he'
        induction e' using Sym2.ind with | _ x y =>
        simp only [fiber, Finset.mem_filter, Sym2.map_pair_eq] at he'
        rcases Sym2.eq_iff.1 he'.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨(x, y), Finset.mem_product.2 ⟨(hcopy_proj).2 hx, (hcopy_proj).2 hy⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_product.2 ⟨(hcopy_proj).2 hy, (hcopy_proj).2 hx⟩, Sym2.eq_swap⟩
    rw [← hBij, Finset.card_product, hcopy_card u, hcopy_card v]
    rfl
  have hEdgeCard : HU.edgeFinset.card = ∑ e ∈ H.edgeFinset, cloneEdgeWeight U e := by
    rw [hEdgeBi, Finset.card_biUnion hFiberDisj]
    exact Finset.sum_congr rfl hFiberCard
  exact ⟨hTriBounds, hAdm3, hVertCard, hEdgeCard⟩

private lemma card_powersetCard_mem_one {W : Type} [Fintype W] [DecidableEq W]
    (u : W) {s : ℕ} :
    let N := Fintype.card W
    N * (((Finset.univ : Finset W).powersetCard s).filter (fun U => u ∈ U)).card =
      s * Nat.choose N s := by
  intro N
  cases s with
  | zero =>
    have hEmpty :
        (((Finset.univ : Finset W).powersetCard 0).filter (fun U => u ∈ U)) = ∅ := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, rfl⟩
      simp
    rw [hEmpty, Finset.card_empty]
    simp
  | succ s' =>
    have hBij :
        (((Finset.univ : Finset W).powersetCard (s' + 1)).filter (fun U => u ∈ U)).card =
          ((Finset.univ.erase u).powersetCard s').card := by
      refine Finset.card_bij (fun U _ => U.erase u) ?_ ?_ ?_
      · intro U hU
        rcases Finset.mem_filter.1 hU with ⟨hUp, huU⟩
        rcases Finset.mem_powersetCard.1 hUp with ⟨_, hUcard⟩
        refine Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
        · exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, Finset.mem_univ x⟩
        · rw [Finset.card_erase_of_mem huU, hUcard]
          omega
      · intro U₁ hU₁ U₂ hU₂ hEq
        have hu₁ := (Finset.mem_filter.1 hU₁).2
        have hu₂ := (Finset.mem_filter.1 hU₂).2
        dsimp only at hEq
        rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, hEq]
      · intro A hA
        rcases Finset.mem_powersetCard.1 hA with ⟨hAsub, hAcard⟩
        have huA : u ∉ A := fun hu => (Finset.mem_erase.1 (hAsub hu)).1 rfl
        refine ⟨insert u A, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩,
          Finset.mem_insert_self u A⟩, Finset.erase_insert huA⟩
        rw [Finset.card_insert_of_notMem huA, hAcard]
    rw [hBij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]
    change N * Nat.choose (N - 1) s' = (s' + 1) * Nat.choose N (s' + 1)
    have hMul := Nat.choose_mul (n := N) (k := s' + 1) (s := 1) (by omega : 1 ≤ s' + 1)
    simp only [Nat.choose_one_right, Nat.add_sub_cancel] at hMul
    linarith

private lemma card_powersetCard_mem_two {W : Type} [Fintype W] [DecidableEq W]
    {u v : W} (huv : u ≠ v) {s : ℕ} :
    let N := Fintype.card W
    (N * (N - 1)) * (((Finset.univ : Finset W).powersetCard s).filter (fun U => u ∈ U ∧ v ∈ U)).card =
      s * (s - 1) * Nat.choose N s := by
  intro N
  rcases Nat.lt_or_ge s 2 with hs2 | hs2
  · have hEmpty :
        (((Finset.univ : Finset W).powersetCard s).filter (fun U => u ∈ U ∧ v ∈ U)) = ∅ := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, hUcard⟩ huU hvU
      have hsub : ({u, v} : Finset W) ⊆ U := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair huv, hUcard] at hle
      omega
    rw [hEmpty, Finset.card_empty, mul_zero]
    have hss : s * (s - 1) = 0 := by
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp
    rw [hss, zero_mul]
  · have hBij :
        (((Finset.univ : Finset W).powersetCard s).filter (fun U => u ∈ U ∧ v ∈ U)).card =
          (((Finset.univ \ {u, v}).powersetCard (s - 2))).card := by
      refine Finset.card_bij (fun U _ => U \ {u, v}) ?_ ?_ ?_
      · intro U hU
        rcases Finset.mem_filter.1 hU with ⟨hUp, huU, hvU⟩
        rcases Finset.mem_powersetCard.1 hUp with ⟨_, hUcard⟩
        have hsub : ({u, v} : Finset W) ⊆ U := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        refine Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
        · exact Finset.mem_sdiff.2 ⟨Finset.mem_univ x, (Finset.mem_sdiff.1 hx).2⟩
        · rw [Finset.card_sdiff_of_subset hsub, hUcard, Finset.card_pair huv]
      · intro U₁ hU₁ U₂ hU₂ hEq
        rcases Finset.mem_filter.1 hU₁ with ⟨_, hu₁, hv₁⟩
        rcases Finset.mem_filter.1 hU₂ with ⟨_, hu₂, hv₂⟩
        have hsub₁ : ({u, v} : Finset W) ⊆ U₁ := by
          intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hu₁
          · rw [Finset.mem_singleton.1 hx]; exact hv₁
        have hsub₂ : ({u, v} : Finset W) ⊆ U₂ := by
          intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hu₂
          · rw [Finset.mem_singleton.1 hx]; exact hv₂
        dsimp only at hEq
        rw [← Finset.union_sdiff_of_subset hsub₁, ← Finset.union_sdiff_of_subset hsub₂, hEq]
      · intro A hA
        rcases Finset.mem_powersetCard.1 hA with ⟨hAsub, hAcard⟩
        have hDisj : Disjoint ({u, v} : Finset W) A := by
          rw [Finset.disjoint_left]
          intro x hx hxa
          exact (Finset.mem_sdiff.1 (hAsub hxa)).2 hx
        refine ⟨{u, v} ∪ A, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩,
          by simp, by simp⟩, Finset.union_sdiff_cancel_left hDisj⟩
        rw [Finset.card_union_of_disjoint hDisj, Finset.card_pair huv, hAcard]
        omega
    rw [hBij, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ ({u, v} : Finset W)), Finset.card_univ,
      Finset.card_pair huv]
    change N * (N - 1) * Nat.choose (N - 2) (s - 2) = s * (s - 1) * Nat.choose N s
    have hMul := Nat.choose_mul (n := N) (k := s) (s := 2) hs2
    have h2N : 2 * Nat.choose N 2 = N * (N - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
    have h2s : 2 * Nat.choose s 2 = s * (s - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd]
    have h2Eq : 2 * (N * (N - 1) * Nat.choose (N - 2) (s - 2)) = 2 * (s * (s - 1) * Nat.choose N s) := by
      calc 2 * (N * (N - 1) * Nat.choose (N - 2) (s - 2))
          = (2 * Nat.choose N 2) * Nat.choose (N - 2) (s - 2) * 2 := by rw [h2N]; ring
        _ = 2 * (Nat.choose N 2 * Nat.choose (N - 2) (s - 2)) * 2 := by ring
        _ = 2 * (Nat.choose N s * Nat.choose s 2) * 2 := by rw [hMul]
        _ = 2 * ((2 * Nat.choose s 2) * Nat.choose N s) := by ring
        _ = 2 * (s * (s - 1) * Nat.choose N s) := by rw [h2s]
    omega

/-- Uniform `s`-subset vertex cloning of any `F_2`-admissible graph `H` on `W` (`N = |W| ≥ 2`,
`0 ≤ s ≤ N`): every `U` of size `s` gives an `F_3`-admissible graph `clonedGraph H U` with
triangle multiplicity in `[1, 2]`, `N + s` vertices, and exact edge count
`∑ e ∈ H.edgeFinset, cloneEdgeWeight U e`; averaging over `U ∈ powersetCard s univ` yields the
cleared-denominator bound `H.edgeFinset.card * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1)) ≤
F (N + s) 3 * (N * (N - 1))`. -/
theorem uniform_subset_cloning_admissible_and_avg {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hAdm : IsAdmissibleOn 2 H)
    {s : ℕ} (hs : s ≤ Fintype.card W) (hN : 2 ≤ Fintype.card W) :
    let N := Fintype.card W
    (∀ U : Finset W, U.card = s →
      let HU := clonedGraph H U
      (∀ e' ∈ HU.edgeFinset,
        1 ≤ (trianglesContaining HU e').card ∧ (trianglesContaining HU e').card ≤ 2) ∧
      IsAdmissibleOn 3 HU ∧
      Fintype.card (W ⊕ {w : W // w ∈ U}) = N + s ∧
      HU.edgeFinset.card = ∑ e ∈ H.edgeFinset, cloneEdgeWeight U e) ∧
    (N * (N - 1)) * ∑ U ∈ (Finset.univ : Finset W).powersetCard s,
        (clonedGraph H U).edgeFinset.card =
      Nat.choose N s * (H.edgeFinset.card * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1))) ∧
    H.edgeFinset.card * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1)) ≤
      F (N + s) 3 * (N * (N - 1)) := by
  set N := Fintype.card W
  have hPerU : ∀ U : Finset W, U.card = s →
      let HU := clonedGraph H U
      (∀ e' ∈ HU.edgeFinset,
        1 ≤ (trianglesContaining HU e').card ∧ (trianglesContaining HU e').card ≤ 2) ∧
      IsAdmissibleOn 3 HU ∧
      Fintype.card (W ⊕ {w : W // w ∈ U}) = N + s ∧
      HU.edgeFinset.card = ∑ e ∈ H.edgeFinset, cloneEdgeWeight U e := by
    intro U hU
    have h := clonedGraph_admissible_and_card H hAdm U
    rw [hU] at h
    exact h
  let P : Finset (Finset W) := (Finset.univ : Finset W).powersetCard s
  have hEdgeSum :
      ∀ e ∈ H.edgeFinset,
        (N * (N - 1)) * ∑ U ∈ P, cloneEdgeWeight U e =
          Nat.choose N s * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1)) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := (by simpa [SimpleGraph.mem_edgeFinset] using he : H.Adj u v).ne
    have hW : ∀ U : Finset W, cloneEdgeWeight U s(u, v) =
        1 + (if u ∈ U then 1 else 0) + (if v ∈ U then 1 else 0) +
          (if u ∈ U ∧ v ∈ U then 1 else 0) := by
      intro U
      change (1 + if u ∈ U then 1 else 0) * (1 + if v ∈ U then 1 else 0) = _
      by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv]
    have hSumSplit :
        ∑ U ∈ P, cloneEdgeWeight U s(u, v) =
          P.card + (P.filter (fun U => u ∈ U)).card + (P.filter (fun U => v ∈ U)).card +
            (P.filter (fun U => u ∈ U ∧ v ∈ U)).card := by
      calc ∑ U ∈ P, cloneEdgeWeight U s(u, v)
          = ∑ U ∈ P, (1 + (if u ∈ U then 1 else 0) + (if v ∈ U then 1 else 0) +
              (if u ∈ U ∧ v ∈ U then 1 else 0)) := Finset.sum_congr rfl (fun U _ => hW U)
        _ = (∑ _U ∈ P, 1) + (∑ U ∈ P, if u ∈ U then 1 else 0) +
              (∑ U ∈ P, if v ∈ U then 1 else 0) +
              (∑ U ∈ P, if u ∈ U ∧ v ∈ U then 1 else 0) := by
            simp only [Finset.sum_add_distrib]
        _ = P.card + (P.filter (fun U => u ∈ U)).card + (P.filter (fun U => v ∈ U)).card +
              (P.filter (fun U => u ∈ U ∧ v ∈ U)).card := by
            simp only [Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hPcard : P.card = Nat.choose N s := by
      simp [P, Finset.card_powersetCard, N]
    have h1u := card_powersetCard_mem_one u (s := s)
    have h1v := card_powersetCard_mem_one v (s := s)
    have h2uv := card_powersetCard_mem_two huv (s := s)
    change N * (P.filter (fun U => u ∈ U)).card = s * Nat.choose N s at h1u
    change N * (P.filter (fun U => v ∈ U)).card = s * Nat.choose N s at h1v
    change N * (N - 1) * (P.filter (fun U => u ∈ U ∧ v ∈ U)).card =
      s * (s - 1) * Nat.choose N s at h2uv
    rw [hSumSplit, hPcard]
    calc (N * (N - 1)) * (Nat.choose N s + (P.filter (fun U => u ∈ U)).card +
          (P.filter (fun U => v ∈ U)).card + (P.filter (fun U => u ∈ U ∧ v ∈ U)).card)
        = (N * (N - 1)) * Nat.choose N s + (N - 1) * (N * (P.filter (fun U => u ∈ U)).card) +
          (N - 1) * (N * (P.filter (fun U => v ∈ U)).card) +
          (N * (N - 1)) * (P.filter (fun U => u ∈ U ∧ v ∈ U)).card := by ring
      _ = (N * (N - 1)) * Nat.choose N s + (N - 1) * (s * Nat.choose N s) +
          (N - 1) * (s * Nat.choose N s) + s * (s - 1) * Nat.choose N s := by
          rw [h1u, h1v, h2uv]
      _ = Nat.choose N s * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1)) := by ring
  have hAvgEq :
      (N * (N - 1)) * ∑ U ∈ P, (clonedGraph H U).edgeFinset.card =
        Nat.choose N s * (H.edgeFinset.card * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1))) := by
    calc (N * (N - 1)) * ∑ U ∈ P, (clonedGraph H U).edgeFinset.card
        = (N * (N - 1)) * ∑ U ∈ P, ∑ e ∈ H.edgeFinset, cloneEdgeWeight U e := by
          congr 1
          refine Finset.sum_congr rfl fun U hU => ?_
          exact (hPerU U (Finset.mem_powersetCard.1 hU).2).2.2.2
      _ = (N * (N - 1)) * ∑ e ∈ H.edgeFinset, ∑ U ∈ P, cloneEdgeWeight U e := by
          rw [Finset.sum_comm]
      _ = ∑ e ∈ H.edgeFinset, (N * (N - 1)) * ∑ U ∈ P, cloneEdgeWeight U e := by
          rw [Finset.mul_sum]
      _ = ∑ _e ∈ H.edgeFinset,
            Nat.choose N s * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1)) :=
          Finset.sum_congr rfl hEdgeSum
      _ = Nat.choose N s * (H.edgeFinset.card * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1))) := by
          simp [mul_assoc, mul_left_comm, mul_comm]
  have hUpper : ∑ U ∈ P, (clonedGraph H U).edgeFinset.card ≤ Nat.choose N s * F (N + s) 3 := by
    calc ∑ U ∈ P, (clonedGraph H U).edgeFinset.card
        ≤ ∑ _U ∈ P, F (N + s) 3 := by
          refine Finset.sum_le_sum fun U hU => ?_
          have hPer := hPerU U (Finset.mem_powersetCard.1 hU).2
          have hEquiv : W ⊕ {w : W // w ∈ U} ≃ Fin (N + s) :=
            Fintype.equivFinOfCardEq hPer.2.2.1
          exact card_le_F_of_emb hPer.2.1 hEquiv.toEmbedding
      _ = P.card * F (N + s) 3 := by simp
      _ = Nat.choose N s * F (N + s) 3 := by simp [P, Finset.card_powersetCard, N]
  have hChPos : 0 < Nat.choose N s := Nat.choose_pos hs
  have hMulLe :
      Nat.choose N s * (H.edgeFinset.card * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1))) ≤
        Nat.choose N s * (F (N + s) 3 * (N * (N - 1))) := by
    calc Nat.choose N s * (H.edgeFinset.card * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1)))
        = (N * (N - 1)) * ∑ U ∈ P, (clonedGraph H U).edgeFinset.card := hAvgEq.symm
      _ ≤ (N * (N - 1)) * (Nat.choose N s * F (N + s) 3) := Nat.mul_le_mul_left _ hUpper
      _ = Nat.choose N s * (F (N + s) 3 * (N * (N - 1))) := by ring
  have hFinal :
      H.edgeFinset.card * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1)) ≤
        F (N + s) 3 * (N * (N - 1)) :=
    Nat.le_of_mul_le_mul_left hMulLe hChPos
  have _ := hN
  exact ⟨hPerU, hAvgEq, hFinal⟩

/-- Exact real and natural-number paid-compression lower bound on `F n 3`: whenever `N = n - s`,
`2 ≤ N`, `s ≤ N`, and an `F_2`-admissible graph `H` on `N` vertices attains `m - 3 * B` edges,
`(F n 3 : ℝ) ≥ ((m - 3 * B : ℕ) : ℝ) * (1 + 2 * (s : ℝ) / (N : ℝ) + (s : ℝ) * ((s : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)))`. -/
theorem paid_compression_bound {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hAdm : IsAdmissibleOn 2 H)
    {n s m B N : ℕ} (hN_def : N = Fintype.card W) (hN_sub : N = n - s)
    (hN2 : 2 ≤ N) (hsN : s ≤ N)
    (hHcard : H.edgeFinset.card = m - 3 * B) :
    ((m - 3 * B : ℕ) : ℝ) *
        (1 + 2 * (s : ℝ) / (N : ℝ) + (s : ℝ) * ((s : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))) ≤
      (F n 3 : ℝ) ∧
    (m - 3 * B) * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1)) ≤ F n 3 * (N * (N - 1)) := by
  have hn_eq : N + s = n := by omega
  have hAvg := (uniform_subset_cloning_admissible_and_avg H hAdm
    (hN_def ▸ hsN) (hN_def ▸ hN2)).2.2
  rw [← hN_def, hn_eq, hHcard] at hAvg
  have hRealNat :
      (((m - 3 * B : ℕ) : ℝ)) *
          ((N : ℝ) * ((N : ℝ) - 1) + 2 * (s : ℝ) * ((N : ℝ) - 1) + (s : ℝ) * ((s : ℝ) - 1)) ≤
        (F n 3 : ℝ) * ((N : ℝ) * ((N : ℝ) - 1)) := by
    have hCast :
        (((m - 3 * B) * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1)) : ℕ) : ℝ) ≤
          ((F n 3 * (N * (N - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hAvg
    have hss2 : (s : ℝ) * ((s - 1 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
      cases s with
      | zero => simp
      | succ s' =>
        rw [Nat.add_sub_cancel]
        push_cast
        ring
    push_cast at hCast
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, hss2] at hCast
    exact hCast
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hDen_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := mul_pos hN_pos hN1_pos
  have hDiv :
      ((m - 3 * B : ℕ) : ℝ) *
          (1 + 2 * (s : ℝ) / (N : ℝ) + (s : ℝ) * ((s : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))) ≤
        (F n 3 : ℝ) := by
    have hDiv' :
        ((m - 3 * B : ℕ) : ℝ) *
            ((N : ℝ) * ((N : ℝ) - 1) + 2 * (s : ℝ) * ((N : ℝ) - 1) + (s : ℝ) * ((s : ℝ) - 1)) /
          ((N : ℝ) * ((N : ℝ) - 1)) ≤ (F n 3 : ℝ) := by
      rw [div_le_iff₀ hDen_pos]
      exact hRealNat
    have hEq :
        1 + 2 * (s : ℝ) / (N : ℝ) + (s : ℝ) * ((s : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) =
          ((N : ℝ) * ((N : ℝ) - 1) + 2 * (s : ℝ) * ((N : ℝ) - 1) + (s : ℝ) * ((s : ℝ) - 1)) /
            ((N : ℝ) * ((N : ℝ) - 1)) := by
      field_simp [hN_pos.ne', hN1_pos.ne']
    rw [hEq, ← mul_div_assoc]
    exact hDiv'
  exact ⟨hDiv, hAvg⟩

end UniformSubsetCloning

section TargetsAandB

open Classical

private lemma doubledGraph_admissible_and_card {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hAdm : IsAdmissibleOn 2 H) :
    let H2 : SimpleGraph (W ⊕ W) :=
      { Adj := fun x y =>
          match x, y with
          | Sum.inl u, Sum.inl v => H.Adj u v
          | Sum.inr u, Sum.inr v => H.Adj u v
          | _, _ => False
        symm := by
          intro x y h
          cases x <;> cases y
          · exact h.symm
          · exact h
          · exact h
          · exact h.symm
        loopless := ⟨by
          intro x h
          cases x
          · exact H.loopless.irrefl _ h
          · exact H.loopless.irrefl _ h⟩ }
    IsAdmissibleOn 2 H2 ∧ H2.edgeFinset.card = 2 * H.edgeFinset.card := by
  intro H2
  have hTriOne : ∀ e' ∈ H2.edgeFinset, (trianglesContaining H2 e').card = 1 := by
    intro e' he'
    induction e' using Sym2.ind with | _ a b =>
    have hab : H2.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he'
    rw [card_trianglesContaining_eq_card_commonNeighbors H2 hab]
    rcases a with u | u <;> rcases b with v | v
    · have huv : H.Adj u v := hab
      obtain ⟨w₀, ⟨huw₀, hvw₀⟩, hw₀_uniq⟩ := existsUnique_common_neighbor_of_isAdmissibleOn_two hAdm huv
      have hCommon :
          Finset.univ.filter (fun z : W ⊕ W => H2.Adj (Sum.inl u) z ∧ H2.Adj (Sum.inl v) z) =
            {Sum.inl w₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases z with w | w
        · constructor
          · rintro ⟨huw, hvw⟩
            exact congrArg Sum.inl (hw₀_uniq w ⟨huw, hvw⟩)
          · intro h
            obtain rfl := Sum.inl.inj h
            exact ⟨huw₀, hvw₀⟩
        · constructor
          · rintro ⟨h, -⟩; exact False.elim h
          · intro h; exact absurd h.symm Sum.inl_ne_inr
      rw [hCommon, Finset.card_singleton]
    · exact False.elim hab
    · exact False.elim hab
    · have huv : H.Adj u v := hab
      obtain ⟨w₀, ⟨huw₀, hvw₀⟩, hw₀_uniq⟩ := existsUnique_common_neighbor_of_isAdmissibleOn_two hAdm huv
      have hCommon :
          Finset.univ.filter (fun z : W ⊕ W => H2.Adj (Sum.inr u) z ∧ H2.Adj (Sum.inr v) z) =
            {Sum.inr w₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases z with w | w
        · constructor
          · rintro ⟨h, -⟩; exact False.elim h
          · intro h; exact absurd h Sum.inl_ne_inr
        · constructor
          · rintro ⟨huw, hvw⟩
            exact congrArg Sum.inr (hw₀_uniq w ⟨huw, hvw⟩)
          · intro h
            obtain rfl := Sum.inr.inj h
            exact ⟨huw₀, hvw₀⟩
      rw [hCommon, Finset.card_singleton]
  have hAdm2 : IsAdmissibleOn 2 H2 :=
    ⟨fun e' he' => Finset.card_pos.1 (by rw [hTriOne e' he']; omega),
     fun e' he' => by rw [hTriOne e' he']⟩
  let inlEmb : Sym2 W ↪ Sym2 (W ⊕ W) := ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let inrEmb : Sym2 W ↪ Sym2 (W ⊕ W) := ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
  have hEq : H2.edgeFinset = H.edgeFinset.map inlEmb ∪ H.edgeFinset.map inrEmb := by
    ext e'
    induction e' using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      Finset.mem_map, inlEmb, inrEmb, Function.Embedding.coeFn_mk]
    rcases a with u | u <;> rcases b with v | v
    · constructor
      · intro huv
        exact Or.inl ⟨s(u, v), by simpa [SimpleGraph.mem_edgeFinset] using huv, rfl⟩
      · rintro (⟨e₀, he₀, heq⟩ | ⟨e₀, -, heq⟩)
        · induction e₀ using Sym2.ind with | _ x y =>
          have hxy : H.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he₀
          change s(Sum.inl x, Sum.inl y) = s(Sum.inl u, Sum.inl v) at heq
          rcases Sym2.eq_iff.1 heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [← Sum.inl.inj hx, ← Sum.inl.inj hy]; exact hxy
          · rw [← Sum.inl.inj hx, ← Sum.inl.inj hy]; exact hxy.symm
        · induction e₀ using Sym2.ind with | _ x y =>
          change s(Sum.inr x, Sum.inr y) = s(Sum.inl u, Sum.inl v) at heq
          rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact absurd h1.symm Sum.inl_ne_inr
    · constructor
      · intro h; exact False.elim h
      · rintro (⟨e₀, -, heq⟩ | ⟨e₀, -, heq⟩)
        · induction e₀ using Sym2.ind with | _ x y =>
          change s(Sum.inl x, Sum.inl y) = s(Sum.inl u, Sum.inr v) at heq
          rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact absurd h2 Sum.inl_ne_inr
          · exact absurd h1 Sum.inl_ne_inr
        · induction e₀ using Sym2.ind with | _ x y =>
          change s(Sum.inr x, Sum.inr y) = s(Sum.inl u, Sum.inr v) at heq
          rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd h1.symm Sum.inl_ne_inr
          · exact absurd h2.symm Sum.inl_ne_inr
    · constructor
      · intro h; exact False.elim h
      · rintro (⟨e₀, -, heq⟩ | ⟨e₀, -, heq⟩)
        · induction e₀ using Sym2.ind with | _ x y =>
          change s(Sum.inl x, Sum.inl y) = s(Sum.inr u, Sum.inl v) at heq
          rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd h1 Sum.inl_ne_inr
          · exact absurd h2 Sum.inl_ne_inr
        · induction e₀ using Sym2.ind with | _ x y =>
          change s(Sum.inr x, Sum.inr y) = s(Sum.inr u, Sum.inl v) at heq
          rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact absurd h2.symm Sum.inl_ne_inr
          · exact absurd h1.symm Sum.inl_ne_inr
    · constructor
      · intro huv
        exact Or.inr ⟨s(u, v), by simpa [SimpleGraph.mem_edgeFinset] using huv, rfl⟩
      · rintro (⟨e₀, -, heq⟩ | ⟨e₀, he₀, heq⟩)
        · induction e₀ using Sym2.ind with | _ x y =>
          change s(Sum.inl x, Sum.inl y) = s(Sum.inr u, Sum.inr v) at heq
          rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact absurd h1 Sum.inl_ne_inr
        · induction e₀ using Sym2.ind with | _ x y =>
          have hxy : H.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he₀
          change s(Sum.inr x, Sum.inr y) = s(Sum.inr u, Sum.inr v) at heq
          rcases Sym2.eq_iff.1 heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [← Sum.inr.inj hx, ← Sum.inr.inj hy]; exact hxy
          · rw [← Sum.inr.inj hx, ← Sum.inr.inj hy]; exact hxy.symm
  have hDisjLR : Disjoint (H.edgeFinset.map inlEmb) (H.edgeFinset.map inrEmb) := by
    rw [Finset.disjoint_left]
    intro e' heL heR
    obtain ⟨e₁, -, rfl⟩ := Finset.mem_map.1 heL
    obtain ⟨e₂, -, heq⟩ := Finset.mem_map.1 heR
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    change s(Sum.inr x₂, Sum.inr y₂) = s(Sum.inl x₁, Sum.inl y₁) at heq
    rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact absurd h1.symm Sum.inl_ne_inr
  have hCard : H2.edgeFinset.card = 2 * H.edgeFinset.card := by
    rw [hEq, Finset.card_union_of_disjoint hDisjLR, Finset.card_map, Finset.card_map]
    omega
  exact ⟨hAdm2, hCard⟩

private lemma card_vert_ge_three_of_edges_ge_three {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hE : 3 ≤ H.edgeFinset.card) : 3 ≤ Fintype.card W := by
  have hCh : H.edgeFinset.card ≤ (Fintype.card W).choose 2 := by
    convert H.card_edgeFinset_le_card_choose_two
  by_contra hlt
  have hle : Fintype.card W ≤ 2 := by omega
  have hch_le : (Fintype.card W).choose 2 ≤ 1 := by
    rcases (by omega : Fintype.card W = 0 ∨ Fintype.card W = 1 ∨ Fintype.card W = 2) with
      h | h | h <;> simp [h]
  omega

private lemma doubled_card_bound {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hAdm : IsAdmissibleOn 2 H) {n : ℕ}
    (hExt : F n 2 ≤ H.edgeFinset.card) (hn3 : 3 ≤ n) :
    n < 2 * Fintype.card W := by
  by_contra hle
  have h2N : 2 * Fintype.card W ≤ n := by omega
  have hD := doubledGraph_admissible_and_card H hAdm
  have hCardD : Fintype.card (W ⊕ W) = 2 * Fintype.card W := by
    rw [Fintype.card_sum]; omega
  let f : W ⊕ W ↪ Fin n :=
    (Fintype.equivFinOfCardEq hCardD).toEmbedding.trans (Fin.castLEEmb h2N)
  have hF2 : 2 * H.edgeFinset.card ≤ F n 2 := by
    calc 2 * H.edgeFinset.card
        = _ := hD.2.symm
      _ ≤ F n 2 := card_le_F_of_emb hD.1 f
  have h3 : 3 ≤ F n 2 := three_le_F hn3 le_rfl
  omega

/-- Target A (Part (i) at `r = 2`): if for every sufficiently large `n`, some `F_2(n)`-extremizer
admits lossless compression (`B = 0`, `s ≥ 1`), then eventually
`((F n 3 : ℝ) - (F n 2 : ℝ)) ≥ 2 * (F n 2 : ℝ) / ((n : ℝ) - 1)`; combined with
`F_2(n) / n → ∞`, this implies `F_3(n) - F_2(n) → ∞`. -/
theorem lossless_compression_part_i_divergence
    (hLossless :
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∃ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ)
          (M : Fin k → Finset (Sym2 {v : Fin n // v ∉ S})),
          Admissible G 2 ∧ G.edgeFinset.card = F n 2 ∧
          IsValidCompression G S M ∧
          (sacrificedTriangles G S M).card = 0 ∧
          1 ≤ S.card - k)
    (hSuper : Tendsto (fun n : ℕ => (F n 2 : ℝ) / (n : ℝ)) atTop atTop) :
    (∀ᶠ n : ℕ in atTop, 2 * (F n 2 : ℝ) / ((n : ℝ) - 1) ≤ (F n 3 : ℝ) - (F n 2 : ℝ)) ∧
    Tendsto (fun n : ℕ => (F n 3 : ℝ) - (F n 2 : ℝ)) atTop atTop := by
  obtain ⟨N₀, hN₀⟩ := hLossless
  have hGapEv : ∀ᶠ n : ℕ in atTop,
      2 * (F n 2 : ℝ) / ((n : ℝ) - 1) ≤ (F n 3 : ℝ) - (F n 2 : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨max N₀ 3, fun n hn => ?_⟩
    have hn3 : 3 ≤ n := (le_max_right N₀ 3).trans hn
    obtain ⟨G, S, k, M, hAdmG, hExt, hComp, hB0, hs1⟩ := hN₀ n ((le_max_left N₀ 3).trans hn)
    have hCompRes :=
      compressed_cap_one_admissible_and_card G (admissible_iff_isAdmissibleOn.1 hAdmG)
        S M hComp.1 hComp.2.1 hComp.2.2
    let H := compressedGraph G S M
    let s : ℕ := S.card - k
    let N : ℕ := Fintype.card ({v : Fin n // v ∉ S} ⊕ Fin k)
    have hk_le_S : k ≤ S.card := by omega
    have hN_sub : N = n - s := by
      have hV := hCompRes.2.2.1 hk_le_S
      rw [Fintype.card_fin] at hV
      exact hV
    have hH_card : H.edgeFinset.card = F n 2 := by
      have hE := hCompRes.2.2.2.2
      rw [hB0, Nat.mul_zero, Nat.sub_zero, hExt] at hE
      exact hE
    have hFn2_ge3 : 3 ≤ F n 2 := three_le_F hn3 le_rfl
    have hH3 : 3 ≤ H.edgeFinset.card := by omega
    have hFn2_le_H : F n 2 ≤ H.edgeFinset.card := by omega
    have hN3 : 3 ≤ N := card_vert_ge_three_of_edges_ge_three hH3
    have hN2 : 2 ≤ N := by omega
    have h2N_gt : n < 2 * N := doubled_card_bound hCompRes.1 hFn2_le_H hn3
    have hsN : s ≤ N := by omega
    have hPB := (paid_compression_bound H hCompRes.1 rfl hN_sub hN2 hsN
      (m := F n 2) (B := 0) (by simpa using hH_card)).1
    simp only [Nat.mul_zero, Nat.sub_zero] at hPB
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hN_le_n1 : (N : ℝ) ≤ (n : ℝ) - 1 := by
      have : N ≤ n - 1 := by omega
      have hcast : (N : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
    have hquad_nonneg :
        0 ≤ (s : ℝ) * ((s : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
      apply div_nonneg
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg hN_pos.le hN1_pos.le
    have htwo_s_N :
        2 / ((n : ℝ) - 1) ≤ 2 * (s : ℝ) / (N : ℝ) := by
      calc 2 / ((n : ℝ) - 1)
          ≤ 2 / (N : ℝ) := by gcongr
        _ ≤ 2 * (s : ℝ) / (N : ℝ) := by gcongr; linarith
    have hFn2_nonneg : (0 : ℝ) ≤ (F n 2 : ℝ) := Nat.cast_nonneg _
    have hGrowth :
        1 + 2 / ((n : ℝ) - 1) ≤
          1 + 2 * (s : ℝ) / (N : ℝ) + (s : ℝ) * ((s : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
      linarith
    have hScale :
        (F n 2 : ℝ) * (1 + 2 / ((n : ℝ) - 1)) ≤ (F n 3 : ℝ) :=
      (mul_le_mul_of_nonneg_left hGrowth hFn2_nonneg).trans hPB
    have hMulEq : (F n 2 : ℝ) * (2 / ((n : ℝ) - 1)) = 2 * (F n 2 : ℝ) / ((n : ℝ) - 1) := by
      ring
    linarith
  have hDiv : Tendsto (fun n : ℕ => (F n 3 : ℝ) - (F n 2 : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hSuper (b / 2))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hGapEv
    refine Filter.eventually_atTop.2 ⟨max N₁ (max N₂ 2), fun n hn => ?_⟩
    have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans hn
    have hnN₂ : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hF_ge : b / 2 ≤ (F n 2 : ℝ) / (n : ℝ) := hN₁ n hnN₁
    have hGap := hN₂ n hnN₂
    have hFn2_nonneg : (0 : ℝ) ≤ (F n 2 : ℝ) := Nat.cast_nonneg _
    have h1 : b ≤ 2 * (F n 2 : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have hmul := (le_div_iff₀ hn_pos).1 hF_ge
      linarith
    have h2 : 2 * (F n 2 : ℝ) / (n : ℝ) ≤ 2 * (F n 2 : ℝ) / ((n : ℝ) - 1) := by
      gcongr
      linarith
    exact h1.trans (h2.trans hGap)
  exact ⟨hGapEv, hDiv⟩

private lemma paid_ratio_algebra {δ ε n s N : ℝ}
    (hδ_pos : 0 < δ) (hε_pos : 0 < ε)
    (hn_pos : 0 < n) (hN_pos : 0 < N) (hN1_pos : 0 < N - 1)
    (hN_eq : N = n - s) (hsN : s ≤ N)
    (hs_frac : δ ≤ s / n)
    (hN1_large : 2 * (1 + ε) / ε < N - 1) :
    let x := s / n
    0 ≤ 1 / (1 - x) ^ 2 - 1 / (N - 1) ∧
    (1 - x) ^ 2 ≤ (1 - δ) ^ 2 ∧
    1 / (1 - x) ^ 2 - 1 / (N - 1) ≤
      1 + 2 * s / N + s * (s - 1) / (N * (N - 1)) ∧
    1 + ε / 2 ≤ ((1 - x) ^ 2 + ε) * (1 / (1 - x) ^ 2 - 1 / (N - 1)) := by
  intro x
  have hs_nonneg : 0 ≤ s := by
    have := (le_div_iff₀ hn_pos).1 hs_frac
    nlinarith
  have hx_ge : δ ≤ x := hs_frac
  have hx_le : x ≤ 1 / 2 := by
    dsimp only [x]
    rw [div_le_iff₀ hn_pos]
    linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have h1x_sq_le : (1 - x) ^ 2 ≤ (1 - δ) ^ 2 := by nlinarith
  have hSqId : 1 + 2 * s / N + s ^ 2 / N ^ 2 = 1 / (1 - x) ^ 2 := by
    have hNx : 1 - x = N / n := by
      dsimp only [x]
      rw [hN_eq]
      field_simp [hn_pos.ne']
    rw [hNx]
    field_simp [hN_pos.ne', hn_pos.ne']
    rw [hN_eq]
    ring
  have hDiffLe : s ^ 2 / N ^ 2 - s * (s - 1) / (N * (N - 1)) ≤ 1 / (N - 1) := by
    have hEq : s ^ 2 / N ^ 2 - s * (s - 1) / (N * (N - 1)) =
        s * (N - s) / (N ^ 2 * (N - 1)) := by
      field_simp [hN_pos.ne', hN1_pos.ne']
      ring
    rw [hEq]
    have hNum : s * (N - s) ≤ N ^ 2 := by nlinarith
    have hDen_pos : 0 < N ^ 2 * (N - 1) := mul_pos (pow_pos hN_pos 2) hN1_pos
    calc s * (N - s) / (N ^ 2 * (N - 1))
        ≤ N ^ 2 / (N ^ 2 * (N - 1)) := by gcongr
      _ = 1 / (N - 1) := by field_simp [hN_pos.ne', hN1_pos.ne']
  have hGrowthLower :
      1 / (1 - x) ^ 2 - 1 / (N - 1) ≤ 1 + 2 * s / N + s * (s - 1) / (N * (N - 1)) := by
    linarith [hSqId, hDiffLe]
  have hGrowthNonneg : 0 ≤ 1 / (1 - x) ^ 2 - 1 / (N - 1) := by
    have h1_le_sq : 1 ≤ 1 / (1 - x) ^ 2 := by
      rw [le_div_iff₀ (pow_pos h1x_pos 2)]
      nlinarith
    have h1_lt : 1 < 2 * (1 + ε) / ε := by
      rw [lt_div_iff₀ hε_pos]
      linarith
    have hinv_le1 : 1 / (N - 1) ≤ 1 := by
      rw [div_le_one hN1_pos]
      linarith
    linarith
  have hErr_le : ((1 - x) ^ 2 + ε) / (N - 1) ≤ ε / 2 := by
    have hnum : (1 - x) ^ 2 + ε ≤ 1 + ε := by nlinarith
    have hdiv : (1 + ε) / (N - 1) ≤ ε / 2 := by
      rw [div_le_iff₀ hN1_pos]
      have h1 := (div_lt_iff₀ hε_pos).1 hN1_large
      linarith
    calc ((1 - x) ^ 2 + ε) / (N - 1)
        ≤ (1 + ε) / (N - 1) := by gcongr
      _ ≤ ε / 2 := hdiv
  have hProdLower :
      1 + ε / 2 ≤ ((1 - x) ^ 2 + ε) * (1 / (1 - x) ^ 2 - 1 / (N - 1)) := by
    have hEq :
        ((1 - x) ^ 2 + ε) * (1 / (1 - x) ^ 2 - 1 / (N - 1)) =
          1 + ε / (1 - x) ^ 2 - ((1 - x) ^ 2 + ε) / (N - 1) := by
      field_simp [h1x_pos.ne', hN1_pos.ne']
    have hsq1 : (1 - x) ^ 2 ≤ 1 := by nlinarith
    have hEps : ε ≤ ε / (1 - x) ^ 2 := by
      rw [le_div_iff₀ (pow_pos h1x_pos 2)]
      nlinarith [hsq1]
    linarith
  exact ⟨hGrowthNonneg, h1x_sq_le, hGrowthLower, hProdLower⟩

private lemma ratio_ge_of_paid_compression {δ ε : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hε_pos : 0 < ε) {n : ℕ} (hn_large : (4 : ℝ) * (1 + ε) / ε + 4 ≤ (n : ℝ))
    (hn3 : 3 ≤ n) (G : SimpleGraph (Fin n)) (hAdmG : IsAdmissibleOn 2 G)
    (hExt : G.edgeFinset.card = F n 2)
    (S : Finset (Fin n)) {k : ℕ} (M : Fin k → Finset (Sym2 {v : Fin n // v ∉ S}))
    (hComp : IsValidCompression G S M)
    (hs_frac : δ ≤ ((S.card - k : ℕ) : ℝ) / (n : ℝ))
    (hB_frac : 3 * ((sacrificedTriangles G S M).card : ℝ) / (G.edgeFinset.card : ℝ) ≤
      2 * δ - δ ^ 2 - ε) :
    (1 + ε / 2) * (F n 2 : ℝ) ≤ (F n 3 : ℝ) := by
  set s : ℕ := S.card - k
  set B : ℕ := (sacrificedTriangles G S M).card
  set m : ℕ := G.edgeFinset.card
  set H := compressedGraph G S M
  set N : ℕ := Fintype.card ({v : Fin n // v ∉ S} ⊕ Fin k)
  have hFn2_ge3 : 3 ≤ F n 2 := three_le_F hn3 le_rfl
  have hm_eq : m = F n 2 := hExt
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 3 ≤ m := by omega
    exact Nat.cast_pos.2 (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hs_pos_R : (0 : ℝ) < (s : ℝ) := by
    have := mul_pos hδ_pos hn_pos
    have hmul := (le_div_iff₀ hn_pos).1 hs_frac
    linarith
  have hs1 : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    rw [hs_eq, Nat.cast_zero] at hs_pos_R
    linarith
  have hk_le_S : k ≤ S.card := by omega
  have hCompRes := compressed_cap_one_admissible_and_card G hAdmG S M hComp.1 hComp.2.1 hComp.2.2
  have hN_sub : N = n - s := by
    have hV := hCompRes.2.2.1 hk_le_S
    rw [Fintype.card_fin] at hV
    exact hV
  have hH_card : H.edgeFinset.card = m - 3 * B := hCompRes.2.2.2.2
  have hH_plus : H.edgeFinset.card + 3 * B = m := hCompRes.2.2.2.1
  have h3B_le_m : 3 * B ≤ m := by omega
  have hmB_cast : ((m - 3 * B : ℕ) : ℝ) = (m : ℝ) - 3 * (B : ℝ) := by
    rw [Nat.cast_sub h3B_le_m]
    push_cast
    rfl
  have hmB_lower : ((1 - δ) ^ 2 + ε) * (m : ℝ) ≤ ((m - 3 * B : ℕ) : ℝ) := by
    have h3B_le : 3 * (B : ℝ) ≤ (2 * δ - δ ^ 2 - ε) * (m : ℝ) := (div_le_iff₀ hm_pos).1 hB_frac
    rw [hmB_cast]
    nlinarith
  have hH_pos : 1 ≤ H.edgeFinset.card := by
    have hpos_R : (0 : ℝ) < ((1 - δ) ^ 2 + ε) * (m : ℝ) := by positivity
    have hcast : (0 : ℝ) < ((m - 3 * B : ℕ) : ℝ) := hpos_R.trans_le hmB_lower
    rw [hH_card]
    by_contra hle
    have h0 : m - 3 * B = 0 := by omega
    rw [h0, Nat.cast_zero] at hcast
    linarith
  have hN_ge2 : 2 ≤ N := by
    have hCh : H.edgeFinset.card ≤ N.choose 2 := by
      convert H.card_edgeFinset_le_card_choose_two
    by_contra hlt
    have hle : N ≤ 1 := by omega
    have hch_le : N.choose 2 ≤ 0 := by
      rcases (by omega : N = 0 ∨ N = 1) with h | h <;> simp [h]
    omega
  by_cases hsN : s ≤ N
  · have hPB := (paid_compression_bound H hCompRes.1 rfl hN_sub hN_ge2 hsN hH_card).1
    have hN_cast : (N : ℝ) = (n : ℝ) - (s : ℝ) := by
      rw [hN_sub, Nat.cast_sub (by omega : s ≤ n)]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
      linarith
    have hN1_large : 2 * (1 + ε) / ε < (N : ℝ) - 1 := by
      have h2N_ge_n : n ≤ 2 * N := by omega
      have h2NR : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h2N_ge_n
      have h4eq : (4 : ℝ) * (1 + ε) / ε = 2 * (2 * (1 + ε) / ε) := by ring
      linarith
    have hAlg := paid_ratio_algebra hδ_pos hε_pos hn_pos hN_pos hN1_pos hN_cast
      (by exact_mod_cast hsN) hs_frac hN1_large
    dsimp only at hAlg
    have hmB_lower_x : ((1 - (s : ℝ) / (n : ℝ)) ^ 2 + ε) * (m : ℝ) ≤ ((m - 3 * B : ℕ) : ℝ) := by
      have h1 : ((1 - (s : ℝ) / (n : ℝ)) ^ 2 + ε) * (m : ℝ) ≤ ((1 - δ) ^ 2 + ε) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [hAlg.2.1]) hm_pos.le
      exact h1.trans hmB_lower
    have h1 : (1 + ε / 2) * (m : ℝ) ≤
        (((1 - (s : ℝ) / (n : ℝ)) ^ 2 + ε) *
          (1 / (1 - (s : ℝ) / (n : ℝ)) ^ 2 - 1 / ((N : ℝ) - 1))) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hAlg.2.2.2 hm_pos.le
    have h2 : (((1 - (s : ℝ) / (n : ℝ)) ^ 2 + ε) *
          (1 / (1 - (s : ℝ) / (n : ℝ)) ^ 2 - 1 / ((N : ℝ) - 1))) * (m : ℝ) =
        (((1 - (s : ℝ) / (n : ℝ)) ^ 2 + ε) * (m : ℝ)) *
          (1 / (1 - (s : ℝ) / (n : ℝ)) ^ 2 - 1 / ((N : ℝ) - 1)) := by
      rw [mul_right_comm]
    have h3 : (((1 - (s : ℝ) / (n : ℝ)) ^ 2 + ε) * (m : ℝ)) *
          (1 / (1 - (s : ℝ) / (n : ℝ)) ^ 2 - 1 / ((N : ℝ) - 1)) ≤
        ((m - 3 * B : ℕ) : ℝ) *
          (1 + 2 * (s : ℝ) / (N : ℝ) +
            (s : ℝ) * ((s : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))) :=
      mul_le_mul hmB_lower_x hAlg.2.2.1 hAlg.1 (by positivity)
    rw [← hm_eq]
    exact h1.trans (h2 ▸ h3.trans hPB)
  · have h2N_le_n : 2 * N ≤ n := by omega
    have hClone := (uniform_subset_cloning_admissible_and_avg H hCompRes.1
      (le_refl N) hN_ge2).1 Finset.univ (Finset.card_univ)
    let HU := clonedGraph H Finset.univ
    have hHU_card : HU.edgeFinset.card = 4 * (m - 3 * B) := by
      have hSum : ∑ e ∈ H.edgeFinset, cloneEdgeWeight (Finset.univ : Finset ({v : Fin n // v ∉ S} ⊕ Fin k)) e =
          4 * H.edgeFinset.card := by
        calc ∑ e ∈ H.edgeFinset, cloneEdgeWeight (Finset.univ : Finset ({v : Fin n // v ∉ S} ⊕ Fin k)) e
            = ∑ _e ∈ H.edgeFinset, 4 := by
              refine Finset.sum_congr rfl fun e _ => ?_
              induction e using Sym2.ind with | _ u v =>
              change (1 + if u ∈ (Finset.univ : Finset ({v : Fin n // v ∉ S} ⊕ Fin k)) then 1 else 0) *
                  (1 + if v ∈ (Finset.univ : Finset ({v : Fin n // v ∉ S} ⊕ Fin k)) then 1 else 0) = 4
              simp
          _ = 4 * H.edgeFinset.card := by simp [mul_comm]
      rw [hClone.2.2.2, hSum, hH_card]
    have hF3_ge_nat : 4 * (m - 3 * B) ≤ F n 3 := by
      have hEquiv : ({v : Fin n // v ∉ S} ⊕ Fin k) ⊕
            {w : {v : Fin n // v ∉ S} ⊕ Fin k // w ∈ (Finset.univ : Finset _)} ≃
          Fin (2 * N) :=
        Fintype.equivFinOfCardEq (by rw [hClone.2.2.1]; omega)
      have hLe : HU.edgeFinset.card ≤ F (2 * N) 3 :=
        card_le_F_of_emb hClone.2.1 hEquiv.toEmbedding
      rw [hHU_card] at hLe
      exact hLe.trans (F_mono_n h2N_le_n)
    have hF3_ge : 4 * ((m - 3 * B : ℕ) : ℝ) ≤ (F n 3 : ℝ) := by exact_mod_cast hF3_ge_nat
    have h4_lower : 1 + ε / 2 ≤ 4 * ((1 - δ) ^ 2 + ε) := by nlinarith
    have h1 : (1 + ε / 2) * (m : ℝ) ≤ 4 * ((1 - δ) ^ 2 + ε) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right h4_lower hm_pos.le
    have h2 : 4 * ((1 - δ) ^ 2 + ε) * (m : ℝ) = 4 * (((1 - δ) ^ 2 + ε) * (m : ℝ)) :=
      mul_assoc 4 ((1 - δ) ^ 2 + ε) (m : ℝ)
    have h3 : 4 * (((1 - δ) ^ 2 + ε) * (m : ℝ)) ≤ 4 * ((m - 3 * B : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hmB_lower (by norm_num)
    rw [← hm_eq]
    exact h1.trans (h2 ▸ h3.trans hF3_ge)

/-- Target B (Part (ii) at `r = 2`): if there exist fixed `δ ∈ (0, 1/2]` and `ε > 0` such that
infinitely often `n` admits paid compression of an `F_2(n)`-extremizer saving `s` vertices
(`s / n ≥ δ`) with edge-loss fraction `3 * B / m ≤ 2 * δ - δ^2 - ε`, then
`¬ Tendsto (fun n => (F n 3 : ℝ) / (F n 2 : ℝ)) atTop (nhds 1)`. -/
theorem paid_compression_part_ii_disproof
    (hHyp :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ N₀ : ℕ, ∃ n ≥ N₀,
          ∃ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ)
            (M : Fin k → Finset (Sym2 {v : Fin n // v ∉ S})),
            Admissible G 2 ∧ G.edgeFinset.card = F n 2 ∧
            IsValidCompression G S M ∧
            let s : ℕ := S.card - k
            let B : ℕ := (sacrificedTriangles G S M).card
            let m : ℕ := G.edgeFinset.card
            δ ≤ (s : ℝ) / (n : ℝ) ∧
            3 * (B : ℝ) / (m : ℝ) ≤ 2 * δ - δ ^ 2 - ε) :
    ¬ Tendsto (fun n : ℕ => (F n 3 : ℝ) / (F n 2 : ℝ)) atTop (nhds 1) := by
  intro hTend
  obtain ⟨δ, hδ_pos, hδ_half, ε, hε_pos, hFam⟩ := hHyp
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hTend (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((4 : ℝ) * (1 + ε) / ε + 4)
  obtain ⟨n, hn, G, S, k, M, hAdm, hExt, hComp, hs_frac, hB_frac⟩ :=
    hFam (max N₁ (max N₂ 3))
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : 3 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn_large : (4 : ℝ) * (1 + ε) / ε + 4 ≤ (n : ℝ) := hN₂.trans (Nat.cast_le.2 hn2)
  have hRatio := ratio_ge_of_paid_compression hδ_pos hδ_half hε_pos hn_large hn3
    G (admissible_iff_isAdmissibleOn.1 hAdm) hExt S M hComp hs_frac hB_frac
  have hFn2_pos : (0 : ℝ) < (F n 2 : ℝ) :=
    Nat.cast_pos.2 (by have := three_le_F hn3 le_rfl; omega)
  have hDiv : 1 + ε / 2 ≤ (F n 3 : ℝ) / (F n 2 : ℝ) := (le_div_iff₀ hFn2_pos).2 hRatio
  have hdist := hN₁ n hn1
  rw [Real.dist_eq, abs_lt] at hdist
  linarith

/-- Target B corollary for the Erdős #600 threshold ratio `e(n, 3) / e(n, 2)`. -/
theorem paid_compression_e_part_ii_disproof
    (hHyp :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ N₀ : ℕ, ∃ n ≥ N₀,
          ∃ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ)
            (M : Fin k → Finset (Sym2 {v : Fin n // v ∉ S})),
            Admissible G 2 ∧ G.edgeFinset.card = F n 2 ∧
            IsValidCompression G S M ∧
            let s : ℕ := S.card - k
            let B : ℕ := (sacrificedTriangles G S M).card
            let m : ℕ := G.edgeFinset.card
            δ ≤ (s : ℝ) / (n : ℝ) ∧
            3 * (B : ℝ) / (m : ℝ) ≤ 2 * δ - δ ^ 2 - ε) :
    ¬ Tendsto (fun n : ℕ => (e n 3 : ℝ) / (e n 2 : ℝ)) atTop (nhds 1) := by
  intro hTend
  obtain ⟨δ, hδ_pos, hδ_half, ε, hε_pos, hFam⟩ := hHyp
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hTend (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((4 : ℝ) * (1 + ε) / ε + 4)
  obtain ⟨n, hn, G, S, k, M, hAdm, hExt, hComp, hs_frac, hB_frac⟩ :=
    hFam (max N₁ (max N₂ 3))
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : 3 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn_large : (4 : ℝ) * (1 + ε) / ε + 4 ≤ (n : ℝ) := hN₂.trans (Nat.cast_le.2 hn2)
  have hRatio := ratio_ge_of_paid_compression hδ_pos hδ_half hε_pos hn_large hn3
    G (admissible_iff_isAdmissibleOn.1 hAdm) hExt S M hComp hs_frac hB_frac
  have hFn2_ge1 : (1 : ℝ) ≤ (F n 2 : ℝ) := by
    have : 1 ≤ F n 2 := by have := three_le_F hn3 le_rfl; omega
    exact_mod_cast this
  have he2_cast : (e n 2 : ℝ) = (F n 2 : ℝ) + 1 := by unfold e; push_cast; rfl
  have he3_cast : (e n 3 : ℝ) = (F n 3 : ℝ) + 1 := by unfold e; push_cast; rfl
  have he2_pos : (0 : ℝ) < (e n 2 : ℝ) := by rw [he2_cast]; linarith
  have hDiv : 1 + ε / 4 ≤ (e n 3 : ℝ) / (e n 2 : ℝ) := by
    rw [le_div_iff₀ he2_pos, he2_cast, he3_cast]
    nlinarith
  have hdist := hN₁ n hn1
  rw [Real.dist_eq, abs_lt] at hdist
  linarith

end TargetsAandB

end Erdos600InducedMatching
