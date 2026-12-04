module

public import Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Canonical Induced Matchings and the Induced-Matching Extension Construction

Unconditionally proves:
1. `canonical_matching_is_induced_and_disjoint`: for any `F_2`-admissible `G : SimpleGraph (Fin n)`,
   the canonical neighborhood matchings `canonicalMatching G v` are induced matchings, pairwise
   edge-disjoint, partition `G.edgeFinset`, and satisfy `2 * (canonicalMatching G v).card = G.degree v`.
2. `induced_matching_extension_admissible_and_card`: attaching `k` independent vertices to the
   vertex supports of pairwise edge-disjoint induced matchings `M : Fin k → Finset (Sym2 (Fin n))`
   yields an `F_3`-admissible graph on `Fin (n + k)` with exact triangle multiplicities (`1` on
   all new edges and uncovered old edges, `2` on covered old edges) and exact edge count
   `|E(G)| + 2 * ∑ i, (M i).card`.
3. `F3_ge_of_induced_matchings`: extremal lower bound `|E(G)| + 2 * ∑ i, (M i).card ≤ F (n + k) 3`.
-/

@[expose] public section

namespace Erdos600InducedMatching

section InducedMatchingHelpers

open Classical

lemma exists_adj_of_mem_edge {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {e : Sym2 V} {u : V} (he : e ∈ G.edgeFinset) (hu : u ∈ e) :
    ∃ w : V, e = s(u, w) ∧ G.Adj u w := by
  induction e using Sym2.ind with | _ a b =>
  have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
  rcases Sym2.mem_iff.1 hu with rfl | rfl
  · exact ⟨b, rfl, hab⟩
  · exact ⟨a, Sym2.eq_swap, hab.symm⟩

/-- Every matching `S` of a simple graph `G` has vertex support of cardinality `2 * S.card`. -/
lemma card_edgeSupport_of_matching {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hSub : S ⊆ G.edgeFinset)
    (hMatch : ∀ u : V, ∀ e₁ ∈ S, ∀ e₂ ∈ S, u ∈ e₁ → u ∈ e₂ → e₁ = e₂) :
    (edgeSupport S).card = 2 * S.card := by
  let verts : Sym2 V → Finset V := fun e => Finset.univ.filter (fun u => u ∈ e)
  have hEq : edgeSupport S = S.biUnion verts := by
    ext u
    simp [edgeSupport, verts]
  have hDisj : (S : Set (Sym2 V)).PairwiseDisjoint verts := by
    intro e₁ he₁ e₂ he₂ hne
    show Disjoint (verts e₁) (verts e₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    exact hne (hMatch u e₁ he₁ e₂ he₂ hu₁ hu₂)
  have hCard2 : ∀ e ∈ S, (verts e).card = 2 := by
    intro e he
    have heG : e ∈ G.edgeFinset := hSub he
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using heG
    have hverts : verts s(a, b) = {a, b} := by
      ext u
      simp [verts, Sym2.mem_iff]
    rw [hverts, Finset.card_pair hab.ne]
  rw [hEq, Finset.card_biUnion hDisj]
  calc ∑ e ∈ S, (verts e).card
      = ∑ _e ∈ S, 2 := Finset.sum_congr rfl hCard2
    _ = 2 * S.card := by simp [mul_comm]

private lemma edgeSupport_canonicalMatching {n : ℕ} {G : SimpleGraph (Fin n)}
    (hAdm : Admissible G 2) (v : Fin n) :
    edgeSupport (canonicalMatching G v) = G.neighborFinset v := by
  ext u
  simp only [mem_edgeSupport_iff, canonicalMatching, Finset.mem_filter,
    SimpleGraph.mem_edgeFinset, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨e, ⟨_, hv⟩, hu⟩
    exact hv u hu
  · intro hvu
    obtain ⟨w, ⟨hvw, huw⟩, -⟩ := existsUnique_common_neighbor_of_admissible_two hAdm hvu
    refine ⟨s(u, w), ⟨by simpa using huw, fun z hz => ?_⟩, Sym2.mem_iff.2 (Or.inl rfl)⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hvu
    · exact hvw

end InducedMatchingHelpers

section CanonicalMatching

open Classical

/-- Canonical neighborhood matchings of an `F_2`-admissible graph are induced, pairwise
edge-disjoint, partition `G.edgeFinset`, and satisfy `2 * card = degree`. -/
theorem canonical_matching_is_induced_and_disjoint {n : ℕ} (G : SimpleGraph (Fin n))
    (hAdm : Admissible G 2) :
    (∀ v : Fin n, IsInducedMatching G (canonicalMatching G v)) ∧
    Pairwise (fun u v : Fin n => Disjoint (canonicalMatching G u) (canonicalMatching G v)) ∧
    (Finset.univ.biUnion (canonicalMatching G) = G.edgeFinset) ∧
    (∑ v : Fin n, (canonicalMatching G v).card = G.edgeFinset.card) ∧
    (∀ v : Fin n, 2 * (canonicalMatching G v).card = G.degree v) := by
  have hInd : ∀ v : Fin n, IsInducedMatching G (canonicalMatching G v) := by
    intro v
    refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
    · intro u e₁ he₁ e₂ he₂ hu₁ hu₂
      have he₁' := Finset.mem_filter.1 he₁
      have he₂' := Finset.mem_filter.1 he₂
      obtain ⟨x₁, rfl, hux₁⟩ := exists_adj_of_mem_edge he₁'.1 hu₁
      obtain ⟨x₂, rfl, hux₂⟩ := exists_adj_of_mem_edge he₂'.1 hu₂
      have hvu : G.Adj v u := he₁'.2 u (Sym2.mem_iff.2 (Or.inl rfl))
      have hvx₁ : G.Adj v x₁ := he₁'.2 x₁ (Sym2.mem_iff.2 (Or.inr rfl))
      have hvx₂ : G.Adj v x₂ := he₂'.2 x₂ (Sym2.mem_iff.2 (Or.inr rfl))
      obtain ⟨z, -, hz_uniq⟩ := existsUnique_common_neighbor_of_admissible_two hAdm hvu
      have hx₁ : x₁ = z := hz_uniq x₁ ⟨hvx₁, hux₁⟩
      have hx₂ : x₂ = z := hz_uniq x₂ ⟨hvx₂, hux₂⟩
      rw [hx₁, hx₂]
    · intro u hu w hw huw
      rw [edgeSupport_canonicalMatching hAdm v, SimpleGraph.mem_neighborFinset] at hu hw
      simp only [canonicalMatching, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨by simpa using huw, fun z hz => ?_⟩
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hu
      · exact hw
  have hDisj : Pairwise (fun u v : Fin n => Disjoint (canonicalMatching G u) (canonicalMatching G v)) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro e heu hev
    have heu' := Finset.mem_filter.1 heu
    have hev' := Finset.mem_filter.1 hev
    induction e using Sym2.ind with | _ x y =>
    have hxy : G.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using heu'.1
    have hxu : G.Adj x u := (heu'.2 x (Sym2.mem_iff.2 (Or.inl rfl))).symm
    have hyu : G.Adj y u := (heu'.2 y (Sym2.mem_iff.2 (Or.inr rfl))).symm
    have hxv : G.Adj x v := (hev'.2 x (Sym2.mem_iff.2 (Or.inl rfl))).symm
    have hyv : G.Adj y v := (hev'.2 y (Sym2.mem_iff.2 (Or.inr rfl))).symm
    obtain ⟨z, -, hz_uniq⟩ := existsUnique_common_neighbor_of_admissible_two hAdm hxy
    exact huv ((hz_uniq u ⟨hxu, hyu⟩).trans (hz_uniq v ⟨hxv, hyv⟩).symm)
  have hPart : Finset.univ.biUnion (canonicalMatching G) = G.edgeFinset := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, canonicalMatching, Finset.mem_filter]
    constructor
    · rintro ⟨_, he, -⟩
      exact he
    · intro he
      induction e using Sym2.ind with | _ x y =>
      have hxy : G.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
      obtain ⟨v, ⟨hxv, hyv⟩, -⟩ := existsUnique_common_neighbor_of_admissible_two hAdm hxy
      refine ⟨v, he, fun z hz => ?_⟩
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hxv.symm
      · exact hyv.symm
  have hSum : ∑ v : Fin n, (canonicalMatching G v).card = G.edgeFinset.card := by
    have hPair : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (canonicalMatching G) :=
      fun u _ v _ huv => hDisj huv
    rw [← Finset.card_biUnion hPair, hPart]
  have hDeg : ∀ v : Fin n, 2 * (canonicalMatching G v).card = G.degree v := by
    intro v
    rw [← card_edgeSupport_of_matching (hInd v).1 (hInd v).2.1,
      edgeSupport_canonicalMatching hAdm v, SimpleGraph.card_neighborFinset_eq_degree]
  exact ⟨hInd, hDisj, hPart, hSum, hDeg⟩

end CanonicalMatching

section ExtensionConstruction

open Classical

lemma castAdd_ne_natAdd {n k : ℕ} (u : Fin n) (i : Fin k) :
    Fin.castAdd k u ≠ Fin.natAdd n i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

lemma fin_add_cases {n k : ℕ} (a : Fin (n + k)) :
    (∃ u : Fin n, a = Fin.castAdd k u) ∨ (∃ i : Fin k, a = Fin.natAdd n i) := by
  by_cases h : a.val < n
  · exact Or.inl ⟨⟨a.val, h⟩, Fin.ext rfl⟩
  · refine Or.inr ⟨⟨a.val - n, by omega⟩, Fin.ext ?_⟩
    simp only [Fin.val_natAdd]
    omega

lemma ext_adj_castAdd_castAdd {n k : ℕ} (G : SimpleGraph (Fin n))
    (M : Fin k → Finset (Sym2 (Fin n))) (u v : Fin n) :
    (inducedMatchingExtension G M).Adj (Fin.castAdd k u) (Fin.castAdd k v) ↔ G.Adj u v := by
  constructor
  · rintro (⟨u', v', h1, h2, hadj⟩ | ⟨i, u', h1, -, -⟩ | ⟨i, u', -, h2, -⟩)
    · rw [Fin.castAdd_injective n k h1, Fin.castAdd_injective n k h2]
      exact hadj
    · exact absurd h1 (castAdd_ne_natAdd u i)
    · exact absurd h2 (castAdd_ne_natAdd v i)
  · intro huv
    exact Or.inl ⟨u, v, rfl, rfl, huv⟩

lemma ext_adj_natAdd_castAdd {n k : ℕ} (G : SimpleGraph (Fin n))
    (M : Fin k → Finset (Sym2 (Fin n))) (i : Fin k) (u : Fin n) :
    (inducedMatchingExtension G M).Adj (Fin.natAdd n i) (Fin.castAdd k u) ↔
      u ∈ edgeSupport (M i) := by
  constructor
  · rintro (⟨u', _, h1, -, -⟩ | ⟨i', u', h1, h2, hu⟩ | ⟨i', u', h1, -, -⟩)
    · exact absurd h1.symm (castAdd_ne_natAdd u' i)
    · rw [Fin.natAdd_injective k n h1, Fin.castAdd_injective n k h2]
      exact hu
    · exact absurd h1.symm (castAdd_ne_natAdd u' i)
  · intro hu
    exact Or.inr (Or.inl ⟨i, u, rfl, rfl, hu⟩)

lemma ext_adj_castAdd_natAdd {n k : ℕ} (G : SimpleGraph (Fin n))
    (M : Fin k → Finset (Sym2 (Fin n))) (u : Fin n) (i : Fin k) :
    (inducedMatchingExtension G M).Adj (Fin.castAdd k u) (Fin.natAdd n i) ↔
      u ∈ edgeSupport (M i) := by
  rw [SimpleGraph.adj_comm, ext_adj_natAdd_castAdd]

lemma not_ext_adj_natAdd_natAdd {n k : ℕ} (G : SimpleGraph (Fin n))
    (M : Fin k → Finset (Sym2 (Fin n))) (i j : Fin k) :
    ¬ (inducedMatchingExtension G M).Adj (Fin.natAdd n i) (Fin.natAdd n j) := by
  rintro (⟨u, _, h1, -, -⟩ | ⟨_, u, -, h2, -⟩ | ⟨_, u, h1, -, -⟩)
  · exact castAdd_ne_natAdd u i h1.symm
  · exact castAdd_ne_natAdd u j h2.symm
  · exact castAdd_ne_natAdd u i h1.symm

/-- Every new edge in `inducedMatchingExtension G M` lies in a unique triangle whenever
`M i` is an induced matching of `G` (requiring no admissibility hypothesis on `G`). -/
lemma new_edge_triangles_eq_one_of_inducedMatching {n k : ℕ}
    (G : SimpleGraph (Fin n)) (M : Fin k → Finset (Sym2 (Fin n)))
    (hM : ∀ i : Fin k, IsInducedMatching G (M i))
    (i : Fin k) (u : Fin n) (hu : u ∈ edgeSupport (M i)) :
    (trianglesContaining (inducedMatchingExtension G M)
      s(Fin.natAdd n i, Fin.castAdd k u)).card = 1 := by
  set G' := inducedMatchingExtension G M
  have hadj : G'.Adj (Fin.natAdd n i) (Fin.castAdd k u) :=
    (ext_adj_natAdd_castAdd G M i u).2 hu
  obtain ⟨e₀, he₀, hu_e₀⟩ := mem_edgeSupport_iff.1 hu
  obtain ⟨w₀, rfl, huw₀⟩ := exists_adj_of_mem_edge ((hM i).1 he₀) hu_e₀
  have hw₀_supp : w₀ ∈ edgeSupport (M i) :=
    mem_edgeSupport_iff.2 ⟨s(u, w₀), he₀, Sym2.mem_iff.2 (Or.inr rfl)⟩
  have hCommon :
      Finset.univ.filter (fun z : Fin (n + k) =>
        G'.Adj (Fin.natAdd n i) z ∧ G'.Adj (Fin.castAdd k u) z) =
      {Fin.castAdd k w₀} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases fin_add_cases z with ⟨w, rfl⟩ | ⟨j, rfl⟩
    · rw [ext_adj_natAdd_castAdd, ext_adj_castAdd_castAdd]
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
        have hw_eq : w = w₀ := Fin.castAdd_injective n k h
        subst hw_eq
        exact ⟨hw₀_supp, huw₀⟩
    · constructor
      · rintro ⟨h, -⟩
        exact absurd h (not_ext_adj_natAdd_natAdd G M i j)
      · intro h
        exact absurd h.symm (castAdd_ne_natAdd w₀ j)
  rw [card_trianglesContaining_eq_card_commonNeighbors G' hadj, hCommon, Finset.card_singleton]

/-- Exact edge count of `inducedMatchingExtension G M` for any graph `G` and any family
of matchings `M i` in `G`. -/
lemma card_edgeFinset_inducedMatchingExtension {n k : ℕ}
    (G : SimpleGraph (Fin n)) (M : Fin k → Finset (Sym2 (Fin n)))
    (hM : ∀ i : Fin k, IsInducedMatching G (M i)) :
    (inducedMatchingExtension G M).edgeFinset.card =
      G.edgeFinset.card + 2 * ∑ i : Fin k, (M i).card := by
  set G' := inducedMatchingExtension G M
  let castEmb : Sym2 (Fin n) ↪ Sym2 (Fin (n + k)) :=
    ⟨Sym2.map (Fin.castAdd k), Sym2.map.injective (Fin.castAdd_injective n k)⟩
  let oldEdges : Finset (Sym2 (Fin (n + k))) := G.edgeFinset.map castEmb
  let newEdgesOf : Fin k → Finset (Sym2 (Fin (n + k))) :=
    fun i => (edgeSupport (M i)).image (fun u => s(Fin.natAdd n i, Fin.castAdd k u))
  let newEdges : Finset (Sym2 (Fin (n + k))) := Finset.univ.biUnion newEdgesOf
  have hEdgeEq : G'.edgeFinset = oldEdges ∪ newEdges := by
    ext e'
    induction e' using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      Finset.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      oldEdges, newEdges, newEdgesOf, castEmb, Function.Embedding.coeFn_mk]
    rcases fin_add_cases a with ⟨u, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases fin_add_cases b with ⟨v, rfl⟩ | ⟨j, rfl⟩
    · rw [ext_adj_castAdd_castAdd]
      constructor
      · intro huv
        exact Or.inl ⟨s(u, v), by simpa [SimpleGraph.mem_edgeFinset] using huv, rfl⟩
      · rintro (⟨e₀, he₀, heq⟩ | ⟨i, w, -, heq⟩)
        · induction e₀ using Sym2.ind with | _ x y =>
          have hxy : G.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he₀
          change s(Fin.castAdd k x, Fin.castAdd k y) = s(Fin.castAdd k u, Fin.castAdd k v) at heq
          rcases Sym2.eq_iff.1 heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [← Fin.castAdd_injective n k hx, ← Fin.castAdd_injective n k hy]; exact hxy
          · rw [← Fin.castAdd_injective n k hx, ← Fin.castAdd_injective n k hy]; exact hxy.symm
        · rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd h1.symm (castAdd_ne_natAdd u i)
          · exact absurd h1.symm (castAdd_ne_natAdd v i)
    · rw [ext_adj_castAdd_natAdd]
      constructor
      · intro hu
        exact Or.inr ⟨j, u, hu, Sym2.eq_swap⟩
      · rintro (⟨e₀, -, heq⟩ | ⟨i, w, hw, heq⟩)
        · induction e₀ using Sym2.ind with | _ x y =>
          change s(Fin.castAdd k x, Fin.castAdd k y) = s(Fin.castAdd k u, Fin.natAdd n j) at heq
          rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact absurd h2 (castAdd_ne_natAdd y j)
          · exact absurd h1 (castAdd_ne_natAdd x j)
        · rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, h2⟩
          · exact absurd h1.symm (castAdd_ne_natAdd u i)
          · rw [← Fin.natAdd_injective k n h1, ← Fin.castAdd_injective n k h2]
            exact hw
    · rw [ext_adj_natAdd_castAdd]
      constructor
      · intro hv
        exact Or.inr ⟨i, v, hv, rfl⟩
      · rintro (⟨e₀, -, heq⟩ | ⟨j, w, hw, heq⟩)
        · induction e₀ using Sym2.ind with | _ x y =>
          change s(Fin.castAdd k x, Fin.castAdd k y) = s(Fin.natAdd n i, Fin.castAdd k v) at heq
          rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd h1 (castAdd_ne_natAdd x i)
          · exact absurd h2 (castAdd_ne_natAdd y i)
        · rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨-, h2⟩
          · rw [← Fin.natAdd_injective k n h1, ← Fin.castAdd_injective n k h2]
            exact hw
          · exact absurd h2 (castAdd_ne_natAdd w i)
    · constructor
      · intro h
        exact absurd h (not_ext_adj_natAdd_natAdd G M i j)
      · rintro (⟨e₀, -, heq⟩ | ⟨r, w, -, heq⟩)
        · induction e₀ using Sym2.ind with | _ x y =>
          change s(Fin.castAdd k x, Fin.castAdd k y) = s(Fin.natAdd n i, Fin.natAdd n j) at heq
          rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd h1 (castAdd_ne_natAdd x i)
          · exact absurd h1 (castAdd_ne_natAdd x j)
        · rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨-, h2⟩
          · exact absurd h2 (castAdd_ne_natAdd w j)
          · exact absurd h2 (castAdd_ne_natAdd w i)
  have hDisjOldNew : Disjoint oldEdges newEdges := by
    rw [Finset.disjoint_left]
    intro e' heOld heNew
    simp only [oldEdges, Finset.mem_map, castEmb, Function.Embedding.coeFn_mk] at heOld
    simp only [newEdges, newEdgesOf, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at heNew
    obtain ⟨e₀, -, rfl⟩ := heOld
    obtain ⟨i, w, -, heq⟩ := heNew
    induction e₀ using Sym2.ind with | _ x y =>
    change s(Fin.natAdd n i, Fin.castAdd k w) = s(Fin.castAdd k x, Fin.castAdd k y) at heq
    rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact castAdd_ne_natAdd x i h1.symm
    · exact castAdd_ne_natAdd y i h1.symm
  have hPairNew : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint newEdgesOf := by
    intro i _ j _ hij
    show Disjoint (newEdgesOf i) (newEdgesOf j)
    rw [Finset.disjoint_left]
    intro e' hei hej
    simp only [newEdgesOf, Finset.mem_image] at hei hej
    obtain ⟨u, -, rfl⟩ := hei
    obtain ⟨v, -, heq⟩ := hej
    rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hij (Fin.natAdd_injective k n h1).symm
    · exact castAdd_ne_natAdd u j h1.symm
  have hNewCard : ∀ i : Fin k, (newEdgesOf i).card = 2 * (M i).card := by
    intro i
    have hinj : Function.Injective (fun u : Fin n => s(Fin.natAdd n i, Fin.castAdd k u)) := by
      intro u v huv
      rcases Sym2.eq_iff.1 huv with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact Fin.castAdd_injective n k h2
      · exact absurd h1.symm (castAdd_ne_natAdd v i)
    rw [Finset.card_image_of_injective _ hinj,
      card_edgeSupport_of_matching (hM i).1 (hM i).2.1]
  rw [hEdgeEq, Finset.card_union_of_disjoint hDisjOldNew, Finset.card_map,
    Finset.card_biUnion hPairNew]
  calc G.edgeFinset.card + ∑ i : Fin k, (newEdgesOf i).card
      = G.edgeFinset.card + ∑ i : Fin k, 2 * (M i).card := by
        congr 1
        exact Finset.sum_congr rfl (fun i _ => hNewCard i)
    _ = G.edgeFinset.card + 2 * ∑ i : Fin k, (M i).card := by
        rw [Finset.mul_sum]

/-- Induced-matching extension has exact triangle multiplicities `1` and `2`, is `F_3`-admissible,
and adds exactly `2 * ∑ |M_i|` edges. -/
theorem induced_matching_extension_admissible_and_card {n k : ℕ}
    (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (M : Fin k → Finset (Sym2 (Fin n)))
    (hM : ∀ i : Fin k, IsInducedMatching G (M i))
    (hDisj : Pairwise (fun i j : Fin k => Disjoint (M i) (M j))) :
    let G' := inducedMatchingExtension G M
    (∀ (i : Fin k) (u : Fin n), u ∈ edgeSupport (M i) →
      (trianglesContaining G' s(Fin.natAdd n i, Fin.castAdd k u)).card = 1) ∧
    (∀ e ∈ G.edgeFinset,
      (trianglesContaining G' (Sym2.map (Fin.castAdd k) e)).card =
        if ∃ i : Fin k, e ∈ M i then 2 else 1) ∧
    Admissible G' 3 ∧
    G'.edgeFinset.card = G.edgeFinset.card + 2 * ∑ i : Fin k, (M i).card := by
  set G' := inducedMatchingExtension G M
  have hNewTri : ∀ (i : Fin k) (u : Fin n), u ∈ edgeSupport (M i) →
      (trianglesContaining G' s(Fin.natAdd n i, Fin.castAdd k u)).card = 1 :=
    new_edge_triangles_eq_one_of_inducedMatching G M hM
  have hOldTri : ∀ e ∈ G.edgeFinset,
      (trianglesContaining G' (Sym2.map (Fin.castAdd k) e)).card =
        if ∃ i : Fin k, e ∈ M i then 2 else 1 := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hadj : G'.Adj (Fin.castAdd k u) (Fin.castAdd k v) :=
      (ext_adj_castAdd_castAdd G M u v).2 huv
    obtain ⟨w₀, ⟨huw₀, hvw₀⟩, hw₀_uniq⟩ := existsUnique_common_neighbor_of_admissible_two hAdm huv
    change (trianglesContaining G' s(Fin.castAdd k u, Fin.castAdd k v)).card =
      if ∃ i : Fin k, s(u, v) ∈ M i then 2 else 1
    rw [card_trianglesContaining_eq_card_commonNeighbors G' hadj]
    by_cases hex : ∃ i : Fin k, s(u, v) ∈ M i
    · rw [if_pos hex]
      obtain ⟨i₀, hi₀⟩ := hex
      have hu_i₀ : u ∈ edgeSupport (M i₀) :=
        mem_edgeSupport_iff.2 ⟨s(u, v), hi₀, Sym2.mem_iff.2 (Or.inl rfl)⟩
      have hv_i₀ : v ∈ edgeSupport (M i₀) :=
        mem_edgeSupport_iff.2 ⟨s(u, v), hi₀, Sym2.mem_iff.2 (Or.inr rfl)⟩
      have hCommon :
          Finset.univ.filter (fun z : Fin (n + k) =>
            G'.Adj (Fin.castAdd k u) z ∧ G'.Adj (Fin.castAdd k v) z) =
          {Fin.castAdd k w₀, Fin.natAdd n i₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rcases fin_add_cases z with ⟨w, rfl⟩ | ⟨j, rfl⟩
        · rw [ext_adj_castAdd_castAdd, ext_adj_castAdd_castAdd]
          constructor
          · intro hw
            exact Or.inl (congrArg (Fin.castAdd k) (hw₀_uniq w hw))
          · rintro (h | h)
            · rw [Fin.castAdd_injective n k h]
              exact ⟨huw₀, hvw₀⟩
            · exact absurd h (castAdd_ne_natAdd w i₀)
        · rw [ext_adj_castAdd_natAdd, ext_adj_castAdd_natAdd]
          constructor
          · rintro ⟨hu_j, hv_j⟩
            have hmem_j : s(u, v) ∈ M j := (hM j).2.2 u hu_j v hv_j huv
            by_cases hji : j = i₀
            · exact Or.inr (congrArg (Fin.natAdd n) hji)
            · exact absurd hi₀ (Finset.disjoint_left.1 (hDisj hji) hmem_j)
          · rintro (h | h)
            · exact absurd h.symm (castAdd_ne_natAdd w₀ j)
            · rw [Fin.natAdd_injective k n h]
              exact ⟨hu_i₀, hv_i₀⟩
      rw [hCommon, Finset.card_pair (castAdd_ne_natAdd w₀ i₀)]
    · rw [if_neg hex]
      have hCommon :
          Finset.univ.filter (fun z : Fin (n + k) =>
            G'.Adj (Fin.castAdd k u) z ∧ G'.Adj (Fin.castAdd k v) z) =
          {Fin.castAdd k w₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases fin_add_cases z with ⟨w, rfl⟩ | ⟨j, rfl⟩
        · rw [ext_adj_castAdd_castAdd, ext_adj_castAdd_castAdd]
          constructor
          · intro hw
            exact congrArg (Fin.castAdd k) (hw₀_uniq w hw)
          · intro h
            rw [Fin.castAdd_injective n k h]
            exact ⟨huw₀, hvw₀⟩
        · rw [ext_adj_castAdd_natAdd, ext_adj_castAdd_natAdd]
          constructor
          · rintro ⟨hu_j, hv_j⟩
            exact absurd ⟨j, (hM j).2.2 u hu_j v hv_j huv⟩ hex
          · intro h
            exact absurd h.symm (castAdd_ne_natAdd w₀ j)
      rw [hCommon, Finset.card_singleton]
  have hTriBounds : ∀ e' ∈ G'.edgeFinset,
      1 ≤ (trianglesContaining G' e').card ∧ (trianglesContaining G' e').card ≤ 2 := by
    intro e' he'
    induction e' using Sym2.ind with | _ a b =>
    have hab : G'.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he'
    rcases fin_add_cases a with ⟨u, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases fin_add_cases b with ⟨v, rfl⟩ | ⟨j, rfl⟩
    · have huv : G.Adj u v := (ext_adj_castAdd_castAdd G M u v).1 hab
      have hcard := hOldTri s(u, v) (by simpa [SimpleGraph.mem_edgeFinset] using huv)
      change (trianglesContaining G' s(Fin.castAdd k u, Fin.castAdd k v)).card = _ at hcard
      rw [hcard]
      split_ifs <;> omega
    · have hu : u ∈ edgeSupport (M j) := (ext_adj_castAdd_natAdd G M u j).1 hab
      rw [Sym2.eq_swap, hNewTri j u hu]
      omega
    · have hv : v ∈ edgeSupport (M i) := (ext_adj_natAdd_castAdd G M i v).1 hab
      rw [hNewTri i v hv]
      omega
    · exact absurd hab (not_ext_adj_natAdd_natAdd G M i j)
  have hAdm' : Admissible G' 3 := by
    refine ⟨fun e' he' => Finset.card_pos.1 (by have := (hTriBounds e' he').1; omega),
      fun e' he' => (hTriBounds e' he').2⟩
  exact ⟨hNewTri, hOldTri, hAdm', card_edgeFinset_inducedMatchingExtension G M hM⟩

/-- Extremal lower bound `F_3(n + k) ≥ |E(G)| + 2 * ∑ |M_i|`. -/
theorem F3_ge_of_induced_matchings {n k : ℕ}
    (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (M : Fin k → Finset (Sym2 (Fin n)))
    (hM : ∀ i : Fin k, IsInducedMatching G (M i))
    (hDisj : Pairwise (fun i j : Fin k => Disjoint (M i) (M j))) :
    G.edgeFinset.card + 2 * ∑ i : Fin k, (M i).card ≤ F (n + k) 3 := by
  have hExt := induced_matching_extension_admissible_and_card G hAdm M hM hDisj
  rw [← hExt.2.2.2]
  exact card_le_F hExt.2.2.1

end ExtensionConstruction

end Erdos600InducedMatching
