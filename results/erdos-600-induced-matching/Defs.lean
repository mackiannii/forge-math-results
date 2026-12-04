module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Shared Definitions and Core Graph Lemmas for Erdős #600(ii) Induced-Matching Formalization

Exact verbatim definitions matching `Challenge.lean` under `warningAsError = true` and
`autoImplicit = false`, followed by helper lemmas on `F`, `Admissible`, `edgeSupport`,
and triangle/common-neighbor bijections.
-/

@[expose] public section

namespace Erdos600InducedMatching

open Filter Topology

/-- Triangles of `G` containing `e : Sym2 V`. -/
noncomputable def trianglesContaining {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Sym2 V) : Finset (Finset V) :=
  open Classical in (G.cliqueFinset 3).filter (fun t => e ∈ t.sym2)

/-- Every edge of `G` belongs to at least one triangle. -/
def IsTriangleCovered {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  open Classical in ∀ e ∈ G.edgeFinset, (trianglesContaining G e).Nonempty

/-- Every edge of `G` belongs to at most `k` triangles. -/
def MaxTriangleMultiplicity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : Prop :=
  open Classical in ∀ e ∈ G.edgeFinset, (trianglesContaining G e).card ≤ k

/-- `G` on `n` vertices is `F_r`-admissible: every edge lies in `[1, r - 1]` triangles. -/
def Admissible {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  IsTriangleCovered G ∧ MaxTriangleMultiplicity G (r - 1)

/-- Maximum edge count `F_r(n)` of an `F_r`-admissible simple graph on `n` vertices. -/
noncomputable def F (n r : ℕ) : ℕ :=
  open Classical in
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), Admissible G r ∧ G.edgeFinset.card = m}

/-- Erdős #600 threshold `e(n, r) = F_r(n) + 1`. -/
noncomputable def e (n r : ℕ) : ℕ := F n r + 1

/-- Normalized extremal edge density `ρ_r(n) = F_r(n) / n^2`. -/
noncomputable def ρ (n r : ℕ) : ℝ := (F n r : ℝ) / (n : ℝ) ^ 2

/-- Direct Erdős (1987) threshold property on `n`-vertex triangle-covered graphs. -/
def Erdos600Prop (n k r : ℕ) : Prop :=
  open Classical in
  ∀ G : SimpleGraph (Fin n), k ≤ G.edgeFinset.card → IsTriangleCovered G →
    ∃ edge ∈ G.edgeFinset, r ≤ (trianglesContaining G edge).card

/-- Vertex support of an edge set `S`: all vertices incident to some edge in `S`. -/
noncomputable def edgeSupport {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset (Sym2 V)) : Finset V :=
  open Classical in Finset.univ.filter (fun u => ∃ e ∈ S, u ∈ e)

/-- `S` is an induced matching in `G`. -/
def IsInducedMatching {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  open Classical in
  S ⊆ G.edgeFinset ∧
  (∀ u : V, ∀ e₁ ∈ S, ∀ e₂ ∈ S, u ∈ e₁ → u ∈ e₂ → e₁ = e₂) ∧
  (∀ u ∈ edgeSupport S, ∀ w ∈ edgeSupport S, G.Adj u w → s(u, w) ∈ S)

/-- Canonical neighborhood edge set of `v` in `G`. -/
noncomputable def canonicalMatching {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Sym2 (Fin n)) :=
  open Classical in G.edgeFinset.filter (fun e => ∀ u ∈ e, G.Adj v u)

/-- Extended simple graph on `Fin (n + k)` adding `k` independent vertices `Fin.natAdd n i`
joined to `edgeSupport (M i)`. -/
noncomputable def inducedMatchingExtension {n k : ℕ} (G : SimpleGraph (Fin n))
    (M : Fin k → Finset (Sym2 (Fin n))) : SimpleGraph (Fin (n + k)) where
  Adj a b :=
    (∃ (u v : Fin n), a = Fin.castAdd k u ∧ b = Fin.castAdd k v ∧ G.Adj u v) ∨
    (∃ (i : Fin k) (u : Fin n), a = Fin.natAdd n i ∧ b = Fin.castAdd k u ∧ u ∈ edgeSupport (M i)) ∨
    (∃ (i : Fin k) (u : Fin n), a = Fin.castAdd k u ∧ b = Fin.natAdd n i ∧ u ∈ edgeSupport (M i))
  symm _ _ h :=
    h.elim (fun ⟨u, v, h1, h2, hadj⟩ => Or.inl ⟨v, u, h2, h1, hadj.symm⟩)
      (fun h' => h'.elim
        (fun ⟨i, u, h1, h2, hu⟩ => Or.inr (Or.inr ⟨i, u, h2, h1, hu⟩))
        (fun ⟨i, u, h1, h2, hu⟩ => Or.inr (Or.inl ⟨i, u, h2, h1, hu⟩)))
  loopless := ⟨fun _ h =>
    h.elim (fun ⟨_, _, h1, h2, hadj⟩ => hadj.ne (Fin.castAdd_injective n k (h1.symm.trans h2)))
      (fun h' => h'.elim
        (fun ⟨i, u, h1, h2, _⟩ => Nat.not_le_of_gt u.isLt
          ((Nat.le_add_right n i.val).trans (Nat.le_of_eq (congrArg Fin.val (h1.symm.trans h2)))))
        (fun ⟨i, u, h1, h2, _⟩ => Nat.not_le_of_gt u.isLt
          ((Nat.le_add_right n i.val).trans (Nat.le_of_eq (congrArg Fin.val (h2.symm.trans h1))))))⟩

/-- `n` is a tail-density record order for `ρ_2`: `3 ≤ n` and `ρ m 2 ≤ ρ n 2` for all `m ≥ n`. -/
def TailRecord (n : ℕ) : Prop :=
  3 ≤ n ∧ ∀ m ≥ n, ρ m 2 ≤ ρ n 2

/-- Linear apex index `j.val * k + i.val : Fin (t * k)` for `(j, i) : Fin t × Fin k`. -/
def apexIdx {t k : ℕ} (j : Fin t) (i : Fin k) : Fin (t * k) :=
  ⟨j.val * k + i.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (j.val * k))
      (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul j.val k).symm)
        (Nat.mul_le_mul_right k (Nat.succ_le_of_lt j.isLt)))⟩

/-- Multi-apex extension on `Fin (n + t * k)` adding `t * k` independent apices
`Fin.natAdd n (apexIdx j i)` each joined to `edgeSupport (M i)`. -/
noncomputable def multiApexExtension {n k : ℕ} (G : SimpleGraph (Fin n))
    (M : Fin k → Finset (Sym2 (Fin n))) (t : ℕ) : SimpleGraph (Fin (n + t * k)) where
  Adj a b :=
    (∃ (u v : Fin n), a = Fin.castAdd (t * k) u ∧ b = Fin.castAdd (t * k) v ∧ G.Adj u v) ∨
    (∃ (j : Fin t) (i : Fin k) (u : Fin n),
      a = Fin.natAdd n (apexIdx j i) ∧ b = Fin.castAdd (t * k) u ∧ u ∈ edgeSupport (M i)) ∨
    (∃ (j : Fin t) (i : Fin k) (u : Fin n),
      a = Fin.castAdd (t * k) u ∧ b = Fin.natAdd n (apexIdx j i) ∧ u ∈ edgeSupport (M i))
  symm _ _ h :=
    h.elim (fun ⟨u, v, h1, h2, hadj⟩ => Or.inl ⟨v, u, h2, h1, hadj.symm⟩)
      (fun h' => h'.elim
        (fun ⟨j, i, u, h1, h2, hu⟩ => Or.inr (Or.inr ⟨j, i, u, h2, h1, hu⟩))
        (fun ⟨j, i, u, h1, h2, hu⟩ => Or.inr (Or.inl ⟨j, i, u, h2, h1, hu⟩)))
  loopless := ⟨fun _ h =>
    h.elim (fun ⟨_, _, h1, h2, hadj⟩ => hadj.ne (Fin.castAdd_injective n (t * k) (h1.symm.trans h2)))
      (fun h' => h'.elim
        (fun ⟨j, i, u, h1, h2, _⟩ => Nat.not_le_of_gt u.isLt
          ((Nat.le_add_right n (apexIdx j i).val).trans
            (Nat.le_of_eq (congrArg Fin.val (h1.symm.trans h2)))))
        (fun ⟨j, i, u, h1, h2, _⟩ => Nat.not_le_of_gt u.isLt
          ((Nat.le_add_right n (apexIdx j i).val).trans
            (Nat.le_of_eq (congrArg Fin.val (h2.symm.trans h1))))))⟩

/-- Original triangles of `G` with at least `2` edges covered by `⋃ i, M i`. -/
noncomputable def coveredTrianglesGe2 {n k : ℕ} (G : SimpleGraph (Fin n))
    (M : Fin k → Finset (Sym2 (Fin n))) : Finset (Finset (Fin n)) :=
  open Classical in
  (G.cliqueFinset 3).filter (fun t =>
    2 ≤ ((Finset.univ.biUnion M).filter (fun e => e ∈ t.sym2)).card)

section Helpers

open Classical

/-- An admissible graph on an arbitrary finite vertex type `V`. -/
def IsAdmissibleOn {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V) : Prop :=
  IsTriangleCovered G ∧ MaxTriangleMultiplicity G (r - 1)

lemma admissible_iff_isAdmissibleOn {n r : ℕ} {G : SimpleGraph (Fin n)} :
    Admissible G r ↔ IsAdmissibleOn r G := Iff.rfl

lemma trianglesContaining_map {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (f : V ↪ W) (e : Sym2 V) :
    trianglesContaining (G.map f) (f.sym2Map e) =
      (trianglesContaining G e).map ⟨Finset.map f, Finset.map_injective f⟩ := by
  ext s
  simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
    Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_sym2_iff]
  constructor
  · rintro ⟨hs, he⟩
    obtain ⟨t, ht, rfl⟩ := (SimpleGraph.isNClique_map_iff (by decide : 1 < 3)).1 hs
    refine ⟨t, ⟨ht, fun v hv => ?_⟩, rfl⟩
    have hv' : f v ∈ t.map f := he (f v) (by simpa [Function.Embedding.sym2Map] using hv)
    simpa [Finset.mem_map] using hv'
  · rintro ⟨t, ⟨ht, he⟩, rfl⟩
    refine ⟨ht.map, fun w hw => ?_⟩
    change w ∈ Sym2.map f e at hw
    rw [Sym2.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact Finset.mem_map_of_mem f (he v hv)

lemma isAdmissibleOn_map {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {r : ℕ} {G : SimpleGraph V}
    (hG : IsAdmissibleOn r G) (f : V ↪ W) :
    IsAdmissibleOn r (G.map f) := by
  constructor
  · intro e he
    have he' : e ∈ (G.map f).edgeSet := by simpa only [SimpleGraph.mem_edgeFinset] using he
    rw [SimpleGraph.edgeSet_map, Set.mem_image] at he'
    obtain ⟨e₀, he₀, rfl⟩ := he'
    obtain ⟨t, ht⟩ := hG.1 e₀ (by simpa only [SimpleGraph.mem_edgeFinset] using he₀)
    refine ⟨t.map f, ?_⟩
    rw [trianglesContaining_map]
    exact Finset.mem_map_of_mem _ ht
  · intro e he
    have he' : e ∈ (G.map f).edgeSet := by simpa only [SimpleGraph.mem_edgeFinset] using he
    rw [SimpleGraph.edgeSet_map, Set.mem_image] at he'
    obtain ⟨e₀, he₀, rfl⟩ := he'
    rw [trianglesContaining_map, Finset.card_map]
    exact hG.2 e₀ (by simpa only [SimpleGraph.mem_edgeFinset] using he₀)

lemma admissible_bot (n r : ℕ) : Admissible (⊥ : SimpleGraph (Fin n)) r := by
  constructor <;> intro e he <;> simp at he

lemma F_bddAbove (n r : ℕ) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), Admissible G r ∧ G.edgeFinset.card = m} := by
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro m ⟨G, -, rfl⟩
  exact Finset.card_le_univ _

lemma F_nonempty (n r : ℕ) :
    {m : ℕ | ∃ G : SimpleGraph (Fin n), Admissible G r ∧ G.edgeFinset.card = m}.Nonempty :=
  ⟨0, ⊥, admissible_bot n r, by simp⟩

lemma F_spec (n r : ℕ) :
    ∃ G : SimpleGraph (Fin n), Admissible G r ∧ G.edgeFinset.card = F n r :=
  Nat.sSup_mem (F_nonempty n r) (F_bddAbove n r)

lemma card_le_F {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : Admissible G r) :
    G.edgeFinset.card ≤ F n r :=
  le_csSup (F_bddAbove n r) ⟨G, hG, rfl⟩

lemma card_le_F_of_emb {V : Type} [Fintype V] [DecidableEq V]
    {n r : ℕ} {G : SimpleGraph V} (hG : IsAdmissibleOn r G) (f : V ↪ Fin n) :
    G.edgeFinset.card ≤ F n r := by
  have hmap := isAdmissibleOn_map hG f
  have hle := card_le_F hmap
  have hcard : G.edgeFinset.card =
      (@SimpleGraph.edgeFinset (Fin n) (G.map f)
        (@SimpleGraph.fintypeEdgeSet _ (G.map f) Sym2.instFintype (Classical.decRel _))).card := by
    refine Finset.card_bij (fun e _ => f.sym2Map e) ?_ (fun _ _ _ _ h => f.sym2Map.injective h) ?_
    · intro e he
      have he' : e ∈ G.edgeSet := by simpa only [SimpleGraph.mem_edgeFinset] using he
      have hm : f.sym2Map e ∈ (G.map f).edgeSet := by rw [SimpleGraph.edgeSet_map]; exact ⟨e, he', rfl⟩
      simpa only [SimpleGraph.mem_edgeFinset] using hm
    · intro e he
      have he' : e ∈ (G.map f).edgeSet := by simpa only [SimpleGraph.mem_edgeFinset] using he
      rw [SimpleGraph.edgeSet_map, Set.mem_image] at he'
      obtain ⟨e₀, he₀, rfl⟩ := he'
      exact ⟨e₀, by simpa only [SimpleGraph.mem_edgeFinset] using he₀, rfl⟩
  exact hcard.symm ▸ hle

lemma F_mono_r {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : F n r₁ ≤ F n r₂ := by
  obtain ⟨G, hG, hcard⟩ := F_spec n r₁
  rw [← hcard]
  refine card_le_F ⟨hG.1, fun e he => (hG.2 e he).trans (Nat.sub_le_sub_right hr 1)⟩

lemma F_mono_n {n₁ n₂ r : ℕ} (hn : n₁ ≤ n₂) : F n₁ r ≤ F n₂ r := by
  obtain ⟨G, hG, hcard⟩ := F_spec n₁ r
  rw [← hcard]
  exact card_le_F_of_emb hG (Fin.castLEEmb hn)

lemma mem_edgeSupport_iff {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Sym2 V)} {u : V} :
    u ∈ edgeSupport S ↔ ∃ e ∈ S, u ∈ e := by
  simp [edgeSupport]

/-- The triangles of `G` containing an edge `s(x, y)` are in bijection with common neighbors
of `x` and `y`. -/
lemma card_trianglesContaining_eq_card_commonNeighbors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    (trianglesContaining G s(x, y)).card =
      (Finset.univ.filter (fun z : V => G.Adj x z ∧ G.Adj y z)).card := by
  symm
  refine Finset.card_bij (fun z _ => ({x, y, z} : Finset V)) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.is3Clique_triple_iff, Finset.mem_sym2_iff, Sym2.mem_iff]
    refine ⟨⟨hxy, hz.1, hz.2⟩, fun w hw => ?_⟩
    rcases hw with rfl | rfl <;> simp
  · intro z₁ hz₁ z₂ hz₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    dsimp only at hEq
    have hz₁_mem : z₁ ∈ ({x, y, z₂} : Finset V) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁_mem
    rcases hz₁_mem with rfl | rfl | h
    · exact absurd hz₁.1 (G.loopless.irrefl _)
    · exact absurd hz₁.2 (G.loopless.irrefl _)
    · exact h
  · intro t ht
    simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
      Finset.mem_sym2_iff, Sym2.mem_iff] at ht
    rcases ht with ⟨ht3, hxy_mem⟩
    have hx : x ∈ t := hxy_mem x (Or.inl rfl)
    have hy : y ∈ t := hxy_mem y (Or.inr rfl)
    have hsub : ({x, y} : Finset V) ⊆ t := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hcard_pair : ({x, y} : Finset V).card = 2 := by
      rw [Finset.card_pair hxy.ne]
    have hcard_sdiff : (t \ {x, y}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, ht3.2, hcard_pair]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.1 hcard_sdiff
    have hz_mem : z ∈ t \ {x, y} := by rw [hz_eq]; simp
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_mem
    have hxz : G.Adj x z := ht3.1 hx hz_mem.1 (Ne.symm hz_mem.2.1)
    have hyz : G.Adj y z := ht3.1 hy hz_mem.1 (Ne.symm hz_mem.2.2)
    refine ⟨z, by simp [hxz, hyz], ?_⟩
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact hx
      · exact hy
      · exact hz_mem.1
    · intro hw
      by_cases hwx : w = x
      · exact Or.inl hwx
      · by_cases hwy : w = y
        · exact Or.inr (Or.inl hwy)
        · have hw_sdiff : w ∈ t \ {x, y} := Finset.mem_sdiff.2 ⟨hw, by simp [hwx, hwy]⟩
          rw [hz_eq, Finset.mem_singleton] at hw_sdiff
          exact Or.inr (Or.inr hw_sdiff)

/-- In an `F_2`-admissible graph, every edge `s(x, y)` has a unique common neighbor. -/
lemma existsUnique_common_neighbor_of_admissible_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hAdm : Admissible G 2) {x y : Fin n} (hxy : G.Adj x y) :
    ∃! z : Fin n, G.Adj x z ∧ G.Adj y z := by
  have he : s(x, y) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hxy
  have hge : 1 ≤ (trianglesContaining G s(x, y)).card := Finset.card_pos.2 (hAdm.1 s(x, y) he)
  have hle : (trianglesContaining G s(x, y)).card ≤ 1 := hAdm.2 s(x, y) he
  have hcard : (Finset.univ.filter (fun z : Fin n => G.Adj x z ∧ G.Adj y z)).card = 1 := by
    rw [← card_trianglesContaining_eq_card_commonNeighbors G hxy]
    omega
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.1 hcard
  refine ⟨z, ?_, ?_⟩
  · have : z ∈ Finset.univ.filter (fun w : Fin n => G.Adj x w ∧ G.Adj y w) := by
      rw [hz_eq]; simp
    simpa using this
  · intro w hw
    have : w ∈ Finset.univ.filter (fun u : Fin n => G.Adj x u ∧ G.Adj y u) := by
      simpa using hw
    rw [hz_eq, Finset.mem_singleton] at this
    exact this

end Helpers

section PaidCompressionDefs

/-- Intact triangles of `G` completely disjoint from `S`. -/
noncomputable def intactTriangles {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  open Classical in (G.cliqueFinset 3).filter (fun t => Disjoint t S)

/-- Retained graph on `V \ S`, keeping edges belonging to an intact triangle disjoint from `S`. -/
def retainedGraph {V : Type} (G : SimpleGraph V) (S : Finset V) :
    SimpleGraph {v : V // v ∉ S} where
  Adj u v := G.Adj u.1 v.1 ∧ ∃ w : {v : V // v ∉ S}, G.Adj u.1 w.1 ∧ G.Adj v.1 w.1
  symm _ _ h := ⟨h.1.symm, h.2.imp fun _ hw => ⟨hw.2, hw.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- Orphaned edges of `G` in `V \ S`: edges whose triangle in `G` has its 3rd vertex in `S`. -/
noncomputable def orphanedEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 {v : V // v ∉ S}) :=
  open Classical in
  (Finset.univ : Finset (Sym2 {v : V // v ∉ S})).filter (fun e =>
    Sym2.map Subtype.val e ∈ G.edgeFinset ∧
    ∃ t ∈ G.cliqueFinset 3, Sym2.map Subtype.val e ∈ t.sym2 ∧ (t ∩ S).card = 1)

/-- Full retained-plus-restored graph on `V \ S`. -/
def compressedBaseGraph {V : Type} {k : ℕ} (G : SimpleGraph V) (S : Finset V)
    (M : Fin k → Finset (Sym2 {v : V // v ∉ S})) : SimpleGraph {v : V // v ∉ S} where
  Adj u v := (retainedGraph G S).Adj u v ∨ (u ≠ v ∧ ∃ i : Fin k, s(u, v) ∈ M i)
  symm _ _ h :=
    h.elim (fun h' => Or.inl h'.symm)
      (fun ⟨hne, i, hi⟩ => Or.inr ⟨hne.symm, i, by rwa [Sym2.eq_swap]⟩)
  loopless := ⟨fun _ h =>
    h.elim (fun h' => (retainedGraph G S).loopless.irrefl _ h') (fun ⟨hne, _⟩ => hne rfl)⟩

/-- Paid-compressed graph on `(V \ S) ⊕ Fin k`, extending `compressedBaseGraph G S M`
by `k` independent apices joined to `edgeSupport (M i)`. -/
noncomputable def compressedGraph {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) (S : Finset V)
    (M : Fin k → Finset (Sym2 {v : V // v ∉ S})) :
    SimpleGraph ({v : V // v ∉ S} ⊕ Fin k) where
  Adj a b := open Classical in
    match a, b with
    | Sum.inl u, Sum.inl v => (compressedBaseGraph G S M).Adj u v
    | Sum.inr i, Sum.inl u => u ∈ edgeSupport (M i)
    | Sum.inl u, Sum.inr i => u ∈ edgeSupport (M i)
    | Sum.inr _, Sum.inr _ => False
  symm a b h := by
    cases a <;> cases b
    · exact h.symm
    · exact h
    · exact h
    · exact h
  loopless := ⟨fun a h => by
    cases a
    · exact (compressedBaseGraph G S M).loopless.irrefl _ h
    · exact h⟩

/-- Original triangles of `G` sacrificed by deleting `S` and restoring only `⋃ i, M i`. -/
noncomputable def sacrificedTriangles {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) (S : Finset V)
    (M : Fin k → Finset (Sym2 {v : V // v ∉ S})) : Finset (Finset V) :=
  open Classical in
  (G.cliqueFinset 3).filter (fun t =>
    ¬ Disjoint t S ∧ ¬ ∃ i : Fin k, ∃ e ∈ M i, Sym2.map Subtype.val e ∈ t.sym2)

/-- Valid paid-compression condition: each `M i` consists of orphaned edges, is an induced
matching in `compressedBaseGraph G S M`, and the `M i` are pairwise edge-disjoint. -/
def IsValidCompression {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) (S : Finset V)
    (M : Fin k → Finset (Sym2 {v : V // v ∉ S})) : Prop :=
  (∀ i : Fin k, M i ⊆ orphanedEdges G S) ∧
  (∀ i : Fin k, IsInducedMatching (compressedBaseGraph G S M) (M i)) ∧
  Pairwise (fun i j : Fin k => Disjoint (M i) (M j))

/-- Projection from cloned vertex set `W ⊕ {w : W // w ∈ U}` back to `W`. -/
def cloneProj {W : Type} {U : Finset W} : W ⊕ {w : W // w ∈ U} → W
  | Sum.inl w => w
  | Sum.inr w => w.1

/-- Graph `H_U` obtained from `H` by duplicating every vertex in `U` once. -/
def clonedGraph {W : Type} (H : SimpleGraph W) (U : Finset W) :
    SimpleGraph (W ⊕ {w : W // w ∈ U}) where
  Adj x y := H.Adj (cloneProj x) (cloneProj y)
  symm _ _ h := h.symm
  loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩

/-- Edge multiplicity `(1 + 1_{u ∈ U})(1 + 1_{v ∈ U})` under cloning `U`. -/
def cloneEdgeWeight {W : Type} [DecidableEq W] (U : Finset W) : Sym2 W → ℕ :=
  Sym2.lift ⟨fun u v => (1 + if u ∈ U then 1 else 0) * (1 + if v ∈ U then 1 else 0),
    fun _ _ => mul_comm _ _⟩

end PaidCompressionDefs

section TargetedCompressionDefs

/-- Adjacency quadratic form `∑ u, ∑ v, if H.Adj u v then x u * x v else 0`. -/
noncomputable def quadA {W : Type} [Fintype W] (H : SimpleGraph W) (x : W → ℝ) : ℝ :=
  open Classical in ∑ u : W, ∑ v : W, if H.Adj u v then x u * x v else 0

/-- Edges of `H` with both endpoints inside `A`. -/
noncomputable def edgesWithin {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (A : Finset W) : Finset (Sym2 W) :=
  open Classical in H.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ A)

/-- Edges of `H` with one endpoint in `A₁` and one endpoint in `A₂`. -/
noncomputable def edgesBetween {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (A₁ A₂ : Finset W) : Finset (Sym2 W) :=
  open Classical in H.edgeFinset.filter (fun e => (∃ u ∈ e, u ∈ A₁) ∧ (∃ v ∈ e, v ∈ A₂))

end TargetedCompressionDefs

end Erdos600InducedMatching
