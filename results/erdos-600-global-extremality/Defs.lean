module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Shared Definitions and Core Helpers for Erdős #600 Global Extremality, Chord Overlay, and Elliptic Paraboloid Formalization

Exact verbatim public definitions matching `Challenge.lean` under `warningAsError = true` and
`autoImplicit = false`, followed by helper lemmas on `F`, `Admissible`, `IsAdmissibleOn`,
common neighbors, and graph embeddings.
-/

@[expose] public section

namespace Erdos600GlobalExtremality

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

/-- `G` on an arbitrary finite vertex type `V` is `F_r`-admissible:
every edge lies in `[1, r - 1]` triangles. -/
def IsAdmissibleOn {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V) : Prop :=
  IsTriangleCovered G ∧ MaxTriangleMultiplicity G (r - 1)

/-- `G` on `Fin n` is `F_r`-admissible: every edge lies in `[1, r - 1]` triangles. -/
def Admissible {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  IsTriangleCovered G ∧ MaxTriangleMultiplicity G (r - 1)

/-- Maximum edge count `F_r(n)` of an `F_r`-admissible simple graph on `n` vertices. -/
noncomputable def F (n r : ℕ) : ℕ :=
  open Classical in
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), Admissible G r ∧ G.edgeFinset.card = m}

/-- Normalized extremal edge density `ρ_r(n) = F_r(n) / n^2`. -/
noncomputable def ρ (n r : ℕ) : ℝ := (F n r : ℝ) / (n : ℝ) ^ 2

/-- Codegree (number of common neighbors) of `u, v : V` in `G`. -/
noncomputable def codegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) : ℕ :=
  open Classical in (Finset.univ.filter (fun z : V => G.Adj u z ∧ G.Adj v z)).card

/-- Vertex support of a `Sym2 V` edge finset. -/
noncomputable def edgeSupport {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset (Sym2 V)) : Finset V :=
  open Classical in Finset.univ.filter (fun u => ∃ e ∈ S, u ∈ e)

/-- `M` is a matching (pairwise vertex-disjoint set of non-diagonal pairs). -/
def IsMatching {V : Type} (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧
  (∀ w : V, ∀ e₁ ∈ M, ∀ e₂ ∈ M, w ∈ e₁ → w ∈ e₂ → e₁ = e₂)

/-- Graph obtained by adding a finset of `Sym2 V` edges `I` to `G`. -/
def addEdges {V : Type} (G : SimpleGraph V) (I : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ s(u, v) ∈ I)
  symm _ _ h := h.elim (fun hG => Or.inl hG.symm)
    (fun ⟨hne, he⟩ => Or.inr ⟨hne.symm, by simpa only [Sym2.eq_swap] using he⟩)
  loopless := ⟨fun _ h => h.elim (G.loopless.irrefl _) (fun ⟨hne, _⟩ => hne rfl)⟩

/-- Symmetry of `codegree`. -/
lemma codegree_comm {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) : codegree G u v = codegree G v u := by
  unfold codegree
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

/-- Low-codegree non-edges `L_G = {uv ∉ E(G) : 1 ≤ c_G(u, v) ≤ 2}`. -/
noncomputable def lowCodegreeNonEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (Sym2 V) :=
  open Classical in
  Finset.univ.filter (fun e => ¬ e.IsDiag ∧ e ∉ G.edgeFinset ∧
    Sym2.lift ⟨fun u v => 1 ≤ codegree G u v ∧ codegree G u v ≤ 2,
      fun u v => by dsimp only; rw [codegree_comm]⟩ e)

/-- Matching number `ν(L_G)` of the low-codegree non-edge set `L_G`. -/
noncomputable def lowCodegreeMatchingNumber {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  open Classical in
  sSup {k : ℕ | ∃ M ⊆ lowCodegreeNonEdges G, IsMatching M ∧ M.card = k}

/-- Triangle-overlap graph `D(H)` on triangles of `H`: two distinct triangles are adjacent iff
they share an edge (`|t₁ ∩ t₂| = 2`). -/
def triangleOverlapGraph {V : Type} [DecidableEq V]
    (H : SimpleGraph V) :
    SimpleGraph {t : Finset V // H.IsNClique 3 t} where
  Adj t₁ t₂ := (t₁.1 ∩ t₂.1).card = 2
  symm _ _ h := by dsimp only at h; dsimp only; rw [Finset.inter_comm]; exact h
  loopless := ⟨fun t h => by
    change (t.1 ∩ t.1).card = 2 at h
    rw [Finset.inter_self, t.2.card_eq] at h
    omega⟩

/-- `A` is 3-AP-free in an additive commutative monoid: `a + b = c + c → a = b ∧ b = c`. -/
def IsThreeAPFree {G : Type} [AddCommMonoid G] (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b = c + c → a = b ∧ b = c

/-- Sum of an unordered pair `p : Sym2 G`. -/
def sym2Sum {G : Type} [AddCommMonoid G] : Sym2 G → G :=
  Sym2.lift ⟨(· + ·), add_comm⟩

/-- Adjacency predicate for the tripartite Ruzsa–Szemerédi graph `RS(G, A)` with `X–Z` chords `M`. -/
def rsChordAdj {G : Type} [AddCommGroup G]
    (A : Finset G) (M : Finset (Sym2 G)) (u v : Fin 3 × G) : Prop :=
  (u.1 = 0 ∧ v.1 = 1 ∧ v.2 - u.2 ∈ A) ∨
  (u.1 = 1 ∧ v.1 = 0 ∧ u.2 - v.2 ∈ A) ∨
  (u.1 = 1 ∧ v.1 = 2 ∧ v.2 - u.2 ∈ A) ∨
  (u.1 = 2 ∧ v.1 = 1 ∧ u.2 - v.2 ∈ A) ∨
  (u.1 = 0 ∧ v.1 = 2 ∧ ((∃ c ∈ A, v.2 - u.2 = c + c) ∨ (∃ p ∈ M, v.2 - u.2 = sym2Sum p))) ∨
  (u.1 = 2 ∧ v.1 = 0 ∧ ((∃ c ∈ A, u.2 - v.2 = c + c) ∨ (∃ p ∈ M, u.2 - v.2 = sym2Sum p)))

/-- Tripartite Ruzsa–Szemerédi graph `RS(G, A)` augmented with `X–Z` chord edges for `M`. -/
def rsChordGraph {G : Type} [AddCommGroup G]
    (A : Finset G) (M : Finset (Sym2 G)) : SimpleGraph (Fin 3 × G) where
  Adj := rsChordAdj A M
  symm _ _ h := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))))
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

/-- Squared Euclidean norm on `ℤ^d`. -/
def vecNormSq {d : ℕ} (v : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, v i ^ 2

/-- Elliptic paraboloid point `(x, y, x^2 - ε * y^2) ∈ (ZMod p)^3`. -/
def paraboloidPoint {p : ℕ} (ε x y : ZMod p) : ZMod p × ZMod p × ZMod p :=
  (x, y, x ^ 2 - ε * y ^ 2)

/-- Elliptic paraboloid `P_p = {(x, y, x^2 - ε * y^2) : x, y ∈ ZMod p}` in `(ZMod p)^3`. -/
def paraboloidSet (p : ℕ) [NeZero p] (ε : ZMod p) : Finset (ZMod p × ZMod p × ZMod p) :=
  Finset.univ.image (fun xy : ZMod p × ZMod p => paraboloidPoint ε xy.1 xy.2)

/-- Concrete 15-element Operation GHOST seed `B_{101} ⊆ ZMod 101`. -/
def ghostSeed101 : Finset (ZMod 101) :=
  {7, 18, 20, 27, 37, 42, 49, 51, 55, 58, 62, 70, 72, 76, 81}

section Helpers

open Classical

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
    have hinj : Function.Injective f.sym2Map := Sym2.map.injective f.injective
    have himg : @Finset.image (Sym2 V) (Sym2 (Fin n)) _ f.sym2Map G.edgeFinset =
        (@SimpleGraph.edgeFinset (Fin n) (G.map f)
          (@SimpleGraph.fintypeEdgeSet _ (G.map f) Sym2.instFintype (Classical.decRel _))) := by
      ext e
      simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
      change (∃ e₀ ∈ G.edgeSet, f.sym2Map e₀ = e) ↔ e ∈ (G.map f).edgeSet
      rw [SimpleGraph.edgeSet_map, Set.mem_image]
    rw [← himg, Finset.card_image_of_injective _ hinj]
  convert hle using 1

lemma F_mono_n {n m r : ℕ} (hnm : n ≤ m) : F n r ≤ F m r := by
  obtain ⟨G, hG, hcard⟩ := F_spec n r
  rw [← hcard]
  exact card_le_F_of_emb hG (Fin.castLEEmb hnm)

lemma F_mono_r {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : F n r₁ ≤ F n r₂ := by
  obtain ⟨G, hG, hcard⟩ := F_spec n r₁
  rw [← hcard]
  exact card_le_F ⟨hG.1, fun e he => (hG.2 e he).trans (Nat.sub_le_sub_right hr 1)⟩

lemma mem_edgeSupport_iff {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Sym2 V)} {u : V} :
    u ∈ edgeSupport S ↔ ∃ e ∈ S, u ∈ e := by
  simp [edgeSupport]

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

lemma existsUnique_common_neighbor_of_admissible_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hAdm : IsAdmissibleOn 2 G) {x y : V} (hxy : G.Adj x y) :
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

private def k3Adj (a b : Fin 3) : Prop := a ≠ b

lemma three_le_F {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) : 3 ≤ F n r := by
  have h1 : 3 ≤ F 3 2 := by
    let T : SimpleGraph (Fin 3) :=
      { Adj := k3Adj
        symm := fun _ _ h => h.symm
        loopless := ⟨fun _ h => h rfl⟩ }
    have hT : Admissible T 2 := by
      constructor
      · intro e _
        induction e using Sym2.ind with | _ a b =>
        refine ⟨{0, 1, 2}, ?_⟩
        simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
          SimpleGraph.is3Clique_triple_iff, Finset.mem_sym2_iff, Sym2.mem_iff]
        refine ⟨⟨by simp [T, k3Adj], by simp [T, k3Adj], by simp [T, k3Adj]⟩, fun z _ => ?_⟩
        fin_cases z <;> simp
      · intro e he
        induction e using Sym2.ind with | _ a b =>
        have hab : T.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
        rw [card_trianglesContaining_eq_card_commonNeighbors T hab]
        have hle : (Finset.univ.filter (fun z : Fin 3 => T.Adj a z ∧ T.Adj b z)).card ≤ 1 := by
          have hsub : Finset.univ.filter (fun z : Fin 3 => T.Adj a z ∧ T.Adj b z) ⊆
              (Finset.univ.erase a).erase b := by
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨hz.2.symm, hz.1.symm⟩
          have hcard_erase : ((Finset.univ.erase a).erase b : Finset (Fin 3)).card = 1 := by
            rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ a)]
            · rfl
            · exact Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
          exact (Finset.card_le_card hsub).trans hcard_erase.le
        simpa using hle
    have hTcard : T.edgeFinset.card = 3 := by
      have hset : T.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
        ext e
        induction e using Sym2.ind with | _ a b =>
        fin_cases a <;> fin_cases b <;> simp [T, k3Adj]
      rw [hset]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
    calc (3 : ℕ) = T.edgeFinset.card := hTcard.symm
      _ ≤ F 3 2 := card_le_F hT
  exact h1.trans ((F_mono_n hn).trans (F_mono_r hr))

lemma exists_max_matching_in {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) :
    ∃ M ⊆ E, IsMatching M ∧
      ∀ e ∈ E, e ∉ M → ¬ IsMatching (insert e M) := by
  let MS : Finset (Finset (Sym2 V)) := E.powerset.filter (fun M => IsMatching M)
  have hEmpty : (∅ : Finset (Sym2 V)) ∈ MS := by
    simp only [MS, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image MS Finset.card ⟨∅, hEmpty⟩
  simp only [MS, Finset.mem_filter, Finset.mem_powerset] at hM_mem
  refine ⟨M, hM_mem.1, hM_mem.2, fun e he heM hIns => ?_⟩
  have hInsMem : insert e M ∈ MS := by
    simp only [MS, Finset.mem_filter, Finset.mem_powerset, Finset.insert_subset_iff]
    exact ⟨⟨he, hM_mem.1⟩, hIns⟩
  have hle := hM_max (insert e M) hInsMem
  rw [Finset.card_insert_of_notMem heM] at hle
  omega

end Helpers

end Erdos600GlobalExtremality
