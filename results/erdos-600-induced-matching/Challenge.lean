module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Challenge: Erdős #600(ii) Induced-Matching, Multi-Apex, Sampling, and Two-Edge Replacement Framework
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

/-- An admissible graph on an arbitrary finite vertex type `V`. -/
def IsAdmissibleOn {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V) : Prop :=
  IsTriangleCovered G ∧ MaxTriangleMultiplicity G (r - 1)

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

/-- Equivalence `e(n, r) = F_r(n) + 1` with the Erdős (1987) Problem 11 threshold. -/
theorem e_eq_sInf_erdos600Prop (n r : ℕ) (hr : 1 ≤ r) :
    e n r = sInf {k : ℕ | Erdos600Prop n k r} := by sorry

/-- Unconditional Ruzsa-Szemerédi upper bound: `ρ_r(n) → 0` for every fixed `r ≥ 2`. -/
theorem density_tendsto_zero (r : ℕ) (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ => ρ n r) atTop (nhds 0) := by sorry

/-- Canonical neighborhood matchings of an `F_2`-admissible graph are induced, pairwise
edge-disjoint, partition `G.edgeFinset`, and satisfy `2 * card = degree`. -/
theorem canonical_matching_is_induced_and_disjoint {n : ℕ} (G : SimpleGraph (Fin n))
    (hAdm : Admissible G 2) :
    open Classical in
    (∀ v : Fin n, IsInducedMatching G (canonicalMatching G v)) ∧
    Pairwise (fun u v : Fin n => Disjoint (canonicalMatching G u) (canonicalMatching G v)) ∧
    (Finset.univ.biUnion (canonicalMatching G) = G.edgeFinset) ∧
    (∑ v : Fin n, (canonicalMatching G v).card = G.edgeFinset.card) ∧
    (∀ v : Fin n, 2 * (canonicalMatching G v).card = G.degree v) := by sorry

/-- Induced-matching extension has exact triangle multiplicities `1` and `2`, is `F_3`-admissible,
and adds exactly `2 * ∑ |M_i|` edges. -/
theorem induced_matching_extension_admissible_and_card {n k : ℕ}
    (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (M : Fin k → Finset (Sym2 (Fin n)))
    (hM : ∀ i : Fin k, IsInducedMatching G (M i))
    (hDisj : Pairwise (fun i j : Fin k => Disjoint (M i) (M j))) :
    open Classical in
    let G' := inducedMatchingExtension G M
    (∀ (i : Fin k) (u : Fin n), u ∈ edgeSupport (M i) →
      (trianglesContaining G' s(Fin.natAdd n i, Fin.castAdd k u)).card = 1) ∧
    (∀ e ∈ G.edgeFinset,
      (trianglesContaining G' (Sym2.map (Fin.castAdd k) e)).card =
        if ∃ i : Fin k, e ∈ M i then 2 else 1) ∧
    Admissible G' 3 ∧
    G'.edgeFinset.card = G.edgeFinset.card + 2 * ∑ i : Fin k, (M i).card := by sorry

/-- Extremal lower bound `F_3(n + k) ≥ |E(G)| + 2 * ∑ |M_i|`. -/
theorem F3_ge_of_induced_matchings {n k : ℕ}
    (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (M : Fin k → Finset (Sym2 (Fin n)))
    (hM : ∀ i : Fin k, IsInducedMatching G (M i))
    (hDisj : Pairwise (fun i j : Fin k => Disjoint (M i) (M j))) :
    open Classical in
    G.edgeFinset.card + 2 * ∑ i : Fin k, (M i).card ≤ F (n + k) 3 := by sorry

/-- Infinitely many tail-density record orders exist unconditionally for `ρ_2`. -/
theorem exists_infinitely_many_tail_record_orders :
    ∀ N : ℕ, ∃ n ≥ N, 3 ≤ n ∧ ∀ m ≥ n, ρ m 2 ≤ ρ n 2 := by sorry

/-- Exact induced-matching disproof criterion for Erdős #600(ii). -/
theorem induced_matching_disproves_part_ii
    (hHyp : open Classical in
      ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ,
        ∃ G : SimpleGraph (Fin n), ∃ M : Fin k → Finset (Sym2 (Fin n)),
          TailRecord n ∧ Admissible G 2 ∧ G.edgeFinset.card = F n 2 ∧
          (∀ i : Fin k, IsInducedMatching G (M i)) ∧
          Pairwise (fun i j : Fin k => Disjoint (M i) (M j)) ∧
          let P : ℕ := ∑ i : Fin k, (M i).card
          (1 + ε) * (1 + (k : ℝ) / (n : ℝ)) ^ 2 ≤ 1 + 2 * (P : ℝ) / (F n 2 : ℝ)) :
    ¬ Filter.Tendsto (fun m : ℕ => (e m 3 : ℝ) / (e m 2 : ℝ)) Filter.atTop (nhds 1) := by sorry

/-- Proportional induced-matching disproof criterion for Erdős #600(ii). -/
theorem induced_matching_proportional_disproof
    (hHyp : open Classical in
      ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ,
        ∃ G : SimpleGraph (Fin n), ∃ M : Fin k → Finset (Sym2 (Fin n)),
          TailRecord n ∧ Admissible G 2 ∧ G.edgeFinset.card = F n 2 ∧
          (∀ i : Fin k, IsInducedMatching G (M i)) ∧
          Pairwise (fun i j : Fin k => Disjoint (M i) (M j)) ∧
          (k : ℝ) ≤ c * (n : ℝ) ∧
          let P : ℕ := ∑ i : Fin k, (M i).card
          (c + c ^ 2 / 2 + δ) * (F n 2 : ℝ) ≤ (P : ℝ)) :
    ¬ Filter.Tendsto (fun m : ℕ => (e m 3 : ℝ) / (e m 2 : ℝ)) Filter.atTop (nhds 1) := by sorry

/-- Contrapositive canonical degree bound on `F_2(n)`-extremizers at tail-record orders. -/
theorem part_ii_implies_canonical_degree_bound
    (hTend : Filter.Tendsto (fun m : ℕ => (e m 3 : ℝ) / (e m 2 : ℝ)) Filter.atTop (nhds 1)) :
    open Classical in
    ∀ c : ℝ, 0 < c → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
      ∀ n ≥ N, TailRecord n →
        ∀ G : SimpleGraph (Fin n), Admissible G 2 → G.edgeFinset.card = F n 2 →
          ∀ S : Finset (Fin n), (S.card : ℝ) ≤ c * (n : ℝ) →
            ((∑ v ∈ S, G.degree v : ℕ) : ℝ) < (2 * c + c ^ 2 + 2 * δ) * (F n 2 : ℝ) := by sorry

/-- Random vertex-sampling bound for every fixed `r ≥ 2`, `n ≥ 3`, `k ≥ 0`. -/
theorem random_vertex_sampling_bound (n k r : ℕ) (hn : 3 ≤ n) (hr : 2 ≤ r) :
    F (n + k) r * Nat.choose n 3 ≤ Nat.choose (n + k) 3 * F n r := by sorry

/-- Multi-apex extension achieves exact triangle multiplicities `1` and `t + 1`, is
`F_{t+2}`-admissible, and adds `2 * t * ∑ |M_i|` edges. -/
theorem multi_apex_extension_admissible_and_card {n k t : ℕ}
    (ht : 1 ≤ t) (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (M : Fin k → Finset (Sym2 (Fin n)))
    (hM : ∀ i : Fin k, IsInducedMatching G (M i))
    (hDisj : Pairwise (fun i j : Fin k => Disjoint (M i) (M j))) :
    open Classical in
    let G' := multiApexExtension G M t
    (∀ (j : Fin t) (i : Fin k) (u : Fin n), u ∈ edgeSupport (M i) →
      (trianglesContaining G' s(Fin.natAdd n (apexIdx j i), Fin.castAdd (t * k) u)).card = 1) ∧
    (∀ e ∈ G.edgeFinset,
      (trianglesContaining G' (Sym2.map (Fin.castAdd (t * k)) e)).card =
        if ∃ i : Fin k, e ∈ M i then t + 1 else 1) ∧
    Admissible G' (t + 2) ∧
    G'.edgeFinset.card = G.edgeFinset.card + 2 * t * ∑ i : Fin k, (M i).card := by sorry

/-- Exact `+1` telescoping product identity for successive Erdős #600 thresholds. -/
theorem telescoping_ratio_identity (m t : ℕ) :
    (∏ j ∈ Finset.range t, ((e m (j + 3) : ℝ) / (e m (j + 2) : ℝ))) =
      ((F m (t + 2) : ℝ) + 1) / ((F m 2 : ℝ) + 1) := by sorry

/-- Direct `r = 2` disproof criterion from sublinear induced-matching covers without tail records. -/
theorem sublinear_cover_disproves_part_ii_r2
    (hHyp : open Classical in
      ∃ ε : ℝ, 0 < ε ∧ ∀ (N : ℕ) (η : ℝ), 0 < η →
        ∃ n ≥ N, ∃ k : ℕ, ∃ G : SimpleGraph (Fin n), ∃ M : Fin k → Finset (Sym2 (Fin n)),
          3 ≤ n ∧ (k : ℝ) ≤ η * (n : ℝ) ∧ Admissible G 2 ∧
          (∀ i : Fin k, IsInducedMatching G (M i)) ∧
          Pairwise (fun i j : Fin k => Disjoint (M i) (M j)) ∧
          (1 + ε) * (F n 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) + 2 * ((∑ i : Fin k, (M i).card : ℕ) : ℝ)) :
    ¬ Filter.Tendsto (fun m : ℕ => (e m 3 : ℝ) / (e m 2 : ℝ)) Filter.atTop (nhds 1) := by sorry

/-- Generalized fixed-`r` multi-apex disproof criterion for any positive constant fraction `α > 0`. -/
theorem generalized_fixed_r_multi_apex_disproof
    (hHyp : open Classical in
      ∃ α : ℝ, 0 < α ∧ ∀ (N : ℕ) (η : ℝ), 0 < η →
        ∃ n ≥ N, ∃ k : ℕ, ∃ G : SimpleGraph (Fin n), ∃ M : Fin k → Finset (Sym2 (Fin n)),
          3 ≤ n ∧ (k : ℝ) ≤ η * (n : ℝ) ∧ Admissible G 2 ∧
          (∀ i : Fin k, IsInducedMatching G (M i)) ∧
          Pairwise (fun i j : Fin k => Disjoint (M i) (M j)) ∧
          α * (F n 2 : ℝ) ≤ ((∑ i : Fin k, (M i).card : ℕ) : ℝ)) :
    ∃ r : ℕ, 2 ≤ r ∧ ¬ Filter.Tendsto (fun m : ℕ => (e m (r + 1) : ℝ) / (e m r : ℝ)) Filter.atTop (nhds 1) := by sorry

/-- Two-edge triangle replacement bound: `|E(G)| + 3 * Q ≤ F_2(n + k)`. -/
theorem two_edge_triangle_replacement_bound {n k : ℕ}
    (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (M : Fin k → Finset (Sym2 (Fin n)))
    (hM : ∀ i : Fin k, IsInducedMatching G (M i))
    (hDisj : Pairwise (fun i j : Fin k => Disjoint (M i) (M j))) :
    open Classical in
    G.edgeFinset.card + 3 * (coveredTrianglesGe2 G M).card ≤ F (n + k) 2 := by sorry

/-- Combined replacement and sampling bound yielding `Q = o(F_2(n))` and the `1/2`-ceiling. -/
theorem extremizer_multi_covered_triangles_bound {n k : ℕ}
    (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (M : Fin k → Finset (Sym2 (Fin n)))
    (hM : ∀ i : Fin k, IsInducedMatching G (M i))
    (hDisj : Pairwise (fun i j : Fin k => Disjoint (M i) (M j))) :
    open Classical in
    (G.edgeFinset.card + 3 * (coveredTrianglesGe2 G M).card) * Nat.choose n 3 ≤
      Nat.choose (n + k) 3 * F n 2 := by sorry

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
    open Classical in
    let H := compressedGraph G S M
    let B := (sacrificedTriangles G S M).card
    IsAdmissibleOn 2 H ∧
    Fintype.card ({v : V // v ∉ S} ⊕ Fin k) = Fintype.card V - S.card + k ∧
    (k ≤ S.card → Fintype.card ({v : V // v ∉ S} ⊕ Fin k) = Fintype.card V - (S.card - k)) ∧
    H.edgeFinset.card + 3 * B = G.edgeFinset.card ∧
    H.edgeFinset.card = G.edgeFinset.card - 3 * B := by sorry

/-- Uniform `s`-subset vertex cloning of any `F_2`-admissible graph `H` on `W` (`N = |W| ≥ 2`,
`0 ≤ s ≤ N`): every `U` of size `s` gives an `F_3`-admissible graph `clonedGraph H U` with
triangle multiplicity in `[1, 2]`, `N + s` vertices, and exact edge count
`∑ e ∈ H.edgeFinset, cloneEdgeWeight U e`; averaging over `U ∈ powersetCard s univ` yields the
cleared-denominator bound `H.edgeFinset.card * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1)) ≤
F (N + s) 3 * (N * (N - 1))`. -/
theorem uniform_subset_cloning_admissible_and_avg {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hAdm : IsAdmissibleOn 2 H)
    {s : ℕ} (hs : s ≤ Fintype.card W) (hN : 2 ≤ Fintype.card W) :
    open Classical in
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
      F (N + s) 3 * (N * (N - 1)) := by sorry

/-- Exact real and natural-number paid-compression lower bound on `F n 3`: whenever `N = n - s`,
`2 ≤ N`, `s ≤ N`, and an `F_2`-admissible graph `H` on `N` vertices attains `m - 3 * B` edges,
`(F n 3 : ℝ) ≥ ((m - 3 * B : ℕ) : ℝ) * (1 + 2 * (s : ℝ) / (N : ℝ) + (s : ℝ) * ((s : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)))`. -/
theorem paid_compression_bound {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hAdm : IsAdmissibleOn 2 H)
    {n s m B N : ℕ} (hN_def : N = Fintype.card W) (hN_sub : N = n - s)
    (hN2 : 2 ≤ N) (hsN : s ≤ N)
    (hHcard : open Classical in H.edgeFinset.card = m - 3 * B) :
    ((m - 3 * B : ℕ) : ℝ) *
        (1 + 2 * (s : ℝ) / (N : ℝ) + (s : ℝ) * ((s : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))) ≤
      (F n 3 : ℝ) ∧
    (m - 3 * B) * (N * (N - 1) + 2 * s * (N - 1) + s * (s - 1)) ≤ F n 3 * (N * (N - 1)) := by sorry

/-- Target A (Part (i) at `r = 2`): if for every sufficiently large `n`, some `F_2(n)`-extremizer
admits lossless compression (`B = 0`, `s ≥ 1`), then eventually
`((F n 3 : ℝ) - (F n 2 : ℝ)) ≥ 2 * (F n 2 : ℝ) / ((n : ℝ) - 1)`; combined with
`F_2(n) / n → ∞`, this implies `F_3(n) - F_2(n) → ∞`. -/
theorem lossless_compression_part_i_divergence
    (hLossless : open Classical in
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∃ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ)
          (M : Fin k → Finset (Sym2 {v : Fin n // v ∉ S})),
          Admissible G 2 ∧ G.edgeFinset.card = F n 2 ∧
          IsValidCompression G S M ∧
          (sacrificedTriangles G S M).card = 0 ∧
          1 ≤ S.card - k)
    (hSuper : Tendsto (fun n : ℕ => (F n 2 : ℝ) / (n : ℝ)) atTop atTop) :
    (∀ᶠ n : ℕ in atTop, 2 * (F n 2 : ℝ) / ((n : ℝ) - 1) ≤ (F n 3 : ℝ) - (F n 2 : ℝ)) ∧
    Tendsto (fun n : ℕ => (F n 3 : ℝ) - (F n 2 : ℝ)) atTop atTop := by sorry

/-- Target B (Part (ii) at `r = 2`): if there exist fixed `δ ∈ (0, 1/2]` and `ε > 0` such that
infinitely often `n` admits paid compression of an `F_2(n)`-extremizer saving `s` vertices
(`s / n ≥ δ`) with edge-loss fraction `3 * B / m ≤ 2 * δ - δ^2 - ε`, then
`¬ Tendsto (fun n => (F n 3 : ℝ) / (F n 2 : ℝ)) atTop (nhds 1)`. -/
theorem paid_compression_part_ii_disproof
    (hHyp : open Classical in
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
    ¬ Tendsto (fun n : ℕ => (F n 3 : ℝ) / (F n 2 : ℝ)) atTop (nhds 1) := by sorry

/-- Target B corollary for the Erdős #600 threshold ratio `e(n, 3) / e(n, 2)`. -/
theorem paid_compression_e_part_ii_disproof
    (hHyp : open Classical in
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
    ¬ Tendsto (fun n : ℕ => (e n 3 : ℝ) / (e n 2 : ℝ)) atTop (nhds 1) := by sorry

/-- Track A: exact quadratic decomposition of `|E(clonedGraph H U)|` in terms of centered
indicator `x = w - p`, vertex degrees, and `quadA H x`. -/
theorem targeted_cloning_quadratic_decomp {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (U : Finset W) (hN : 0 < Fintype.card W) :
    open Classical in
    let N := Fintype.card W
    let m := H.edgeFinset.card
    let p : ℝ := (U.card : ℝ) / (N : ℝ)
    let w : W → ℝ := fun v => if v ∈ U then 1 else 0
    let x : W → ℝ := fun v => w v - p
    let d : W → ℝ := fun v => (H.degree v : ℝ)
    (∑ v : W, x v = 0) ∧
    ((clonedGraph H U).edgeFinset.card : ℝ) =
      (1 + p) ^ 2 * (m : ℝ) + (1 + p) * (∑ v : W, d v * x v) + (1 / 2 : ℝ) * quadA H x := by sorry

/-- Track A counterexample: an explicit cap-1 extremizer `H` on `N` vertices (`m_H = F N 2`) and
clone set `U` of size `s` strictly beat both the uniform subset-cloning expectation and
`(1 + p)^2 * F N 2`. -/
theorem targeted_cloning_beats_uniform_ceiling_witness :
    open Classical in
    ∃ (N s : ℕ) (H : SimpleGraph (Fin N)) (U : Finset (Fin N)),
      2 ≤ N ∧ 1 ≤ s ∧ s ≤ N ∧
      Admissible H 2 ∧
      H.edgeFinset.card = F N 2 ∧
      U.card = s ∧
      let m : ℕ := H.edgeFinset.card
      let p : ℝ := (s : ℝ) / (N : ℝ)
      (m : ℝ) * (1 + 2 * (s : ℝ) / (N : ℝ) +
          (s : ℝ) * ((s : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))) <
        ((clonedGraph H U).edgeFinset.card : ℝ) ∧
      (1 + p) ^ 2 * (F N 2 : ℝ) < ((clonedGraph H U).edgeFinset.card : ℝ) := by sorry

/-- Track B: balanced two-population cloning bound on `F (3 * h) 3` with exact finite-sample
within-population variance term. -/
theorem two_population_imbalance_bound {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hAdm : IsAdmissibleOn 2 H)
    {h s₁ s₂ : ℕ} (hh : 2 ≤ h) (hN : Fintype.card W = 2 * h)
    (A₁ A₂ : Finset W) (hA₁ : A₁.card = h) (hA₂ : A₂.card = h) (hDisj : Disjoint A₁ A₂)
    (hs_sum : s₁ + s₂ = h) :
    open Classical in
    let m : ℕ := H.edgeFinset.card
    let p₁ : ℝ := (s₁ : ℝ) / (h : ℝ)
    let p₂ : ℝ := (s₂ : ℝ) / (h : ℝ)
    let D : ℝ := (∑ v ∈ A₁, (H.degree v : ℝ)) - (∑ v ∈ A₂, (H.degree v : ℝ))
    let eA₁ : ℕ := (edgesWithin H A₁).card
    let eA₂ : ℕ := (edgesWithin H A₂).card
    let eCross : ℕ := (edgesBetween H A₁ A₂).card
    (9 / 4 : ℝ) * (m : ℝ) + (3 / 2 : ℝ) * (p₁ - 1 / 2) * D +
        (p₁ - 1 / 2) ^ 2 * ((eA₁ : ℝ) + (eA₂ : ℝ) - (eCross : ℝ)) -
        (p₁ * (1 - p₁) * (eA₁ : ℝ) + p₂ * (1 - p₂) * (eA₂ : ℝ)) / ((h : ℝ) - 1) ≤
      (F (3 * h) 3 : ℝ) := by sorry

/-- Track B explicit `5/16` degree-imbalance amplification bound with explicit finite-sample
constant `C = 3 / 4`. -/
theorem two_population_five_sixteenths_bound {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hAdm : IsAdmissibleOn 2 H)
    {h : ℕ} (hh : 2 ≤ h) (hN : Fintype.card W = 2 * h)
    (hm_pos : open Classical in 0 < H.edgeFinset.card)
    (A₁ A₂ : Finset W) (hA₁ : A₁.card = h) (hA₂ : A₂.card = h) (hDisj : Disjoint A₁ A₂) :
    open Classical in
    let m : ℕ := H.edgeFinset.card
    let D : ℝ := (∑ v ∈ A₁, (H.degree v : ℝ)) - (∑ v ∈ A₂, (H.degree v : ℝ))
    (9 / 4 : ℝ) * (m : ℝ) + (5 / 16 : ℝ) * D ^ 2 / (m : ℝ) -
        (3 / 4 : ℝ) * (m : ℝ) / ((h : ℝ) - 1) ≤
      (F (3 * h) 3 : ℝ) := by sorry

/-- Track C: centered Rayleigh-quotient upper and lower bounds for `|E(clonedGraph H U)|`,
together with the exact norm identity `∑ v, x v ^ 2 = p * (1 - p) * N`. -/
theorem centered_rayleigh_cloning_bound {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (U : Finset W) (hN : 0 < Fintype.card W) :
    open Classical in
    let N := Fintype.card W
    let m := H.edgeFinset.card
    let p : ℝ := (U.card : ℝ) / (N : ℝ)
    let w : W → ℝ := fun v => if v ∈ U then 1 else 0
    let x : W → ℝ := fun v => w v - p
    let d : W → ℝ := fun v => (H.degree v : ℝ)
    (∑ v : W, x v ^ 2 = p * (1 - p) * (N : ℝ)) ∧
    (∀ Λ : ℝ, (∀ y : W → ℝ, ∑ v : W, y v = 0 → quadA H y ≤ Λ * ∑ v : W, y v ^ 2) →
      ((clonedGraph H U).edgeFinset.card : ℝ) ≤
        (1 + p) ^ 2 * (m : ℝ) + (1 + p) * (∑ v : W, d v * x v) +
          (1 / 2 : ℝ) * Λ * (p * (1 - p) * (N : ℝ))) ∧
    (∀ lamMin : ℝ, (∀ y : W → ℝ, ∑ v : W, y v = 0 → lamMin * ∑ v : W, y v ^ 2 ≤ quadA H y) →
      (1 + p) ^ 2 * (m : ℝ) + (1 + p) * (∑ v : W, d v * x v) +
          (1 / 2 : ℝ) * lamMin * (p * (1 - p) * (N : ℝ)) ≤
        ((clonedGraph H U).edgeFinset.card : ℝ)) := by sorry

/-- Track E foundation: sharp deterministic factor-two upper bound `F n 3 ≤ 2 * F n 2`. -/
theorem factor_two_upper_bound (n : ℕ) : F n 3 ≤ 2 * F n 2 := by sorry

/-- Unconditional obstruction I: gluing an `F_2(s + 1)`-extremizer onto the `N = n - s`-vertex
compressed graph at a shared vertex yields an `F_2`-admissible graph on `n` vertices whenever
`s + 1 ≤ n`, forcing `F (s + 1) 2 ≤ 3 * B` (and hence `1 ≤ B` whenever `2 ≤ s`). -/
theorem paid_compression_gluing_lower_bound {n k : ℕ}
    (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (hExt : open Classical in G.edgeFinset.card = F n 2)
    (S : Finset (Fin n)) (M : Fin k → Finset (Sym2 {v : Fin n // v ∉ S}))
    (hComp : IsValidCompression G S M)
    (hs_lt : S.card - k + 1 ≤ n) :
    open Classical in
    let s : ℕ := S.card - k
    let B : ℕ := (sacrificedTriangles G S M).card
    F (s + 1) 2 ≤ 3 * B ∧ (2 ≤ s → 1 ≤ B) := by sorry

/-- Unconditional obstruction II: lossless compression (`B = 0`, `s ≥ 1`) of an `F_2(n)`-extremizer
forces `F n 2 ≤ F (n - s) 2` (hence `F n 2 ≤ F (n - 1) 2`, contradicting `F (n - 1) 2 < F n 2`);
moreover, at every order `n ≥ 3`, lossless compression saving `s ≥ 2` vertices is unconditionally
impossible. -/
theorem lossless_compression_forces_flat_F2 {n k : ℕ}
    (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (hExt : open Classical in G.edgeFinset.card = F n 2)
    (S : Finset (Fin n)) (M : Fin k → Finset (Sym2 {v : Fin n // v ∉ S}))
    (hComp : IsValidCompression G S M)
    (hB0 : open Classical in (sacrificedTriangles G S M).card = 0)
    (hs1 : 1 ≤ S.card - k) :
    let s : ℕ := S.card - k
    F n 2 ≤ F (n - s) 2 ∧
    F n 2 ≤ F (n - 1) 2 ∧
    (3 ≤ n → 2 ≤ s → False) := by sorry

end Erdos600InducedMatching
