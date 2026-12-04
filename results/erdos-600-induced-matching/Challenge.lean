module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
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

end Erdos600InducedMatching
