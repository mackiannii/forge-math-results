module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Defs.Filter

/-!
# Shared Definitions for Erdős #600 Formalization

Exact verbatim definitions matching `Challenge.lean` for modular proof development under
`warningAsError = true` and `autoImplicit = false`.
-/

@[expose] public section

namespace Erdos600Intervals

open Filter Topology

/-- Triangles of a simple graph `G` containing an element `e : Sym2 V`. -/
noncomputable def trianglesContaining {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Sym2 V) : Finset (Finset V) :=
  open Classical in
  (G.cliqueFinset 3).filter (fun t => e ∈ t.sym2)

/-- Every edge of `G` belongs to at least one triangle. -/
def IsTriangleCovered {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  open Classical in
  ∀ e ∈ G.edgeFinset, (trianglesContaining G e).Nonempty

/-- Every edge of `G` belongs to at most `k` triangles. -/
def MaxTriangleMultiplicity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : Prop :=
  open Classical in
  ∀ e ∈ G.edgeFinset, (trianglesContaining G e).card ≤ k

/-- `G` on `n` vertices is `F_r`-admissible: every edge lies in `[1, r - 1]` triangles. -/
def IsAdmissible (n r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  IsTriangleCovered G ∧ MaxTriangleMultiplicity G (r - 1)

/-- Maximum edge count `F_r(n)` of an `F_r`-admissible simple graph on `n` vertices. -/
noncomputable def F (n r : ℕ) : ℕ :=
  open Classical in
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), IsAdmissible n r G ∧ G.edgeFinset.card = m}

/-- Erdős #600 threshold `e(n, r) = F_r(n) + 1`. -/
noncomputable def e (n r : ℕ) : ℕ := F n r + 1

/-- Normalized extremal edge density `ρ_r(n) = F_r(n) / n^2`. -/
noncomputable def ρ (n r : ℕ) : ℝ := (F n r : ℝ) / (n : ℝ) ^ 2

/-- Direct Erdős (1987) threshold property on `n`-vertex triangle-covered graphs. -/
def Erdos600Prop (n k r : ℕ) : Prop :=
  open Classical in
  ∀ G : SimpleGraph (Fin n),
    k ≤ G.edgeFinset.card →
    IsTriangleCovered G →
    ∃ edge ∈ G.edgeFinset, r ≤ (trianglesContaining G edge).card

section Helpers

open Classical

/-- An admissible graph on an arbitrary finite vertex type `V`. -/
def IsAdmissibleOn {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V) : Prop :=
  IsTriangleCovered G ∧ MaxTriangleMultiplicity G (r - 1)

lemma isAdmissible_iff_isAdmissibleOn {n r : ℕ} {G : SimpleGraph (Fin n)} :
    IsAdmissible n r G ↔ IsAdmissibleOn r G := Iff.rfl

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

lemma isAdmissible_bot (n r : ℕ) : IsAdmissible n r (⊥ : SimpleGraph (Fin n)) := by
  constructor <;> intro e he <;> simp at he

lemma F_bddAbove (n r : ℕ) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), IsAdmissible n r G ∧ G.edgeFinset.card = m} := by
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro m ⟨G, -, rfl⟩
  exact Finset.card_le_univ _

lemma F_nonempty (n r : ℕ) :
    {m : ℕ | ∃ G : SimpleGraph (Fin n), IsAdmissible n r G ∧ G.edgeFinset.card = m}.Nonempty :=
  ⟨0, ⊥, isAdmissible_bot n r, by simp⟩

lemma F_spec (n r : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsAdmissible n r G ∧ G.edgeFinset.card = F n r :=
  Nat.sSup_mem (F_nonempty n r) (F_bddAbove n r)

lemma card_le_F {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : IsAdmissible n r G) :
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

lemma card_le_F_of_equiv {V : Type} [Fintype V] [DecidableEq V]
    {n r : ℕ} {G : SimpleGraph V} (hG : IsAdmissibleOn r G) (f : V ≃ Fin n) :
    G.edgeFinset.card ≤ F n r :=
  card_le_F_of_emb hG f.toEmbedding

lemma F_mono_r {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : F n r₁ ≤ F n r₂ := by
  obtain ⟨G, hG, hcard⟩ := F_spec n r₁
  rw [← hcard]
  refine card_le_F ⟨hG.1, fun e he => (hG.2 e he).trans (Nat.sub_le_sub_right hr 1)⟩

lemma F_mono_n {n₁ n₂ r : ℕ} (hn : n₁ ≤ n₂) : F n₁ r ≤ F n₂ r := by
  obtain ⟨G, hG, hcard⟩ := F_spec n₁ r
  rw [← hcard]
  exact card_le_F_of_emb hG (Fin.castLEEmb hn)

end Helpers

end Erdos600Intervals
