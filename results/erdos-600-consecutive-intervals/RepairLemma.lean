module

public import Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Duplication and Repair Lemma

Proves `Erdos600Intervals.partial_duplication_repair` unconditionally via pure finite
double-counting over `S ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - n)` with the
sharpened repair constant `C_r = 2 + (4 + 8 * (r - 1)) * Nat.choose (r - 1) 2`.
-/

@[expose] public section

namespace Erdos600Intervals

section CommonNeighbors

open Classical

/-- Common neighbors of the endpoints of `e : Sym2 V` in `G`. -/
noncomputable def commonNeighborsEdge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Sym2 V → Finset V :=
  Sym2.lift ⟨fun u v => Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w),
    fun u v => by ext w; simp [and_comm]⟩

@[simp]
lemma mem_commonNeighborsEdge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v w : V) :
    w ∈ commonNeighborsEdge G s(u, v) ↔ G.Adj u w ∧ G.Adj v w := by
  simp [commonNeighborsEdge]

lemma card_trianglesContaining_eq_card_commonNeighborsEdge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    (trianglesContaining G s(u, v)).card = (commonNeighborsEdge G s(u, v)).card := by
  symm
  refine Finset.card_bij (fun w _ => ({u, v, w} : Finset V)) ?_ ?_ ?_
  · intro w hw
    rw [mem_commonNeighborsEdge] at hw
    simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.is3Clique_triple_iff, Finset.mem_sym2_iff, Sym2.mem_iff]
    refine ⟨⟨huv, hw.1, hw.2⟩, ?_⟩
    rintro x (rfl | rfl) <;> simp
  · intro w₁ hw₁ w₂ hw₂ h
    rw [mem_commonNeighborsEdge] at hw₁ hw₂
    dsimp only at h
    have hmem : w₁ ∈ ({u, v, w₂} : Finset V) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact absurd hw₁.1 (G.loopless.irrefl _)
    · exact absurd hw₁.2 (G.loopless.irrefl _)
    · rfl
  · intro t ht
    simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
      Finset.mem_sym2_iff, Sym2.mem_iff] at ht
    have hu : u ∈ t := ht.2 u (Or.inl rfl)
    have hv : v ∈ t := ht.2 v (Or.inr rfl)
    have hcard : ((t.erase u).erase v).card = 1 := by
      have hv' : v ∈ t.erase u := Finset.mem_erase.2 ⟨huv.ne.symm, hv⟩
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, ht.1.card_eq]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard
    have hw_mem : w ∈ (t.erase u).erase v := hw.symm ▸ Finset.mem_singleton_self w
    have hwu : w ≠ u := (Finset.mem_erase.1 (Finset.mem_erase.1 hw_mem).2).1
    have hwv : w ≠ v := (Finset.mem_erase.1 hw_mem).1
    have hwt : w ∈ t := Finset.erase_subset _ _ (Finset.erase_subset _ _ hw_mem)
    refine ⟨w, ?_, ?_⟩
    · rw [mem_commonNeighborsEdge]
      exact ⟨ht.1.isClique hu hwt hwu.symm, ht.1.isClique hv hwt hwv.symm⟩
    · have hsub : ({u, v, w} : Finset V) ⊆ t := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard_le : t.card ≤ ({u, v, w} : Finset V).card := by
        rw [ht.1.card_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · exact Finset.mem_singleton.not.2 hwv.symm
        · exact Finset.mem_insert.not.2 (not_or.2 ⟨huv.ne, Finset.mem_singleton.not.2 hwu.symm⟩)
      exact Finset.eq_of_subset_of_card_le hsub hcard_le

end CommonNeighbors

section LiftConstruction

open Classical

/-- Vertex type for partial duplication of `S ⊆ Fin n`: original vertices plus twins for `S`. -/
def LiftVert (n : ℕ) (S : Finset (Fin n)) : Type :=
  Fin n ⊕ {v : Fin n // v ∈ S}

instance instFintypeLiftVert (n : ℕ) (S : Finset (Fin n)) : Fintype (LiftVert n S) :=
  inferInstanceAs (Fintype (Fin n ⊕ {v : Fin n // v ∈ S}))

instance instDecidableEqLiftVert (n : ℕ) (S : Finset (Fin n)) : DecidableEq (LiftVert n S) :=
  inferInstanceAs (DecidableEq (Fin n ⊕ {v : Fin n // v ∈ S}))

lemma card_liftVert (n : ℕ) (S : Finset (Fin n)) :
    Fintype.card (LiftVert n S) = n + S.card := by
  simp [LiftVert]

/-- Projection from `LiftVert n S` back to `Fin n`. -/
def proj {n : ℕ} {S : Finset (Fin n)} : LiftVert n S → Fin n :=
  Sum.elim id Subtype.val

/-- Fiber cardinality over `u : Fin n` in `LiftVert n S`. -/
def fiberSize {n : ℕ} (S : Finset (Fin n)) (u : Fin n) : ℕ :=
  if u ∈ S then 2 else 1

lemma fiberSize_le_two {n : ℕ} (S : Finset (Fin n)) (u : Fin n) : fiberSize S u ≤ 2 := by
  unfold fiberSize; split_ifs <;> omega

lemma fiberSize_eq_card (n : ℕ) (S : Finset (Fin n)) (u : Fin n) :
    (Finset.univ.filter (fun x : LiftVert n S => proj x = u)).card = fiberSize S u := by
  by_cases hu : u ∈ S
  · have hset : Finset.univ.filter (fun x : LiftVert n S => proj x = u) =
        {Sum.inl u, Sum.inr ⟨u, hu⟩} := by
      ext x
      rcases x with a | ⟨a, ha⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj, Sum.elim_inl, id_eq,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h; left; cases h; rfl
        · rintro (h | h)
          · cases h; rfl
          · cases h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj, Sum.elim_inr,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h; right; cases h; rfl
        · rintro (h | h)
          · cases h
          · cases h; rfl
    rw [hset, Finset.card_pair (by simp), fiberSize, if_pos hu]
  · have hset : Finset.univ.filter (fun x : LiftVert n S => proj x = u) = {Sum.inl u} := by
      ext x
      rcases x with a | ⟨a, ha⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj, Sum.elim_inl, id_eq,
          Finset.mem_singleton]
        exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj, Sum.elim_inr,
          Finset.mem_singleton]
        constructor
        · intro h; exfalso; exact hu (h ▸ ha)
        · intro h; cases h
    rw [hset, Finset.card_singleton, fiberSize, if_neg hu]

/-- Lifted graph `G'` on `LiftVert n S`: twins are non-adjacent, edges lift to complete
bipartite graphs between endpoint fibers. -/
def liftGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (LiftVert n S) where
  Adj x y := G.Adj (proj x) (proj y)
  symm _ _ h := G.symm h
  loopless := ⟨fun x h => G.loopless.irrefl (proj x) h⟩

/-- Weight `fiberSize S u * fiberSize S v` of an original edge `s(u, v)`. -/
def edgeLiftWeight {n : ℕ} (S : Finset (Fin n)) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun u v => fiberSize S u * fiberSize S v, fun u v => by simp [mul_comm]⟩

@[simp]
lemma edgeLiftWeight_mk {n : ℕ} (S : Finset (Fin n)) (u v : Fin n) :
    edgeLiftWeight S s(u, v) = fiberSize S u * fiberSize S v := rfl

lemma card_liftEdgeFiber {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {u v : Fin n} (huv : G.Adj u v) :
    ((liftGraph G S).edgeFinset.filter (fun e' => Sym2.map proj e' = s(u, v))).card =
      fiberSize S u * fiberSize S v := by
  let A := Finset.univ.filter (fun x : LiftVert n S => proj x = u)
  let B := Finset.univ.filter (fun y : LiftVert n S => proj y = v)
  rw [← fiberSize_eq_card n S u, ← fiberSize_eq_card n S v, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      liftGraph, Sym2.map_pair_eq, hp.1, hp.2, huv, and_self]
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exfalso; exact huv.ne (hp₁.1.symm.trans hp₂.2)
  · intro e' he'
    induction e' using Sym2.ind with | _ x y =>
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      liftGraph, Sym2.map_pair_eq, Sym2.eq_iff] at he'
    rcases he'.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨(x, y), by simp [hx, hy], rfl⟩
    · exact ⟨(y, x), by simp [hx, hy], Sym2.eq_swap⟩

lemma card_liftEdgeFiber_le_four {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (e : Sym2 (Fin n)) :
    ((liftGraph G S).edgeFinset.filter (fun e' => Sym2.map proj e' = e)).card ≤ 4 := by
  induction e using Sym2.ind with | _ u v =>
  by_cases huv : G.Adj u v
  · rw [card_liftEdgeFiber G S huv]
    calc fiberSize S u * fiberSize S v ≤ 2 * 2 :=
          Nat.mul_le_mul (fiberSize_le_two S u) (fiberSize_le_two S v)
      _ = 4 := rfl
  · have hemp : (liftGraph G S).edgeFinset.filter (fun e' => Sym2.map proj e' = s(u, v)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e' he'
      induction e' using Sym2.ind with | _ x y =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        liftGraph, Sym2.map_pair_eq, Sym2.eq_iff] at he'
      rcases he'.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact huv (hx ▸ hy ▸ he'.1)
      · exact huv (G.symm (hx ▸ hy ▸ he'.1))
    simp [hemp]

lemma card_edgeFinset_liftGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (liftGraph G S).edgeFinset.card = ∑ e ∈ G.edgeFinset, edgeLiftWeight S e := by
  have hmaps : ∀ e' ∈ (liftGraph G S).edgeFinset, Sym2.map proj e' ∈ G.edgeFinset := by
    intro e' he'
    induction e' using Sym2.ind with | _ x y =>
    simpa [SimpleGraph.mem_edgeFinset, liftGraph] using he'
  rw [Finset.card_eq_sum_card_fiberwise (f := Sym2.map proj) (t := G.edgeFinset)
    (fun e' he' => hmaps e' he')]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using he
  exact card_liftEdgeFiber G S huv

lemma card_commonNeighborsEdge_liftGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {x y : LiftVert n S} (_hxy : (liftGraph G S).Adj x y) :
    (commonNeighborsEdge (liftGraph G S) s(x, y)).card =
      (commonNeighborsEdge G s(proj x, proj y)).card +
        (commonNeighborsEdge G s(proj x, proj y) ∩ S).card := by
  have hmaps : ∀ z ∈ commonNeighborsEdge (liftGraph G S) s(x, y),
      proj z ∈ commonNeighborsEdge G s(proj x, proj y) := by
    intro z hz
    simpa [mem_commonNeighborsEdge, liftGraph] using hz
  rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := commonNeighborsEdge G s(proj x, proj y))
    (fun z hz => hmaps z hz)]
  have hfib : ∀ w ∈ commonNeighborsEdge G s(proj x, proj y),
      ((commonNeighborsEdge (liftGraph G S) s(x, y)).filter (fun z => proj z = w)).card =
        fiberSize S w := by
    intro w hw
    rw [← fiberSize_eq_card n S w]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_commonNeighborsEdge, liftGraph]
    constructor
    · rintro ⟨-, hz⟩; exact hz
    · intro hz; rw [hz]; exact ⟨by simpa [mem_commonNeighborsEdge] using hw, rfl⟩
  rw [Finset.sum_congr rfl hfib]
  have hsplit : ∀ w, fiberSize S w = 1 + (if w ∈ S then 1 else 0) := by
    intro w; unfold fiberSize; split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_boole, Nat.cast_id]
  congr 1

/-- Original edges of `G` with at least `2` duplicated common neighbors in `S`. -/
noncomputable def badEdges {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e => 2 ≤ (commonNeighborsEdge G e ∩ S).card)

/-- Step 1 graph: delete all lifts of `badEdges G S` from `liftGraph G S`. -/
def step1Graph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (LiftVert n S) where
  Adj x y := (liftGraph G S).Adj x y ∧ Sym2.map proj s(x, y) ∉ badEdges G S
  symm x y h := ⟨(liftGraph G S).symm h.1, by simpa [Sym2.eq_swap] using h.2⟩
  loopless := ⟨fun x h => (liftGraph G S).loopless.irrefl x h.1⟩

lemma step1Graph_le_liftGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    step1Graph G S ≤ liftGraph G S := fun _ _ h => h.1

lemma maxTriangleMultiplicity_step1Graph {n r : ℕ} (hr : 2 ≤ r) {G : SimpleGraph (Fin n)}
    (hAdm : IsAdmissible n r G) (S : Finset (Fin n)) :
    MaxTriangleMultiplicity (step1Graph G S) r := by
  intro e' he'
  induction e' using Sym2.ind with | _ x y =>
  have he1 : (step1Graph G S).Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he'
  have heLift : (liftGraph G S).Adj x y := he1.1
  have hproj : G.Adj (proj x) (proj y) := heLift
  have hnotBad : Sym2.map proj s(x, y) ∉ badEdges G S := he1.2
  have hmemG : s(proj x, proj y) ∈ G.edgeFinset := by
    simpa [SimpleGraph.mem_edgeFinset] using hproj
  have hle1 : (commonNeighborsEdge G s(proj x, proj y) ∩ S).card ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ (commonNeighborsEdge G s(proj x, proj y) ∩ S).card := by omega
    exact hnotBad (Finset.mem_filter.2 ⟨hmemG, hge2⟩)
  have hsub : trianglesContaining (step1Graph G S) s(x, y) ⊆
      trianglesContaining (liftGraph G S) s(x, y) := by
    intro t ht
    simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht ⊢
    exact ⟨ht.1.mono (step1Graph_le_liftGraph G S), ht.2⟩
  calc (trianglesContaining (step1Graph G S) s(x, y)).card
      ≤ (trianglesContaining (liftGraph G S) s(x, y)).card := Finset.card_le_card hsub
    _ = (commonNeighborsEdge (liftGraph G S) s(x, y)).card :=
        card_trianglesContaining_eq_card_commonNeighborsEdge (liftGraph G S) heLift
    _ = (commonNeighborsEdge G s(proj x, proj y)).card +
          (commonNeighborsEdge G s(proj x, proj y) ∩ S).card :=
        card_commonNeighborsEdge_liftGraph G S heLift
    _ = (trianglesContaining G s(proj x, proj y)).card +
          (commonNeighborsEdge G s(proj x, proj y) ∩ S).card := by
        rw [card_trianglesContaining_eq_card_commonNeighborsEdge G hproj]
    _ ≤ (r - 1) + 1 := Nat.add_le_add (hAdm.2 s(proj x, proj y) hmemG) hle1
    _ = r := by omega

/-- Step 2 graph: keep only edges of `step1Graph G S` lying in at least one triangle. -/
def step2Graph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (LiftVert n S) where
  Adj x y := (step1Graph G S).Adj x y ∧ (trianglesContaining (step1Graph G S) s(x, y)).Nonempty
  symm x y h := ⟨(step1Graph G S).symm h.1, by simpa [Sym2.eq_swap] using h.2⟩
  loopless := ⟨fun x h => (step1Graph G S).loopless.irrefl x h.1⟩

lemma step2Graph_le_step1Graph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    step2Graph G S ≤ step1Graph G S := fun _ _ h => h.1

lemma trianglesContaining_step2Graph_eq {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (e' : Sym2 (LiftVert n S)) :
    trianglesContaining (step2Graph G S) e' = trianglesContaining (step1Graph G S) e' := by
  ext t
  simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
  constructor
  · rintro ⟨ht, he⟩; exact ⟨ht.mono (step2Graph_le_step1Graph G S), he⟩
  · rintro ⟨ht, he⟩
    refine ⟨⟨fun a ha b hb hab => ?_, ht.card_eq⟩, he⟩
    have hadj : (step1Graph G S).Adj a b := ht.isClique ha hb hab
    refine ⟨hadj, ⟨t, ?_⟩⟩
    simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
      Finset.mem_sym2_iff, Sym2.mem_iff]
    exact ⟨ht, fun z hz => by rcases hz with rfl | rfl <;> assumption⟩

lemma isAdmissibleOn_step2Graph {n r : ℕ} (hr : 2 ≤ r) {G : SimpleGraph (Fin n)}
    (hAdm : IsAdmissible n r G) (S : Finset (Fin n)) :
    IsAdmissibleOn (r + 1) (step2Graph G S) := by
  have hmax1 := maxTriangleMultiplicity_step1Graph hr hAdm S
  constructor
  · intro e' he'
    induction e' using Sym2.ind with | _ x y =>
    have h2 : (step2Graph G S).Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he'
    rw [trianglesContaining_step2Graph_eq]
    exact h2.2
  · intro e' he'
    have h1 : e' ∈ (step1Graph G S).edgeFinset := by
      have : e' ∈ (step1Graph G S).edgeSet :=
        SimpleGraph.edgeSet_mono (step2Graph_le_step1Graph G S)
          (by simpa [SimpleGraph.mem_edgeFinset] using he')
      simpa [SimpleGraph.mem_edgeFinset] using this
    rw [trianglesContaining_step2Graph_eq]
    simpa [Nat.add_sub_cancel] using hmax1 e' h1

lemma card_deleted_step2Graph_le {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hAdm : IsAdmissible n r G) (S : Finset (Fin n)) :
    (liftGraph G S).edgeFinset.card ≤
      (step2Graph G S).edgeFinset.card + (4 + 8 * (r - 1)) * (badEdges G S).card := by
  have hsub21 : (step2Graph G S).edgeFinset ⊆ (step1Graph G S).edgeFinset := by
    intro e' he'
    simpa [SimpleGraph.mem_edgeFinset] using
      SimpleGraph.edgeSet_mono (step2Graph_le_step1Graph G S)
        (by simpa [SimpleGraph.mem_edgeFinset] using he')
  have hsub10 : (step1Graph G S).edgeFinset ⊆ (liftGraph G S).edgeFinset := by
    intro e' he'
    simpa [SimpleGraph.mem_edgeFinset] using
      SimpleGraph.edgeSet_mono (step1Graph_le_liftGraph G S)
        (by simpa [SimpleGraph.mem_edgeFinset] using he')
  have hcard_eq : (liftGraph G S).edgeFinset.card - (step2Graph G S).edgeFinset.card =
      ((liftGraph G S).edgeFinset \ (step1Graph G S).edgeFinset).card +
        ((step1Graph G S).edgeFinset \ (step2Graph G S).edgeFinset).card := by
    rw [Finset.card_sdiff_of_subset hsub10, Finset.card_sdiff_of_subset hsub21]
    have hc21 := Finset.card_le_card hsub21
    have hc10 := Finset.card_le_card hsub10
    omega
  have hstep1_del : ((liftGraph G S).edgeFinset \ (step1Graph G S).edgeFinset).card ≤
      4 * (badEdges G S).card := by
    have hcov : (liftGraph G S).edgeFinset \ (step1Graph G S).edgeFinset ⊆
        (badEdges G S).biUnion
          (fun e => (liftGraph G S).edgeFinset.filter (fun e' => Sym2.map proj e' = e)) := by
      intro e' he'
      induction e' using Sym2.ind with | _ x y =>
      simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        step1Graph, not_and, not_not] at he'
      refine Finset.mem_biUnion.2 ⟨Sym2.map proj s(x, y), he'.2 he'.1, ?_⟩
      simp [SimpleGraph.mem_edgeFinset, he'.1]
    calc ((liftGraph G S).edgeFinset \ (step1Graph G S).edgeFinset).card
        ≤ ((badEdges G S).biUnion
            (fun e => (liftGraph G S).edgeFinset.filter (fun e' => Sym2.map proj e' = e))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ e ∈ badEdges G S,
            ((liftGraph G S).edgeFinset.filter (fun e' => Sym2.map proj e' = e)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ badEdges G S, 4 :=
          Finset.sum_le_sum fun e _ => card_liftEdgeFiber_le_four G S e
      _ = 4 * (badEdges G S).card := by simp [mul_comm]
  have hstep2_del : ((step1Graph G S).edgeFinset \ (step2Graph G S).edgeFinset).card ≤
      8 * (r - 1) * (badEdges G S).card := by
    let vertsOf : Sym2 (Fin n) → Finset (Fin n) := fun b => Finset.univ.filter (fun p => p ∈ b)
    have hvertsOf_card : ∀ b : Sym2 (Fin n), (vertsOf b).card ≤ 2 := by
      intro b
      induction b using Sym2.ind with | _ a c =>
      have hsub : vertsOf s(a, c) ⊆ {a, c} := by
        intro p hp
        simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hp
        simpa using hp
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    let targetSet : Finset (Sym2 (LiftVert n S)) :=
      (badEdges G S).biUnion fun b =>
        (vertsOf b).biUnion fun p =>
          (commonNeighborsEdge G b).biUnion fun q =>
            (liftGraph G S).edgeFinset.filter (fun e' => Sym2.map proj e' = s(p, q))
    have hcov2 : (step1Graph G S).edgeFinset \ (step2Graph G S).edgeFinset ⊆ targetSet := by
      intro e' he'
      induction e' using Sym2.ind with | _ x y =>
      simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        step2Graph, not_and, Finset.not_nonempty_iff_eq_empty] at he'
      have hx1y : (step1Graph G S).Adj x y := he'.1
      have hemp : trianglesContaining (step1Graph G S) s(x, y) = ∅ := he'.2 hx1y
      have hGxy : G.Adj (proj x) (proj y) := hx1y.1
      have heG : s(proj x, proj y) ∈ G.edgeFinset := by
        simpa [SimpleGraph.mem_edgeFinset] using hGxy
      obtain ⟨t, ht⟩ := hAdm.1 s(proj x, proj y) heG
      have hne : (commonNeighborsEdge G s(proj x, proj y)).Nonempty := by
        rw [← Finset.card_pos, ← card_trianglesContaining_eq_card_commonNeighborsEdge G hGxy]
        exact Finset.card_pos.2 ⟨t, ht⟩
      obtain ⟨w, hw⟩ := hne
      rw [mem_commonNeighborsEdge] at hw
      let z : LiftVert n S := Sum.inl w
      have hzw : proj z = w := rfl
      have hlxz : (liftGraph G S).Adj x z := by simpa [liftGraph, hzw] using hw.1
      have hlyz : (liftGraph G S).Adj y z := by simpa [liftGraph, hzw] using hw.2
      have hnot_tri : ¬ ((step1Graph G S).Adj x z ∧ (step1Graph G S).Adj y z) := by
        rintro ⟨h1, h2⟩
        have htri : ({x, y, z} : Finset (LiftVert n S)) ∈
            trianglesContaining (step1Graph G S) s(x, y) := by
          simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
            SimpleGraph.is3Clique_triple_iff, Finset.mem_sym2_iff, Sym2.mem_iff]
          exact ⟨⟨hx1y, h1, h2⟩, fun a ha => by rcases ha with rfl | rfl <;> simp⟩
        rw [hemp] at htri
        exact Finset.notMem_empty _ htri
      have hbad_case : (Sym2.map proj s(x, z) ∈ badEdges G S) ∨
          (Sym2.map proj s(y, z) ∈ badEdges G S) := by
        by_cases h1 : (step1Graph G S).Adj x z
        · have h2 : ¬ (step1Graph G S).Adj y z := fun h => hnot_tri ⟨h1, h⟩
          right
          by_contra hnb
          exact h2 ⟨hlyz, hnb⟩
        · left
          by_contra hnb
          exact h1 ⟨hlxz, hnb⟩
      simp only [targetSet, Finset.mem_biUnion, vertsOf, Finset.mem_filter, Finset.mem_univ,
        true_and, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rcases hbad_case with hb | hb
      · refine ⟨s(proj x, w), hb, proj x, by simp, proj y, ?_, ?_⟩
        · simp [mem_commonNeighborsEdge, hGxy, hw.2.symm]
        · exact ⟨hx1y.1, rfl⟩
      · refine ⟨s(proj y, w), hb, proj y, by simp, proj x, ?_, ?_⟩
        · simp [mem_commonNeighborsEdge, hGxy.symm, hw.1.symm]
        · exact ⟨hx1y.1, by simp [Sym2.eq_swap]⟩
    calc ((step1Graph G S).edgeFinset \ (step2Graph G S).edgeFinset).card
        ≤ targetSet.card := Finset.card_le_card hcov2
      _ ≤ ∑ b ∈ badEdges G S,
            ((vertsOf b).biUnion fun p =>
              (commonNeighborsEdge G b).biUnion fun q =>
                (liftGraph G S).edgeFinset.filter (fun e' => Sym2.map proj e' = s(p, q))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ b ∈ badEdges G S, 2 * ((r - 1) * 4) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hbG : b ∈ G.edgeFinset := (Finset.mem_filter.1 hb).1
          have hb_cn : (commonNeighborsEdge G b).card ≤ r - 1 := by
            induction b using Sym2.ind with | _ a c =>
            have hac : G.Adj a c := by simpa [SimpleGraph.mem_edgeFinset] using hbG
            rw [← card_trianglesContaining_eq_card_commonNeighborsEdge G hac]
            exact hAdm.2 s(a, c) hbG
          refine Finset.card_biUnion_le.trans ?_
          calc ∑ p ∈ vertsOf b,
                ((commonNeighborsEdge G b).biUnion fun q =>
                  (liftGraph G S).edgeFinset.filter (fun e' => Sym2.map proj e' = s(p, q))).card
              ≤ ∑ _p ∈ vertsOf b, (r - 1) * 4 := by
                refine Finset.sum_le_sum fun p _ => Finset.card_biUnion_le.trans ?_
                calc ∑ q ∈ commonNeighborsEdge G b,
                      ((liftGraph G S).edgeFinset.filter (fun e' => Sym2.map proj e' = s(p, q))).card
                    ≤ ∑ _q ∈ commonNeighborsEdge G b, 4 :=
                      Finset.sum_le_sum fun q _ => card_liftEdgeFiber_le_four G S s(p, q)
                  _ = (commonNeighborsEdge G b).card * 4 := by simp
                  _ ≤ (r - 1) * 4 := Nat.mul_le_mul_right 4 hb_cn
            _ = (vertsOf b).card * ((r - 1) * 4) := by simp
            _ ≤ 2 * ((r - 1) * 4) := Nat.mul_le_mul_right _ (hvertsOf_card b)
      _ = 8 * (r - 1) * (badEdges G S).card := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  have hdist : (4 + 8 * (r - 1)) * (badEdges G S).card =
      4 * (badEdges G S).card + 8 * (r - 1) * (badEdges G S).card := by ring
  omega

end LiftConstruction

section DoubleCounting

open Classical

lemma powersetCard_filter_mem_card {n k : ℕ} (u : Fin n) :
    ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun S => u ∈ S)).card =
      if 1 ≤ k then (n - 1).choose (k - 1) else 0 := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard k
  by_cases hk : 1 ≤ k
  · rw [if_pos hk]
    have hcard : (Finset.univ.erase u : Finset (Fin n)).card = n - 1 := by
      simp
    rw [← hcard, ← Finset.card_powersetCard (k - 1) (Finset.univ.erase u)]
    refine Finset.card_bij (fun S _ => S.erase u) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      refine Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
      · exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem hS.2, hS.1]
    · intro S₁ hS₁ S₂ hS₂ h
      simp only [Finset.mem_filter] at hS₁ hS₂
      dsimp only at h
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, h]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have huT : u ∉ T := fun h => (Finset.mem_erase.1 (hT.1 h)).1 rfl
      refine ⟨insert u T, ?_, Finset.erase_insert huT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert, true_or, and_true]
      rw [Finset.card_insert_of_notMem huT, hT.2]
      omega
  · rw [if_neg hk]
    have hk0 : k = 0 := by omega
    subst hk0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero] at hS
    have hS0 : S = ∅ := hS.1.2
    subst hS0
    exact Finset.notMem_empty u hS.2

lemma powersetCard_filter_mem_two_card {n k : ℕ} {u v : Fin n} (huv : u ≠ v) :
    ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun S => u ∈ S ∧ v ∈ S)).card =
      if 2 ≤ k then (n - 2).choose (k - 2) else 0 := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard k
  by_cases hk : 2 ≤ k
  · rw [if_pos hk]
    have hcard : ((Finset.univ.erase u).erase v : Finset (Fin n)).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
      omega
    rw [← hcard, ← Finset.card_powersetCard (k - 2) ((Finset.univ.erase u).erase v)]
    refine Finset.card_bij (fun S _ => (S.erase u).erase v) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      refine Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
      · have hx1 : x ≠ v := (Finset.mem_erase.1 hx).1
        have hx2 : x ≠ u := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
        exact Finset.mem_erase.2 ⟨hx1, Finset.mem_erase.2 ⟨hx2, Finset.mem_univ x⟩⟩
      · have hv' : v ∈ S.erase u := Finset.mem_erase.2 ⟨huv.symm, hS.2.2⟩
        rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hS.2.1, hS.1]
        omega
    · intro S₁ hS₁ S₂ hS₂ h
      simp only [Finset.mem_filter] at hS₁ hS₂
      dsimp only at h
      have hv1 : v ∈ S₁.erase u := Finset.mem_erase.2 ⟨huv.symm, hS₁.2.2⟩
      have hv2 : v ∈ S₂.erase u := Finset.mem_erase.2 ⟨huv.symm, hS₂.2.2⟩
      have heq1 : S₁.erase u = S₂.erase u := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, h]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq1]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_erase.1 (hT.1 h)).1 rfl
      have huT : u ∉ insert v T := by
        simp only [Finset.mem_insert, huv, false_or]
        intro h
        exact (Finset.mem_erase.1 (Finset.mem_erase.1 (hT.1 h)).2).1 rfl
      refine ⟨insert u (insert v T), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_insert, true_or, huv.symm, or_true, and_self, and_true]
        rw [Finset.card_insert_of_notMem huT, Finset.card_insert_of_notMem hvT, hT.2]
        omega
      · dsimp only
        rw [Finset.erase_insert huT, Finset.erase_insert hvT]
  · rw [if_neg hk]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
    have h2 : 2 ≤ S.card := by
      have hsub : {u, v} ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact hS.2.1; exact hS.2.2]
      calc 2 = ({u, v} : Finset (Fin n)).card := (Finset.card_pair huv).symm
        _ ≤ S.card := Finset.card_le_card hsub
    omega

lemma mul_powersetCard_one (n k : ℕ) :
    n * (if 1 ≤ k then (n - 1).choose (k - 1) else 0) = k * n.choose k := by
  by_cases hk : 1 ≤ k
  · rw [if_pos hk]
    cases n with
    | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k)]
    | succ n' =>
      rw [Nat.succ_sub_one]
      have h := Nat.choose_mul (n := n' + 1) (k := k) (s := 1) hk
      simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
      linarith
  · rw [if_neg hk]
    have hk0 : k = 0 := by omega
    simp [hk0]

lemma mul_powersetCard_two (n k : ℕ) :
    n * (n - 1) * (if 2 ≤ k then (n - 2).choose (k - 2) else 0) = k * (k - 1) * n.choose k := by
  by_cases hk : 2 ≤ k
  · rw [if_pos hk]
    have h := Nat.choose_mul (n := n) (k := k) (s := 2) hk
    have h1 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact Nat.even_mul_pred_self n |>.two_dvd
    have h2 : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact Nat.even_mul_pred_self k |>.two_dvd
    calc n * (n - 1) * (n - 2).choose (k - 2)
        = (2 * n.choose 2) * (n - 2).choose (k - 2) := by rw [h1]
      _ = 2 * (n.choose 2 * (n - 2).choose (k - 2)) := by ring
      _ = 2 * (n.choose k * k.choose 2) := by rw [h]
      _ = (2 * k.choose 2) * n.choose k := by ring
      _ = k * (k - 1) * n.choose k := by rw [h2]
  · rw [if_neg hk]
    have hkk : k * (k - 1) = 0 := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
    simp [hkk]

lemma sum_edgeLiftWeight_powersetCard {n k : ℕ} {u v : Fin n} (huv : u ≠ v) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, edgeLiftWeight S s(u, v) =
      n.choose k + 2 * (if 1 ≤ k then (n - 1).choose (k - 1) else 0) +
        (if 2 ≤ k then (n - 2).choose (k - 2) else 0) := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard k
  have hterm : ∀ S : Finset (Fin n), edgeLiftWeight S s(u, v) =
      1 + (if u ∈ S then 1 else 0) + (if v ∈ S then 1 else 0) +
        (if u ∈ S ∧ v ∈ S then 1 else 0) := by
    intro S
    simp only [edgeLiftWeight_mk, fiberSize]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
  rw [powersetCard_filter_mem_card u, powersetCard_filter_mem_card v,
    powersetCard_filter_mem_two_card huv]
  ring

lemma sum_badEdges_card_powersetCard {n r k : ℕ} {G : SimpleGraph (Fin n)}
    (hAdm : IsAdmissible n r G) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (badEdges G S).card ≤
      G.edgeFinset.card * Nat.choose (r - 1) 2 *
        (if 2 ≤ k then (n - 2).choose (k - 2) else 0) := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard k
  calc ∑ S ∈ P, (badEdges G S).card
      = ∑ S ∈ P, ∑ e ∈ G.edgeFinset, (if 2 ≤ (commonNeighborsEdge G e ∩ S).card then 1 else 0) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [badEdges, Finset.card_filter]
    _ = ∑ e ∈ G.edgeFinset, ∑ S ∈ P, (if 2 ≤ (commonNeighborsEdge G e ∩ S).card then 1 else 0) :=
          Finset.sum_comm
    _ ≤ ∑ e ∈ G.edgeFinset,
          Nat.choose (r - 1) 2 * (if 2 ≤ k then (n - 2).choose (k - 2) else 0) := by
          refine Finset.sum_le_sum fun e he => ?_
          rw [← Finset.card_filter]
          have hcov : P.filter (fun S => 2 ≤ (commonNeighborsEdge G e ∩ S).card) ⊆
              ((commonNeighborsEdge G e).powersetCard 2).biUnion
                (fun p => P.filter (fun S => p ⊆ S)) := by
            intro S hS
            rw [Finset.mem_filter] at hS
            obtain ⟨p, hp⟩ := Finset.exists_subset_card_eq hS.2
            refine Finset.mem_biUnion.2 ⟨p, ?_, ?_⟩
            · exact Finset.mem_powersetCard.2 ⟨hp.1.trans Finset.inter_subset_left, hp.2⟩
            · exact Finset.mem_filter.2 ⟨hS.1, hp.1.trans Finset.inter_subset_right⟩
          have hcn : (commonNeighborsEdge G e).card ≤ r - 1 := by
            induction e using Sym2.ind with | _ a c =>
            have hac : G.Adj a c := by simpa [SimpleGraph.mem_edgeFinset] using he
            rw [← card_trianglesContaining_eq_card_commonNeighborsEdge G hac]
            exact hAdm.2 s(a, c) he
          calc (P.filter (fun S => 2 ≤ (commonNeighborsEdge G e ∩ S).card)).card
              ≤ (((commonNeighborsEdge G e).powersetCard 2).biUnion
                  (fun p => P.filter (fun S => p ⊆ S))).card := Finset.card_le_card hcov
            _ ≤ ∑ p ∈ (commonNeighborsEdge G e).powersetCard 2,
                  (P.filter (fun S => p ⊆ S)).card := Finset.card_biUnion_le
            _ ≤ ∑ _p ∈ (commonNeighborsEdge G e).powersetCard 2,
                  (if 2 ≤ k then (n - 2).choose (k - 2) else 0) := by
                refine Finset.sum_le_sum fun p hp => ?_
                rw [Finset.mem_powersetCard] at hp
                obtain ⟨w₁, w₂, hwne, rfl⟩ := Finset.card_eq_two.1 hp.2
                have hfeq : P.filter (fun S => ({w₁, w₂} : Finset (Fin n)) ⊆ S) =
                    P.filter (fun S => w₁ ∈ S ∧ w₂ ∈ S) := by
                  ext S; simp [Finset.insert_subset_iff]
                rw [hfeq, powersetCard_filter_mem_two_card hwne]
            _ = (commonNeighborsEdge G e).card.choose 2 *
                  (if 2 ≤ k then (n - 2).choose (k - 2) else 0) := by
                simp
            _ ≤ Nat.choose (r - 1) 2 * (if 2 ≤ k then (n - 2).choose (k - 2) else 0) :=
                Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hcn)
    _ = G.edgeFinset.card * Nat.choose (r - 1) 2 *
          (if 2 ≤ k then (n - 2).choose (k - 2) else 0) := by
          simp [mul_assoc]

end DoubleCounting

section MainTheorem

open Classical

private lemma mul_pred_mul_le (k n : ℕ) (hkn : k ≤ n) (hn : 2 ≤ n) :
    k * (k - 1) * n ≤ k * k * (n - 1) := by
  cases k with
  | zero => simp
  | succ k' =>
    have h1 : k' + 1 ≤ n := hkn
    have h2 : (n - 1) + 1 = n := by omega
    calc (k' + 1) * ((k' + 1) - 1) * n
        = (k' + 1) * k' * ((n - 1) + 1) := by rw [Nat.add_sub_cancel, h2]
      _ = (k' + 1) * (k' * (n - 1) + k') := by ring
      _ ≤ (k' + 1) * (k' * (n - 1) + (n - 1)) := by
          apply Nat.mul_le_mul_left
          apply Nat.add_le_add_left
          omega
      _ = (k' + 1) * (k' + 1) * (n - 1) := by ring

/-- Partial duplication and repair lemma with sharpened constant
`C_r = 2 + (4 + 8 * (r - 1)) * Nat.choose (r - 1) 2`. -/
theorem partial_duplication_repair (r n m : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (hnm : n ≤ m) (hmn : m ≤ 2 * n) :
    let h : ℝ := ((m - n : ℕ) : ℝ) / (n : ℝ)
    let C_r : ℕ := 2 + (4 + 8 * (r - 1)) * Nat.choose (r - 1) 2
    (1 - (C_r : ℝ) * h ^ 2) * ρ n r ≤ ρ m (r + 1) := by
  intro h C_r
  let k : ℕ := m - n
  have hkn : k ≤ n := by omega
  have hm_eq : n + k = m := by omega
  obtain ⟨G, hAdm, hExt⟩ := F_spec n r
  let P := (Finset.univ : Finset (Fin n)).powersetCard k
  have hP_card : P.card = n.choose k := by simp [P]
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
    rw [hP_card]
    exact Nat.cast_pos.2 (Nat.choose_pos hkn)
  have h_step2_le : ∀ S ∈ P, ((step2Graph G S).edgeFinset.card : ℝ) ≤ (F m (r + 1) : ℝ) := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.1 hS).2
    have hVcard : Fintype.card (LiftVert n S) = m := by
      rw [card_liftVert, hScard, hm_eq]
    exact Nat.cast_le.2 (card_le_F_of_equiv (isAdmissibleOn_step2Graph hr hAdm S)
      (Fintype.equivFinOfCardEq hVcard))
  have h_sum_step2 :
      ∑ S ∈ P, ((liftGraph G S).edgeFinset.card : ℝ) -
        ((4 + 8 * (r - 1) : ℕ) : ℝ) * ∑ S ∈ P, ((badEdges G S).card : ℝ) ≤
        (P.card : ℝ) * (F m (r + 1) : ℝ) := by
    calc ∑ S ∈ P, ((liftGraph G S).edgeFinset.card : ℝ) -
          ((4 + 8 * (r - 1) : ℕ) : ℝ) * ∑ S ∈ P, ((badEdges G S).card : ℝ)
        = ∑ S ∈ P, (((liftGraph G S).edgeFinset.card : ℝ) -
            ((4 + 8 * (r - 1) : ℕ) : ℝ) * ((badEdges G S).card : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ S ∈ P, ((step2Graph G S).edgeFinset.card : ℝ) := by
          refine Finset.sum_le_sum fun S _ => ?_
          have hdel := card_deleted_step2Graph_le hAdm S
          have hdelR : ((liftGraph G S).edgeFinset.card : ℝ) ≤
              ((step2Graph G S).edgeFinset.card : ℝ) +
                ((4 + 8 * (r - 1) : ℕ) : ℝ) * ((badEdges G S).card : ℝ) := by
            exact_mod_cast hdel
          linarith
      _ ≤ ∑ _S ∈ P, (F m (r + 1) : ℝ) := Finset.sum_le_sum fun S hS => h_step2_le S hS
      _ = (P.card : ℝ) * (F m (r + 1) : ℝ) := by simp
  let c1 : ℕ := if 1 ≤ k then (n - 1).choose (k - 1) else 0
  let c2 : ℕ := if 2 ≤ k then (n - 2).choose (k - 2) else 0
  have h_sum_lift :
      ∑ S ∈ P, (liftGraph G S).edgeFinset.card =
        F n r * (n.choose k + 2 * c1 + c2) := by
    calc ∑ S ∈ P, (liftGraph G S).edgeFinset.card
        = ∑ S ∈ P, ∑ e ∈ G.edgeFinset, edgeLiftWeight S e := by
          refine Finset.sum_congr rfl fun S _ => card_edgeFinset_liftGraph G S
      _ = ∑ e ∈ G.edgeFinset, ∑ S ∈ P, edgeLiftWeight S e := Finset.sum_comm
      _ = ∑ _e ∈ G.edgeFinset, (n.choose k + 2 * c1 + c2) := by
          refine Finset.sum_congr rfl fun e he => ?_
          induction e using Sym2.ind with | _ u v =>
          have huv : u ≠ v := by
            have hadj : G.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using he
            exact hadj.ne
          exact sum_edgeLiftWeight_powersetCard huv
      _ = F n r * (n.choose k + 2 * c1 + c2) := by
          rw [Finset.sum_const, smul_eq_mul, hExt]
  have h_sum_bad :
      ∑ S ∈ P, (badEdges G S).card ≤ F n r * Nat.choose (r - 1) 2 * c2 := by
    have hb := sum_badEdges_card_powersetCard (k := k) hAdm
    rw [hExt] at hb
    exact hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n - 1 := by omega
    exact Nat.cast_pos.2 this
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hP_real_eq : (P.card : ℝ) = ((n.choose k : ℕ) : ℝ) := by exact_mod_cast hP_card
  have hc1_rel : (c1 : ℝ) / (P.card : ℝ) = h := by
    have hnat : n * c1 = k * n.choose k := mul_powersetCard_one n k
    have hreal : (n : ℝ) * (c1 : ℝ) = (k : ℝ) * ((n.choose k : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hP_real_eq]
    have hch_ne : ((n.choose k : ℕ) : ℝ) ≠ 0 := by rw [← hP_real_eq]; exact hP_pos.ne'
    dsimp [h]
    rw [div_eq_div_iff hch_ne hn_pos.ne']
    nlinarith
  have hc2_rel : (c2 : ℝ) / (P.card : ℝ) =
      ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
    have hnat : n * (n - 1) * c2 = k * (k - 1) * n.choose k := mul_powersetCard_two n k
    have hreal : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (c2 : ℝ) =
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((n.choose k : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hP_real_eq]
    have hch_ne : ((n.choose k : ℕ) : ℝ) ≠ 0 := by rw [← hP_real_eq]; exact hP_pos.ne'
    rw [div_eq_div_iff hch_ne (mul_ne_zero hn_pos.ne' hn1_pos.ne')]
    linarith
  have hc2_le_h2 : (c2 : ℝ) / (P.card : ℝ) ≤ h ^ 2 := by
    rw [hc2_rel]
    have hle_num : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (n : ℝ) ≤
        (k : ℝ) * (k : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast mul_pred_mul_le k n hkn hn
    rw [div_le_iff₀ (mul_pos hn_pos hn1_pos)]
    dsimp [h]
    rw [div_pow]
    have hcalc : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤
        (k : ℝ) ^ 2 * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
      have h' : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) ≤
          (k : ℝ) * (k : ℝ) * ((n - 1 : ℕ) : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hle_num hn_pos.le
      linarith
    calc (k : ℝ) * ((k - 1 : ℕ) : ℝ)
        = ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
          rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hn_pos.ne')]
      _ ≤ ((k : ℝ) ^ 2 * ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hcalc (by positivity)
      _ = (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by ring
  have hcov_id : 1 + 2 * ((c1 : ℝ) / (P.card : ℝ)) + (c2 : ℝ) / (P.card : ℝ) =
      (1 + h) ^ 2 - (h * (1 - h)) / ((n - 1 : ℕ) : ℝ) := by
    rw [hc1_rel, hc2_rel]
    by_cases hk0 : k = 0
    · have hmn0 : m - n = 0 := hk0
      have hk0_real : ((k : ℕ) : ℝ) = 0 := by exact_mod_cast hk0
      dsimp [h]
      rw [hmn0]
      simp [hk0_real]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
      have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
      rw [hk_sub]
      dsimp [h]
      have hk_eq : ((m - n : ℕ) : ℝ) = (k : ℝ) := rfl
      rw [hk_eq]
      field_simp [hn_pos.ne', hn1_pos.ne']
      rw [hn_sub]
      ring
  have hcov_err : (h * (1 - h)) / ((n - 1 : ℕ) : ℝ) ≤ 2 * h ^ 2 := by
    by_cases hk0 : k = 0
    · have hmn0 : m - n = 0 := hk0
      dsimp [h]
      rw [hmn0]
      simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
      have hh_nonneg : 0 ≤ h := by dsimp [h]; positivity
      have hh_le_one : h ≤ 1 := by
        dsimp [h]
        rw [div_le_one hn_pos]
        exact_mod_cast hkn
      have h1_le_kh : (1 : ℝ) / (n : ℝ) ≤ h := by
        dsimp [h]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hk1) hn_pos.le
      have hn_le_2n1 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
      calc (h * (1 - h)) / ((n - 1 : ℕ) : ℝ)
          ≤ h / ((n - 1 : ℕ) : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hn1_pos.le
            nlinarith
        _ ≤ h * (2 / (n : ℝ)) := by
            rw [div_eq_mul_one_div]
            refine mul_le_mul_of_nonneg_left ?_ hh_nonneg
            rw [one_div, inv_eq_one_div, div_le_div_iff₀ hn1_pos hn_pos]
            linarith
        _ ≤ h * (2 * h) := by
            refine mul_le_mul_of_nonneg_left ?_ hh_nonneg
            have h2 : (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
            linarith
        _ = 2 * h ^ 2 := by ring
  have h_main_F :
      (F n r : ℝ) * ((1 + h) ^ 2 - (C_r : ℝ) * h ^ 2) ≤ (F m (r + 1) : ℝ) := by
    have h_step2_div :
        (∑ S ∈ P, ((liftGraph G S).edgeFinset.card : ℝ) -
          ((4 + 8 * (r - 1) : ℕ) : ℝ) * ∑ S ∈ P, ((badEdges G S).card : ℝ)) / (P.card : ℝ) ≤
          (F m (r + 1) : ℝ) := by
      rw [div_le_iff₀ hP_pos]
      linarith
    have h_liftR : ∑ S ∈ P, ((liftGraph G S).edgeFinset.card : ℝ) =
        (F n r : ℝ) * ((P.card : ℝ) + 2 * (c1 : ℝ) + (c2 : ℝ)) := by
      have h' : (∑ S ∈ P, (liftGraph G S).edgeFinset.card : ℕ) =
          F n r * (P.card + 2 * c1 + c2) := by
        rw [hP_card]; exact h_sum_lift
      exact_mod_cast h'
    have h_badR : ∑ S ∈ P, ((badEdges G S).card : ℝ) ≤
        (F n r : ℝ) * ((Nat.choose (r - 1) 2 : ℕ) : ℝ) * (c2 : ℝ) := by
      exact_mod_cast h_sum_bad
    have hF_nonneg : (0 : ℝ) ≤ (F n r : ℝ) := Nat.cast_nonneg _
    have hc_comb : (1 + h) ^ 2 - (C_r : ℝ) * h ^ 2 ≤
        (1 + 2 * ((c1 : ℝ) / (P.card : ℝ)) + (c2 : ℝ) / (P.card : ℝ)) -
          ((4 + 8 * (r - 1) : ℕ) : ℝ) * ((Nat.choose (r - 1) 2 : ℕ) : ℝ) *
            ((c2 : ℝ) / (P.card : ℝ)) := by
      have hCr : (C_r : ℝ) = 2 + ((4 + 8 * (r - 1) : ℕ) : ℝ) * ((Nat.choose (r - 1) 2 : ℕ) : ℝ) := by
        dsimp [C_r]; push_cast; ring
      rw [hcov_id, hCr]
      have hterm1 : (h * (1 - h)) / ((n - 1 : ℕ) : ℝ) ≤ 2 * h ^ 2 := hcov_err
      have hterm2 : ((4 + 8 * (r - 1) : ℕ) : ℝ) * ((Nat.choose (r - 1) 2 : ℕ) : ℝ) *
          ((c2 : ℝ) / (P.card : ℝ)) ≤
          ((4 + 8 * (r - 1) : ℕ) : ℝ) * ((Nat.choose (r - 1) 2 : ℕ) : ℝ) * h ^ 2 :=
        mul_le_mul_of_nonneg_left hc2_le_h2 (by positivity)
      linarith
    have h_num_eq : (F n r : ℝ) * ((1 + 2 * ((c1 : ℝ) / (P.card : ℝ)) + (c2 : ℝ) / (P.card : ℝ)) -
          ((4 + 8 * (r - 1) : ℕ) : ℝ) * ((Nat.choose (r - 1) 2 : ℕ) : ℝ) *
            ((c2 : ℝ) / (P.card : ℝ))) =
        ((F n r : ℝ) * ((P.card : ℝ) + 2 * (c1 : ℝ) + (c2 : ℝ)) -
          ((4 + 8 * (r - 1) : ℕ) : ℝ) *
            ((F n r : ℝ) * ((Nat.choose (r - 1) 2 : ℕ) : ℝ) * (c2 : ℝ))) / (P.card : ℝ) := by
      have hpne : (P.card : ℝ) ≠ 0 := hP_pos.ne'
      rw [eq_div_iff hpne]
      field_simp [hpne]
    have h_num_le : (F n r : ℝ) * ((P.card : ℝ) + 2 * (c1 : ℝ) + (c2 : ℝ)) -
          ((4 + 8 * (r - 1) : ℕ) : ℝ) *
            ((F n r : ℝ) * ((Nat.choose (r - 1) 2 : ℕ) : ℝ) * (c2 : ℝ)) ≤
        ∑ S ∈ P, ((liftGraph G S).edgeFinset.card : ℝ) -
          ((4 + 8 * (r - 1) : ℕ) : ℝ) * ∑ S ∈ P, ((badEdges G S).card : ℝ) := by
      rw [h_liftR]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left h_badR (by positivity)) _
    calc (F n r : ℝ) * ((1 + h) ^ 2 - (C_r : ℝ) * h ^ 2)
        ≤ (F n r : ℝ) * ((1 + 2 * ((c1 : ℝ) / (P.card : ℝ)) + (c2 : ℝ) / (P.card : ℝ)) -
            ((4 + 8 * (r - 1) : ℕ) : ℝ) * ((Nat.choose (r - 1) 2 : ℕ) : ℝ) *
              ((c2 : ℝ) / (P.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hc_comb hF_nonneg
      _ = ((F n r : ℝ) * ((P.card : ℝ) + 2 * (c1 : ℝ) + (c2 : ℝ)) -
            ((4 + 8 * (r - 1) : ℕ) : ℝ) *
              ((F n r : ℝ) * ((Nat.choose (r - 1) 2 : ℕ) : ℝ) * (c2 : ℝ))) / (P.card : ℝ) := h_num_eq
      _ ≤ (∑ S ∈ P, ((liftGraph G S).edgeFinset.card : ℝ) -
            ((4 + 8 * (r - 1) : ℕ) : ℝ) * ∑ S ∈ P, ((badEdges G S).card : ℝ)) / (P.card : ℝ) :=
          div_le_div_of_nonneg_right h_num_le hP_pos.le
      _ ≤ (F m (r + 1) : ℝ) := h_step2_div
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_real : (m : ℝ) = (n : ℝ) * (1 + h) := by
    have hm' : (m : ℝ) = (n : ℝ) + (k : ℝ) := by exact_mod_cast hm_eq.symm
    rw [hm']
    dsimp [h]
    have hk_eq : ((m - n : ℕ) : ℝ) = (k : ℝ) := rfl
    rw [hk_eq, mul_add, mul_one, mul_div_cancel₀ _ hn_pos.ne']
  have h1h_ge_1 : (1 : ℝ) ≤ (1 + h) ^ 2 := by
    have hh_nonneg : 0 ≤ h := by dsimp [h]; positivity
    nlinarith
  have h1h_pos : (0 : ℝ) < (1 + h) ^ 2 := by linarith
  have hdiv : 1 - (C_r : ℝ) * h ^ 2 ≤ ((1 + h) ^ 2 - (C_r : ℝ) * h ^ 2) / (1 + h) ^ 2 := by
    have hCr_nonneg : 0 ≤ (C_r : ℝ) * h ^ 2 := by positivity
    rw [le_div_iff₀ h1h_pos]
    calc (1 - (C_r : ℝ) * h ^ 2) * (1 + h) ^ 2
        = (1 + h) ^ 2 - ((C_r : ℝ) * h ^ 2) * (1 + h) ^ 2 := by ring
      _ ≤ (1 + h) ^ 2 - (C_r : ℝ) * h ^ 2 :=
          sub_le_sub_left (le_mul_of_one_le_right hCr_nonneg h1h_ge_1) _
  have hF_nonneg : (0 : ℝ) ≤ (F n r : ℝ) := Nat.cast_nonneg _
  calc (1 - (C_r : ℝ) * h ^ 2) * ρ n r
      = (1 - (C_r : ℝ) * h ^ 2) * ((F n r : ℝ) / (n : ℝ) ^ 2) := rfl
    _ ≤ (((1 + h) ^ 2 - (C_r : ℝ) * h ^ 2) / (1 + h) ^ 2) * ((F n r : ℝ) / (n : ℝ) ^ 2) := by
        exact mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = ((F n r : ℝ) * ((1 + h) ^ 2 - (C_r : ℝ) * h ^ 2)) / (m : ℝ) ^ 2 := by
        rw [hm_real, mul_pow]
        have h1hne : (1 + h) ^ 2 ≠ 0 := h1h_pos.ne'
        have hn2ne : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_pos.ne'
        field_simp [h1hne, hn2ne]
    _ ≤ (F m (r + 1) : ℝ) / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h_main_F (by positivity)
    _ = ρ m (r + 1) := rfl

end MainTheorem

end Erdos600Intervals
