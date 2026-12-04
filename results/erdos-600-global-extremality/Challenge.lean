module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Challenge: Erdős #600 Global Extremality, Chord Overlay, and Elliptic Paraboloid Formalization

Standalone specification of all shared definitions and all 13 target theorems across
`GlobalExtremality.lean`, `ChordOverlay.lean`, and `EllipticParaboloid.lean`.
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

/-- Theorem 1 (`GlobalExtremality.lean`): low-codegree non-edge matching gain `3 * |I| ≥ |M|` and
`F_3(n) - |E(G)| ≥ ⌈|M| / 3⌉` (and `F_3(n) - F_2(n) ≥ ⌈ν(L_G) / 3⌉` for `F_2(n)`-extremizers). -/
theorem low_codegree_matching_gain {n : ℕ} (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (M : Finset (Sym2 (Fin n))) (hM_sub : M ⊆ lowCodegreeNonEdges G) (hM_match : IsMatching M) :
    open Classical in
    (∃ I ⊆ M, M.card ≤ 3 * I.card ∧ Admissible (addEdges G I) 3 ∧
      (addEdges G I).edgeFinset.card = G.edgeFinset.card + I.card ∧
      (M.card + 2) / 3 ≤ F n 3 - G.edgeFinset.card) ∧
    (G.edgeFinset.card = F n 2 →
      (lowCodegreeMatchingNumber G + 2) / 3 ≤ F n 3 - F n 2) := by sorry

/-- Theorem 2 (`GlobalExtremality.lean`): bounded gap `F_3(n) - F_2(n) ≤ K` on an
`F_2(n)`-extremizer forces an exceptional set `X` of size `≤ 6 * K` outside which every non-edge
has codegree `0` or `≥ 3`. -/
theorem bounded_gap_exceptional_set {n K : ℕ} (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2)
    (hExt : open Classical in G.edgeFinset.card = F n 2)
    (hGap : F n 3 - F n 2 ≤ K) :
    ∃ X : Finset (Fin n), X.card ≤ 6 * K ∧
      ∀ u ∉ X, ∀ v ∉ X, u ≠ v → ¬ G.Adj u v →
        codegree G u v = 0 ∨ 3 ≤ codegree G u v := by sorry

/-- Theorem 3 (`GlobalExtremality.lean`): dyadic doubling inequality `4 * F_2(n) ≤ F_3(2n)` and
finite weighted dyadic telescoping. -/
theorem dyadic_doubling_bound :
    (∀ n : ℕ, 4 * F n 2 ≤ F (2 * n) 3) ∧
    (∀ m K : ℕ, 1 ≤ m →
      ρ m 2 - ρ (2 ^ K * m) 2 ≤
        ∑ k ∈ Finset.Icc 1 K, ((F (2 ^ k * m) 3 : ℝ) - (F (2 ^ k * m) 2 : ℝ)) /
          ((2 ^ k * m : ℝ) ^ 2)) := by sorry

/-- Theorem 4 (`GlobalExtremality.lean`): product and relative-excess sum divergence along dyadic
scales when `ρ_2(2^k m) → 0` (`m ≥ 3`). -/
theorem dyadic_telescoping_divergence {m : ℕ} (hm : 3 ≤ m)
    (hZero : Tendsto (fun k : ℕ => ρ (2 ^ k * m) 2) atTop (nhds 0)) :
    (∀ K : ℕ, ρ m 2 / ρ (2 ^ K * m) 2 ≤
      ∏ k ∈ Finset.Icc 1 K, (F (2 ^ k * m) 3 : ℝ) / (F (2 ^ k * m) 2 : ℝ)) ∧
    Tendsto (fun K : ℕ =>
      ∏ k ∈ Finset.Icc 1 K, (F (2 ^ k * m) 3 : ℝ) / (F (2 ^ k * m) 2 : ℝ)) atTop atTop ∧
    Tendsto (fun K : ℕ =>
      ∑ k ∈ Finset.Icc 1 K, ((F (2 ^ k * m) 3 : ℝ) - (F (2 ^ k * m) 2 : ℝ)) /
        (F (2 ^ k * m) 2 : ℝ)) atTop atTop := by sorry

/-- Theorem 5 (`GlobalExtremality.lean`): every triangle in an `F_3`-admissible graph shares an
edge with at most `3` other triangles (max degree `≤ 3` in `D(H)`). -/
theorem triangle_overlap_max_deg_three {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hAdm : IsAdmissibleOn 3 H)
    (t : {t : Finset V // H.IsNClique 3 t}) :
    open Classical in (triangleOverlapGraph H).degree t ≤ 3 := by sorry

/-- Theorem 6 (`GlobalExtremality.lean`): any `K_3` in the triangle-overlap graph `D(H)` of an
`F_3`-admissible graph belongs to an isolated `K_4`-component in `D(H)`. -/
theorem triangle_overlap_k3_forces_k4 {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hAdm : IsAdmissibleOn 3 H)
    (t₁ t₂ t₃ : {t : Finset V // H.IsNClique 3 t})
    (h12 : (triangleOverlapGraph H).Adj t₁ t₂)
    (h23 : (triangleOverlapGraph H).Adj t₂ t₃)
    (h13 : (triangleOverlapGraph H).Adj t₁ t₃) :
    open Classical in
    ∃ t₄ : {t : Finset V // H.IsNClique 3 t},
      t₄ ≠ t₁ ∧ t₄ ≠ t₂ ∧ t₄ ≠ t₃ ∧
      (triangleOverlapGraph H).Adj t₁ t₄ ∧
      (triangleOverlapGraph H).Adj t₂ t₄ ∧
      (triangleOverlapGraph H).Adj t₃ t₄ ∧
      ∀ x ∈ ({t₁, t₂, t₃, t₄} : Finset {t : Finset V // H.IsNClique 3 t}),
        ∀ y : {t : Finset V // H.IsNClique 3 t},
          (triangleOverlapGraph H).Adj x y →
            y ∈ ({t₁, t₂, t₃, t₄} : Finset {t : Finset V // H.IsNClique 3 t}) := by sorry

/-- Theorem 7 (`ChordOverlay.lean`): adding `X–Z` chords for a vertex-disjoint matching `M` of
unique-sum pairs (`r_{A+A}(a+b) = 2`) to `RS(G, A)` over an odd-order finite abelian group `G`
produces an `F_3`-admissible graph with `3 * |G| * |A| + |G| * |M|` edges. -/
theorem unique_sum_chord_overlay_rs {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    [Fact (Odd (Fintype.card G))]
    (A : Finset G) (hAP : IsThreeAPFree A)
    (M : Finset (Sym2 G))
    (hM_sub : ∀ p ∈ M, ¬ p.IsDiag ∧ (∀ a ∈ p, a ∈ A))
    (hM_match : IsMatching M)
    (hM_uniq : ∀ p ∈ M, ∀ a ∈ A, ∀ b ∈ A, a + b = sym2Sum p → s(a, b) = p) :
    open Classical in
    IsAdmissibleOn 3 (rsChordGraph A M) ∧
    (rsChordGraph A M).edgeFinset.card = 3 * Fintype.card G * A.card + Fintype.card G * M.card ∧
    3 * Fintype.card G * A.card + Fintype.card G * M.card ≤ F (3 * Fintype.card G) 3 := by sorry

/-- Theorem 8 (`ChordOverlay.lean`): on any integer sphere `S_R ⊂ ℤ^d`, pairs `{a₁, a₂}` with
`‖a₁ - a₂‖_2^2 = 2` have a unique sum representation on `S_R`. -/
theorem single_sphere_behrend_unique_sum {d : ℕ} {R : ℤ} {a₁ a₂ b₁ b₂ : Fin d → ℤ}
    (ha₁ : vecNormSq a₁ = R) (ha₂ : vecNormSq a₂ = R)
    (hb₁ : vecNormSq b₁ = R) (hb₂ : vecNormSq b₂ = R)
    (hdist : vecNormSq (a₁ - a₂) = 2)
    (hsum : b₁ + b₂ = a₁ + a₂) :
    (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁) := by sorry

/-- Theorem 9 (`ChordOverlay.lean`): guarded-fiber persistence of unique sums from a 3-AP-free
base `B ⊆ ZMod M` into `A = ⋃_{x ∈ B} F_x ⊆ ZMod p`. -/
theorem guarded_fiber_unique_sum_persistence {M p : ℕ} [NeZero M] [NeZero p]
    (B : Finset (ZMod M)) (hB : IsThreeAPFree B)
    (c : ZMod M → ℤ) (L : ℕ)
    (Ffib : ZMod M → Finset (ZMod p))
    (hBounds : ∀ w ∈ B, 0 ≤ c w ∧ c w + (L : ℤ) < (p : ℤ))
    (hFib : ∀ w ∈ B, ∀ u ∈ Ffib w,
      ∃ u_z : ℤ, c w ≤ u_z ∧ u_z ≤ c w + (L : ℤ) ∧ (u_z : ZMod p) = u)
    (hGuard : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, y + z ≠ x + x →
      ∀ k ∈ ({(-1 : ℤ), 0, 1} : Finset ℤ),
        (2 : ℤ) * (L : ℤ) < |c y + c z - 2 * c x - k * (p : ℤ)|) :
    let A : Finset (ZMod p) := B.biUnion Ffib
    ∀ x ∈ B, ∀ a₁ ∈ Ffib x, ∀ a₂ ∈ Ffib x, ∀ a' ∈ A, ∀ b' ∈ A,
      a' + b' = a₁ + a₂ → a' ∈ Ffib x ∧ b' ∈ Ffib x := by sorry

/-- Theorem 10 (`EllipticParaboloid.lean`): the elliptic paraboloid `P_p ⊂ (ZMod p)^3` for odd
prime `p` and non-square `ε` has cardinality `p^2` and is 3-AP-free. -/
theorem elliptic_paraboloid_3ap_free {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ε : ZMod p) (hε : ¬ IsSquare ε) :
    (paraboloidSet p ε).card = p ^ 2 ∧ IsThreeAPFree (paraboloidSet p ε) := by sorry

/-- Theorem 11 (`EllipticParaboloid.lean`): every `w ∈ (ZMod p)^3 \ 2P_p` has `r_{P_p + P_p}(w) = p + 1`. -/
theorem elliptic_paraboloid_sum_multiplicity {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ε : ZMod p) (hε : ¬ IsSquare ε)
    (w : ZMod p × ZMod p × ZMod p)
    (hw : ∀ q ∈ paraboloidSet p ε, q + q ≠ w) :
    ((paraboloidSet p ε ×ˢ paraboloidSet p ε).filter
      (fun ab => ab.1 + ab.2 = w)).card = p + 1 := by sorry

/-- Theorem 12 (`EllipticParaboloid.lean`): every `w ∉ P_p` has `r_{2P_p - P_p}(w) = p + 1`. -/
theorem elliptic_paraboloid_twominus_multiplicity {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ε : ZMod p) (hε : ¬ IsSquare ε)
    (w : ZMod p × ZMod p × ZMod p)
    (hw : w ∉ paraboloidSet p ε) :
    ((paraboloidSet p ε ×ˢ paraboloidSet p ε).filter
      (fun ab => (ab.1 + ab.1) - ab.2 = w)).card = p + 1 := by sorry

/-- Theorem 13 (`EllipticParaboloid.lean`): concrete Operation GHOST seed `B_{101} ⊆ ZMod 101`
has cardinality `15`, is 3-AP-free, and admits two vertex-disjoint distinct-element triples for
every `t ≠ 0` (`a + b - 2c = t`) and every `t` (`a + b - c = t`), proved without `native_decide`. -/
theorem ghost_seed_101_properties :
    ghostSeed101.card = 15 ∧
    IsThreeAPFree ghostSeed101 ∧
    (∀ t : ZMod 101, t ≠ 0 →
      ∃ a₁ ∈ ghostSeed101, ∃ b₁ ∈ ghostSeed101, ∃ c₁ ∈ ghostSeed101,
      ∃ a₂ ∈ ghostSeed101, ∃ b₂ ∈ ghostSeed101, ∃ c₂ ∈ ghostSeed101,
        ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset (ZMod 101)).card = 6 ∧
        a₁ + b₁ - 2 * c₁ = t ∧ a₂ + b₂ - 2 * c₂ = t) ∧
    (∀ t : ZMod 101,
      ∃ a₁ ∈ ghostSeed101, ∃ b₁ ∈ ghostSeed101, ∃ c₁ ∈ ghostSeed101,
      ∃ a₂ ∈ ghostSeed101, ∃ b₂ ∈ ghostSeed101, ∃ c₂ ∈ ghostSeed101,
        ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset (ZMod 101)).card = 6 ∧
        a₁ + b₁ - c₁ = t ∧ a₂ + b₂ - c₂ = t) := by sorry

end Erdos600GlobalExtremality
