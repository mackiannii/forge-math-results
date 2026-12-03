module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.Complex.Exponential

/-!
# Challenge: Infinite Families of Sharp Width-4 Projective-Line Extremizers

Formal specification of the hitting-set weight functional `W_s(A)` (via `indexedWeight`) and
unconditional infinite families of sharp `4`-uniform adjunction extremizers attaining ratio
`d / (d + 3)` for every `m ≥ 1` and `d ∈ {2, 3, 4}` on `17^m + 1 + d` colors, built from
`P¹(GF(17^m))` circle designs `S(3, 18, 17^m + 1)` and an explicit `7`-STS(9) partition on
an `18`-point circle template.

Problem context: Allagan, Bobga, Pereyra, Ngwane, and Gao,
*Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs* (arXiv:2612.00371v1),
Lemma 7.9 and Conjecture 8.3.
Circle design `S(3, q + 1, q^m + 1)` via `PGL₂(GF(q^m))`: classical projective geometry and
Michael Huber (2005), *The Classification of Flag-Transitive Steiner 3-Designs*, Main Theorem (2).

Main claimed results:
1. `InfiniteGeometricExtremizers.exists_sharp_width_four_projective_line`:
   For all `m ≥ 1` and `d ∈ {2, 3, 4}`, there exist a finite type `V` of cardinality
   `17 ^ m + 1 + d`, a `4`-uniform list family `A`, and a `d`-element set `D` with
   `0 < indexedWeight 4 A` and `indexedWeight 4 (D :: A) / indexedWeight 4 A = d / (d + 3)`.
2. `InfiniteGeometricExtremizers.exists_exact_4_7_family`:
   Special corollary at `d = 4` attaining exact ratio `4 / 7` on `17 ^ m + 5` colors for every
   `m ≥ 1`.
3. `InfiniteGeometricExtremizers.refutes_conjecture_8_3_width_four_infinitely_many`:
   Infinitely many width-`4` counterexamples to Conjecture 8.3 (`< 1 - exp (-1)`).
-/

@[expose] public section

namespace InfiniteGeometricExtremizers

/-- The color set (union of all lists) of a finite indexed family of finite sets. -/
def indexedColors {γ : Type} [DecidableEq γ] (A : List (Finset γ)) : Finset γ :=
  A.foldr (· ∪ ·) ∅

/-- A hitting set of a finite indexed family `A` is a subset of its color set
meeting every list in `A`. -/
def indexedHits {γ : Type} [DecidableEq γ] (A : List (Finset γ)) (T : Finset γ) : Prop :=
  T ⊆ indexedColors A ∧ ∀ L ∈ A, (T ∩ L).Nonempty

/-- An inclusion-minimal hitting set of `A`. -/
def indexedMinHit {γ : Type} [DecidableEq γ] (A : List (Finset γ)) (T : Finset γ) : Prop :=
  indexedHits A T ∧ ∀ S ⊆ T, indexedHits A S → S = T

/-- For `s ≥ 1`, the hitting-set weight `W_s(A) = ∑_{T ∈ H(A)} s^{-|T|}`. -/
noncomputable def indexedWeight {γ : Type} [DecidableEq γ] (s : ℕ) (A : List (Finset γ)) : ℝ :=
  open Classical in
  ∑ T ∈ ((indexedColors A).powerset.filter fun T => indexedMinHit A T), ((s : ℝ) ^ T.card)⁻¹

theorem exists_sharp_width_four_projective_line
    (m d : ℕ) (hm : 1 ≤ m) (hd2 : 2 ≤ d) (hd4 : d ≤ 4) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : List (Finset V)) (D : Finset V),
      Fintype.card V = 17 ^ m + 1 + d ∧
      (∀ L ∈ A, L.card = 4) ∧
      D.card = d ∧
      0 < indexedWeight 4 A ∧
      indexedWeight 4 (D :: A) / indexedWeight 4 A = (d : ℝ) / (d + 3 : ℕ) := by
  sorry

theorem exists_exact_4_7_family (m : ℕ) (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : List (Finset V)) (D : Finset V),
      Fintype.card V = 17 ^ m + 5 ∧
      (∀ L ∈ A, L.card = 4) ∧
      D.card = 4 ∧
      0 < indexedWeight 4 A ∧
      indexedWeight 4 (D :: A) / indexedWeight 4 A = (4 : ℝ) / 7 := by
  sorry

theorem refutes_conjecture_8_3_width_four_infinitely_many (m : ℕ) (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : List (Finset V)) (D : Finset V),
      Fintype.card V = 17 ^ m + 5 ∧
      (∀ L ∈ A, L.card = 4) ∧
      D.card = 4 ∧
      0 < indexedWeight 4 A ∧
      indexedWeight 4 (D :: A) < (1 - Real.exp (-1)) * indexedWeight 4 A := by
  sorry

end InfiniteGeometricExtremizers
