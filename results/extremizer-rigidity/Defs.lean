module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic

/-!
# Shared Definitions for Extremizer Rigidity

Exact verbatim definitions matching `Challenge.lean` for modular proof development under
`warningAsError = true` and `autoImplicit = false`.
-/

@[expose] public section

namespace ExtremizerRigidity

/-- The color set (union of all lists) of a finite family of finite lists. -/
def colorSet {α : Type} [DecidableEq α] (A : Finset (Finset α)) : Finset α :=
  A.biUnion id

/-- A hitting set of a finite family `A` is a subset of its color set
meeting every list in `A`. -/
def IsHittingSet {α : Type} [DecidableEq α] (A : Finset (Finset α)) (T : Finset α) : Prop :=
  T ⊆ colorSet A ∧ ∀ L ∈ A, (T ∩ L).Nonempty

/-- An inclusion-minimal hitting set of `A`. -/
def IsMinimalHittingSet {α : Type} [DecidableEq α] (A : Finset (Finset α)) (T : Finset α) : Prop :=
  IsHittingSet A T ∧ ∀ S : Finset α, S ⊆ T → IsHittingSet A S → S = T

/-- The family `H(A)` of all inclusion-minimal hitting sets of `A`. -/
noncomputable def minimalHittingSets {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) : Finset (Finset α) :=
  let P := (colorSet A).powerset
  let h := IsMinimalHittingSet A
  open Classical in
  P.filter h

/-- For `s ≥ 1`, the hitting-set weight `W_s(A) = ∑_{T ∈ H(A)} s^{-|T|}`. -/
noncomputable def weight {α : Type} [DecidableEq α] (s : ℕ) (A : Finset (Finset α)) : ℝ :=
  ∑ T ∈ minimalHittingSets A, ((s : ℝ) ^ T.card)⁻¹

open Classical in
/-- Number of `D`-avoiding minimal hitting sets of `A` of cardinality `k`. -/
noncomputable def avoidingCount {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) (k : ℕ) : ℕ :=
  ((minimalHittingSets A).filter (fun Q => Disjoint Q D ∧ Q.card = k)).card

open Classical in
/-- Number of `D`-meeting minimal hitting sets of `A` of cardinality `k`. -/
noncomputable def hittingCount {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) (k : ℕ) : ℕ :=
  ((minimalHittingSets A).filter (fun T => (T ∩ D).Nonempty ∧ T.card = k)).card

open Classical in
/-- The local-exchange characterization of exact equality in Allagan et al. Lemma 7.9
when adjoining a `d`-element list `D` (`2 ≤ d ≤ s`) to an `s`-uniform family `A`. -/
def LocalExchangeProperty {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) : Prop :=
  (∀ T ∈ minimalHittingSets A, (T ∩ D).Nonempty → (T ∩ D).card = 1) ∧
  (∀ Q ∈ minimalHittingSets A, Disjoint Q D → ∀ c ∈ D,
    (∃! x, x ∈ Q ∧ insert c (Q.erase x) ∈ minimalHittingSets A) ∧
    (∀ x ∈ Q, insert c (Q.erase x) ∈ minimalHittingSets A →
      (∃! P, P ∈ A ∧ Disjoint (Q.erase x) P) ∧
      (∀ P ∈ A, Disjoint (Q.erase x) P → P ∩ D = {c}) ∧
      (∀ M ∈ minimalHittingSets A, M ⊆ insert c Q → M = Q ∨ M = insert c (Q.erase x)))) ∧
  (∀ T ∈ minimalHittingSets A, (T ∩ D).Nonempty →
    ∃ C c P,
      T = insert c C ∧ c ∈ D ∧ Disjoint C D ∧
      P ∈ A ∧ Disjoint C P ∧ P ∩ D = {c} ∧
      (∀ L ∈ A, Disjoint C L → L = P) ∧
      (minimalHittingSets A).filter (fun Q => Disjoint Q D ∧ C ⊆ Q) =
        (P.erase c).image (fun y => insert y C))

/-- A Steiner system `S(t, k, E)` on a finite ground set `E`. -/
def IsSteinerSystem {α : Type} [DecidableEq α]
    (t k : ℕ) (E : Finset α) (ℬ : Finset (Finset α)) : Prop :=
  (∀ B ∈ ℬ, B ⊆ E ∧ B.card = k) ∧
  (∀ T ⊆ E, T.card = t → ∃! B, B ∈ ℬ ∧ T ⊆ B)

/-- A partition of `E.powersetCard (s - 1)` into `s` Steiner systems `S(s - 2, s - 1, |E|)`. -/
def HasSteinerPartition {α : Type} [DecidableEq α]
    (E : Finset α) (s : ℕ) : Prop :=
  ∃ ℬ : Fin s → Finset (Finset α),
    (∀ i, IsSteinerSystem (s - 2) (s - 1) E (ℬ i)) ∧
    (∀ i j, i ≠ j → Disjoint (ℬ i) (ℬ j)) ∧
    Finset.univ.biUnion ℬ = E.powersetCard (s - 1)

/-- Exact equality in Allagan et al. Lemma 7.9 is attainable on exterior palette `E`
with parameters `(s, d)`. -/
def AttainsEqualityOnPalette {α : Type} [DecidableEq α]
    (E : Finset α) (s d : ℕ) : Prop :=
  ∃ (β : Type) (_ : DecidableEq β) (ι : α ↪ β)
    (A : Finset (Finset β)) (D : Finset β),
    (∀ L ∈ A, L.card = s) ∧
    D.card = d ∧
    colorSet A \ D = E.map ι ∧
    0 < weight s A ∧
    weight s (insert D A) = ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) * weight s A

end ExtremizerRigidity
