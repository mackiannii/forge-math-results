module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic

/-!
# Challenge: Extremizer Rigidity, Minimum-Palette Steiner Partition, and Prime Obstruction

Formal specification of the hitting-set weight functional `W_s(A)` and the adjoining-one-list
lower bound from Allagan, Bobga, Pereyra, Ngwane, and Gao,
*Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs* (arXiv:2612.00371v1),
together with the unconditional equality rigidity and minimum-palette classification theorems
(Mack Ianni, 2026).

Main claimed results in `namespace ExtremizerRigidity`:
1. `branching_tree_extension_bound`: Theorem 2.2 eq. (4) of Allagan et al.
2. `lemma79_lower_bound`: Unconditional charging proof of Allagan et al. Lemma 7.9 (`1 ≤ d ≤ s`).
3. `equality_iff_local_exchange` & `equality_implies_card_balance`: Exact instance-wise IFF
   characterization of equality in Lemma 7.9 for `2 ≤ d ≤ s`, forcing `d * b_k = (s - 1) * h_k`
   for every cardinality `k`.
4. `minimum_palette_lower_bound`: Every equality extremizer (`2 ≤ d ≤ s`) satisfies
   `(colorSet A \ D).card ≥ s + d - 2`.
5. `minimum_palette_iff_steiner_partition`: On an exterior palette `E` of size `s + d - 2`,
   equality is attainable if and only if `d = s` and `E.powersetCard (s - 1)` admits a partition
   into `s` Steiner systems `S(s - 2, s - 1, 2s - 2)`.
6. `steiner_minimum_palette_forces_prime`, `composite_palette_strict_lower_bound`, and
   `equality_palette_ge_7_at_4_4`: Existence of `S(s - 2, s - 1, 2s - 2)` forces `Nat.Prime s`,
   hence composite `s` (in particular `s = d = 4`) requires `|E| ≥ 2s - 1` (`|E| ≥ 7` at `(4, 4)`).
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
when adjoining a `d`-element list `D` (`2 ≤ d ≤ s`) to an `s`-uniform family `A`:
1. Every minimal hitting set meeting `D` meets `D` in a singleton.
2. For every avoiding `Q` and `c ∈ D`, there is a unique pivot `x ∈ Q` with
   `insert c (Q.erase x) ∈ H(A)`, `Q.erase x` misses a unique list `P ∈ A` satisfying
   `P ∩ D = {c}`, and the only members of `H(A)` inside `insert c Q` are `Q` and `insert c (Q.erase x)`.
3. For every hitting `T = insert c C` (`c ∈ D`, `Disjoint C D`), `C` misses a unique
   list `P ∈ A` with `P ∩ D = {c}`, and the avoiding minimal hitting sets containing `C`
   are exactly `{insert y C | y ∈ P.erase c}`. -/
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

/-- A Steiner system `S(t, k, E)` on a finite ground set `E`: every block `B ∈ ℬ`
is a `k`-subset of `E`, and every `t`-subset of `E` lies in a unique block of `ℬ`. -/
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

open Classical in
/-- Branching-tree extension bound (Allagan et al., Theorem 2.2 eq. (4)):
the total weight of minimal hitting sets containing `C ⊆ colorSet A` is at most `s^{-|C|}`. -/
theorem branching_tree_extension_bound {α : Type} [DecidableEq α]
    (s : ℕ) (hs : 1 ≤ s) (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s)
    (C : Finset α) (hC : C ⊆ colorSet A) :
    ∑ M ∈ (minimalHittingSets A).filter (fun M => C ⊆ M), ((s : ℝ) ^ M.card)⁻¹ ≤
      ((s : ℝ) ^ C.card)⁻¹ := by
  sorry

/-- Allagan et al. Lemma 7.9 (unconditional charging lower bound):
for any `s`-uniform family `A` and `d`-element list `D` (`1 ≤ d ≤ s`),
`W_s(insert D A) ≥ (d / (s + d - 1)) * W_s(A)`. -/
theorem lemma79_lower_bound {α : Type} [DecidableEq α]
    (s d : ℕ) (hd : 1 ≤ d) (hds : d ≤ s)
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s)
    (D : Finset α) (hD : D.card = d) :
    ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) * weight s A ≤ weight s (insert D A) := by
  sorry

/-- Theorem 1: Instance-wise IFF characterization of equality in Lemma 7.9 for `2 ≤ d ≤ s`. -/
theorem equality_iff_local_exchange {α : Type} [DecidableEq α]
    (s d : ℕ) (hd : 2 ≤ d) (hds : d ≤ s)
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s)
    (D : Finset α) (hD : D.card = d) (hpos : 0 < weight s A) :
    weight s (insert D A) = ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) * weight s A ↔
      LocalExchangeProperty A D := by
  sorry

/-- Cardinality-level balance under equality in Lemma 7.9:
`d * b_k = (s - 1) * h_k` for every cardinality `k`. -/
theorem equality_implies_card_balance {α : Type} [DecidableEq α]
    (s d : ℕ) (hd : 2 ≤ d) (hds : d ≤ s)
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s)
    (D : Finset α) (hD : D.card = d) (hpos : 0 < weight s A)
    (heq : weight s (insert D A) = ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) * weight s A) :
    ∀ k : ℕ, d * avoidingCount A D k = (s - 1) * hittingCount A D k := by
  sorry

/-- Theorem 2: Under exact equality in Lemma 7.9 (`2 ≤ d ≤ s`), the exterior palette
`E = colorSet A \ D` has at least `s + d - 2` colors (with no uniformity or self-duality
assumed on `H(A)`). -/
theorem minimum_palette_lower_bound {α : Type} [DecidableEq α]
    (s d : ℕ) (hd : 2 ≤ d) (hds : d ≤ s)
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s)
    (D : Finset α) (hD : D.card = d) (hpos : 0 < weight s A)
    (heq : weight s (insert D A) = ((d : ℝ) / ((s + d - 1 : ℕ) : ℝ)) * weight s A) :
    s + d - 2 ≤ (colorSet A \ D).card := by
  sorry

/-- Theorem 3: On an exterior palette `E` of size `s + d - 2` (`2 ≤ d ≤ s`),
exact equality in Lemma 7.9 is attainable if and only if `d = s` and `E.powersetCard (s - 1)`
admits a partition into `s` Steiner systems `S(s - 2, s - 1, 2s - 2)`. -/
theorem minimum_palette_iff_steiner_partition {α : Type} [DecidableEq α]
    (s d : ℕ) (hd : 2 ≤ d) (hds : d ≤ s)
    (E : Finset α) (hE : E.card = s + d - 2) :
    AttainsEqualityOnPalette E s d ↔ d = s ∧ HasSteinerPartition E s := by
  sorry

/-- Theorem 4: Existence of a Steiner system `S(s - 2, s - 1, 2s - 2)` (`s ≥ 2`)
forces `s` to be prime. -/
theorem steiner_minimum_palette_forces_prime {α : Type} [DecidableEq α]
    (s : ℕ) (hs : 2 ≤ s) (E : Finset α) (hE : E.card = 2 * s - 2)
    (ℬ : Finset (Finset α)) (hℬ : IsSteinerSystem (s - 2) (s - 1) E ℬ) :
    Nat.Prime s := by
  sorry

/-- Corollary: For every composite `s` (`2 ≤ s`, `¬ Nat.Prime s`), any equality extremizer
with `d = s` requires exterior palette `|E| ≥ 2s - 1`. -/
theorem composite_palette_strict_lower_bound {α : Type} [DecidableEq α]
    (s : ℕ) (hs : 2 ≤ s) (hcomp : ¬ Nat.Prime s)
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s)
    (D : Finset α) (hD : D.card = s) (hpos : 0 < weight s A)
    (heq : weight s (insert D A) = ((s : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) * weight s A) :
    2 * s - 1 ≤ (colorSet A \ D).card := by
  sorry

/-- Concrete corollary at `s = d = 4`: every equality extremizer requires `|E| ≥ 7`. -/
theorem equality_palette_ge_7_at_4_4 {α : Type} [DecidableEq α]
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = 4)
    (D : Finset α) (hD : D.card = 4) (hpos : 0 < weight 4 A)
    (heq : weight 4 (insert D A) = ((4 : ℝ) / (7 : ℝ)) * weight 4 A) :
    7 ≤ (colorSet A \ D).card := by
  sorry

end ExtremizerRigidity
