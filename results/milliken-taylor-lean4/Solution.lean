module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Topology.Algebra.Semigroup
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma

/-!
# Solution: Standalone Formalization of the Infinite Milliken–Taylor Theorem

Self-contained Galvin–Glazer idempotent-ultrafilter proof of the Infinite Milliken–Taylor
Theorem (Milliken 1975; Taylor 1976) on ordered finite-union `r`-tuples of finite subsets of `ℕ`.
Proves both the canonical form (`MillikenTaylor.milliken_taylor_canonical`) and the relative
block-subsequence refinement form (`MillikenTaylor.milliken_taylor`) under standard axioms only.
-/

@[expose] public section

open Filter Set

namespace MillikenTaylor

private abbrev BlockLt (A B : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x < y

/-! ### Step 1: Idempotent ultrafilter on `(Finset ℕ, ∪)` supported on arbitrarily high finite sets -/

section IdempotentUltrafilter

private structure UnionFinset where
  val : Finset ℕ

private instance : Semigroup UnionFinset where
  mul a b := ⟨a.val ∪ b.val⟩
  mul_assoc a b c := by
    change UnionFinset.mk ((a.val ∪ b.val) ∪ c.val) = UnionFinset.mk (a.val ∪ (b.val ∪ c.val))
    rw [Finset.union_assoc]

attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup

private def tailSetU (N : ℕ) : Set UnionFinset :=
  { a | a.val.Nonempty ∧ ∀ x ∈ a.val, N < x }

private lemma exists_idempotent_tail_ultrafilter :
    ∃ p : Ultrafilter (Finset ℕ),
      (∀ N : ℕ, ∀ᶠ F in (p : Filter (Finset ℕ)), F.Nonempty ∧ ∀ x ∈ F, N < x) ∧
      (∀ Q : Finset ℕ → Prop,
        (∀ᶠ F in (p : Filter (Finset ℕ)), Q F) ↔
        (∀ᶠ F in (p : Filter (Finset ℕ)), ∀ᶠ G in (p : Filter (Finset ℕ)), Q (F ∪ G))) := by
  let S : Set (Ultrafilter UnionFinset) := ⋂ N : ℕ, { U | tailSetU N ∈ U }
  have hS_ne : S.Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · intro N U hU
      filter_upwards [hU] with a ha
      exact ⟨ha.1, fun x hx => Nat.lt_of_succ_lt (ha.2 x hx)⟩
    · intro N
      refine ⟨pure ⟨{N + 1}⟩, ?_⟩
      simp [tailSetU]
    · exact (ultrafilter_isClosed_basic (tailSetU 0)).isCompact
    · intro N
      exact ultrafilter_isClosed_basic (tailSetU N)
  have hS_compact : IsCompact S :=
    (isClosed_iInter fun N => ultrafilter_isClosed_basic (tailSetU N)).isCompact
  have hS_mul : ∀ U ∈ S, ∀ V ∈ S, U * V ∈ S := by
    intro U hU V hV
    rw [Set.mem_iInter] at hU hV ⊢
    intro N
    change ∀ᶠ a in ((U * V : Ultrafilter UnionFinset) : Filter UnionFinset), a ∈ tailSetU N
    rw [Ultrafilter.eventually_mul]
    filter_upwards [hU N] with a ha
    filter_upwards [hV N] with b hb
    refine ⟨ha.1.mono Finset.subset_union_left, fun x hx => ?_⟩
    rcases Finset.mem_union.mp hx with hxa | hxb
    · exact ha.2 x hxa
    · exact hb.2 x hxb
  obtain ⟨U, hU_mem, hU_idem⟩ :=
    exists_idempotent_in_compact_subsemigroup
      (Ultrafilter.continuous_mul_left (M := UnionFinset)) S hS_ne hS_compact hS_mul
  refine ⟨U.map UnionFinset.val, ?_, ?_⟩
  · intro N
    exact Set.mem_iInter.mp hU_mem N
  · intro Q
    change (∀ᶠ a in (U : Filter UnionFinset), Q a.val) ↔
      (∀ᶠ a in (U : Filter UnionFinset), ∀ᶠ b in (U : Filter UnionFinset), Q (a.val ∪ b.val))
    conv_lhs => rw [← hU_idem]
    exact Ultrafilter.eventually_mul U U (fun a => Q a.val)

end IdempotentUltrafilter

/-! ### Step 2: Iterated ultrafilter quantifier `Large` on lists of finite sets -/

private def Large (p : Ultrafilter (Finset ℕ)) : ℕ → (List (Finset ℕ) → Prop) → Prop
  | 0, Q => Q []
  | m + 1, Q => ∀ᶠ F in (p : Filter (Finset ℕ)), Large p m (fun L => Q (F :: L))

private lemma large_exists_iff {p : Ultrafilter (Finset ℕ)} {C : Type} [Finite C]
    {m : ℕ} {Q : C → List (Finset ℕ) → Prop} :
    Large p m (fun L => ∃ c : C, Q c L) ↔ ∃ c : C, Large p m (Q c) := by
  induction m generalizing Q with
  | zero => rfl
  | succ m ih =>
    constructor
    · intro h
      have h' : ∀ᶠ F in (p : Filter (Finset ℕ)), ∃ c : C, Large p m (fun L => Q c (F :: L)) := by
        filter_upwards [h] with F hF
        exact (ih (Q := fun c L => Q c (F :: L))).mp hF
      exact (Ultrafilter.eventually_exists_iff (f := p)).mp h'
    · rintro ⟨c, hc⟩
      filter_upwards [hc] with F hF
      exact (ih (Q := fun c L => Q c (F :: L))).mpr ⟨c, hF⟩

/-! ### Step 3: Canonical Milliken–Taylor extraction -/

private def GoodClosed (p : Ultrafilter (Finset ℕ)) (r : ℕ) (P : List (Finset ℕ) → Prop)
    (U : List (Finset ℕ)) : Prop :=
  Large p (r - U.length) (fun V => P (U ++ V))

private def GoodOpen (p : Ultrafilter (Finset ℕ)) (r : ℕ) (P : List (Finset ℕ) → Prop)
    (U₀ : List (Finset ℕ)) (W : Finset ℕ) : Prop :=
  ∀ᶠ G in (p : Filter (Finset ℕ)), GoodClosed p r P (U₀ ++ [W ∪ G])

private def ValidIdx (n : ℕ) {j : ℕ} (S : Fin j → Finset ℕ) : Prop :=
  (∀ t, (S t).Nonempty) ∧
  (∀ t, ∀ k ∈ S t, k < n) ∧
  (∀ t₁ t₂, t₁ < t₂ → ∀ a ∈ S t₁, ∀ b ∈ S t₂, a < b)

private lemma validIdx_succ_cases {n j : ℕ} {S : Fin (j + 1) → Finset ℕ}
    (hS : ValidIdx (n + 1) S) :
    ValidIdx n S ∨
    (ValidIdx n (fun t : Fin j => S t.castSucc) ∧ S (Fin.last j) = {n}) ∨
    ∃ S₁ : Fin (j + 1) → Finset ℕ,
      ValidIdx n S₁ ∧
      (∀ t : Fin j, S₁ t.castSucc = S t.castSucc) ∧
      S (Fin.last j) = insert n (S₁ (Fin.last j)) := by
  have hlt_cast : ∀ (t : Fin j), ∀ k ∈ S t.castSucc, k < n := by
    intro t k hk
    rcases hS.1 (Fin.last j) with ⟨a, ha⟩
    have hka := hS.2.2 t.castSucc (Fin.last j) (Fin.castSucc_lt_last t) k hk a ha
    have ha_lt := hS.2.1 (Fin.last j) a ha
    omega
  by_cases hlast : n ∈ S (Fin.last j)
  · let Trem := (S (Fin.last j)).erase n
    by_cases hrem : Trem.Nonempty
    · right; right
      let S₁ : Fin (j + 1) → Finset ℕ := Fin.lastCases Trem (fun t => S t.castSucc)
      have hsub : ∀ t x, x ∈ S₁ t → x ∈ S t := by
        intro t x
        refine Fin.lastCases (motive := fun t => x ∈ S₁ t → x ∈ S t)
          (fun h => Finset.mem_of_mem_erase (by simpa [S₁, Trem] using h))
          (fun t' h => by simpa [S₁] using h) t
      refine ⟨S₁, ⟨?_, ?_, fun t₁ t₂ hlt a ha b hb => hS.2.2 t₁ t₂ hlt a (hsub t₁ a ha) b (hsub t₂ b hb)⟩,
        fun t => Fin.lastCases_castSucc t, ?_⟩
      · intro t
        refine Fin.lastCases (motive := fun t => (S₁ t).Nonempty) ?_ (fun t' => ?_) t
        · simpa [S₁] using hrem
        · simpa [S₁] using hS.1 t'.castSucc
      · intro t k hk
        refine Fin.lastCases (motive := fun t => k ∈ S₁ t → k < n) ?_ (fun t' hk' => ?_) t hk
        · intro hk'
          simp only [S₁, Fin.lastCases_last, Trem, Finset.mem_erase] at hk'
          have := hS.2.1 (Fin.last j) k hk'.2
          omega
        · simp only [S₁, Fin.lastCases_castSucc] at hk'
          exact hlt_cast t' k hk'
      · simp only [S₁, Fin.lastCases_last, Trem]
        exact (Finset.insert_erase hlast).symm
    · right; left
      refine ⟨⟨fun t => hS.1 t.castSucc, hlt_cast,
        fun t₁ t₂ hlt => hS.2.2 t₁.castSucc t₂.castSucc hlt⟩, ?_⟩
      have hrem_empty : Trem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrem
      simpa [Trem, hrem_empty] using (Finset.insert_erase hlast).symm
  · left
    refine ⟨hS.1, fun t k hk => ?_, hS.2.2⟩
    refine Fin.lastCases (motive := fun t => k ∈ S t → k < n)
      ?_ (fun t' hk' => hlt_cast t' k hk') t hk
    intro hk'
    have hkn := hS.2.1 (Fin.last j) k hk'
    have hne : k ≠ n := fun heq => hlast (heq ▸ hk')
    omega

private def evalIdx {j : ℕ} (b : ℕ → Finset ℕ) (S : Fin j → Finset ℕ) :
    List (Finset ℕ) :=
  List.ofFn (fun t : Fin j => (S t).biUnion b)

private lemma list_ofFn_snoc {α : Type*} {j : ℕ} (f : Fin (j + 1) → α) :
    List.ofFn f = List.ofFn (fun t : Fin j => f t.castSucc) ++ [f (Fin.last j)] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
    split_ifs with h
    · simp
    · congr 1
      ext
      simp only [Fin.val_last]
      simp only [List.length_ofFn] at hi1
      omega

private def Inv (p : Ultrafilter (Finset ℕ)) (r : ℕ) (P : List (Finset ℕ) → Prop)
    (n : ℕ) (b : ℕ → Finset ℕ) : Prop :=
  (∀ i < n, (b i).Nonempty) ∧
  (∀ i j, i < j → j < n → BlockLt (b i) (b j)) ∧
  (∀ (j : ℕ), j ≤ r → ∀ (S : Fin j → Finset ℕ), ValidIdx n S →
    GoodClosed p r P (evalIdx b S)) ∧
  (∀ (j : ℕ), j + 1 ≤ r → ∀ (S : Fin (j + 1) → Finset ℕ), ValidIdx n S →
    GoodOpen p r P
      (evalIdx b (fun t : Fin j => S t.castSucc))
      ((S (Fin.last j)).biUnion b))

private lemma biUnion_update_of_lt {n : ℕ} (b : ℕ → Finset ℕ) (F T : Finset ℕ)
    (hT : ∀ k ∈ T, k < n) :
    T.biUnion (Function.update b n F) = T.biUnion b :=
  Finset.biUnion_congr rfl fun k hk => Function.update_of_ne (Nat.ne_of_lt (hT k hk)) F b

private lemma evalIdx_update {n j : ℕ} (b : ℕ → Finset ℕ) (F : Finset ℕ)
    {S : Fin j → Finset ℕ} (hS : ∀ t, ∀ k ∈ S t, k < n) :
    evalIdx (Function.update b n F) S = evalIdx b S := by
  simp only [evalIdx]
  congr 1
  funext t
  exact biUnion_update_of_lt b F (S t) (hS t)

private lemma inv_zero {p : Ultrafilter (Finset ℕ)} {r : ℕ} {P : List (Finset ℕ) → Prop}
    (hP : Large p r P) : Inv p r P 0 (fun _ => ∅) := by
  refine ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _), ?_, ?_⟩
  · intro j _ S hS
    cases j with
    | zero => simpa [GoodClosed, evalIdx] using hP
    | succ j =>
      rcases hS.1 0 with ⟨a, ha⟩
      exact absurd (hS.2.1 0 a ha) (Nat.not_lt_zero _)
  · intro j _ S hS
    rcases hS.1 0 with ⟨a, ha⟩
    exact absurd (hS.2.1 0 a ha) (Nat.not_lt_zero _)

private lemma inv_step {p : Ultrafilter (Finset ℕ)} {r : ℕ} {P : List (Finset ℕ) → Prop}
    (hp_tail : ∀ N : ℕ, ∀ᶠ F in (p : Filter (Finset ℕ)), F.Nonempty ∧ ∀ x ∈ F, N < x)
    (hp_idem : ∀ Q : Finset ℕ → Prop,
      (∀ᶠ F in (p : Filter (Finset ℕ)), Q F) ↔
      (∀ᶠ F in (p : Filter (Finset ℕ)), ∀ᶠ G in (p : Filter (Finset ℕ)), Q (F ∪ G)))
    {n : ℕ} (b : ℕ → Finset ℕ) (hb : Inv p r P n b) :
    ∃ F : Finset ℕ, Inv p r P (n + 1) (Function.update b n F) := by
  have h1 : ∀ᶠ F in (p : Filter (Finset ℕ)), F.Nonempty ∧ ∀ i < n, BlockLt (b i) F := by
    let M : ℕ := ((Finset.range n).biUnion b).sup id
    filter_upwards [hp_tail M] with F hF
    refine ⟨hF.1, fun i hi x hx y hy => ?_⟩
    have hxM : x ≤ M := Finset.le_sup (f := id)
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hx⟩)
    exact lt_of_le_of_lt hxM (hF.2 y hy)
  have h2 : ∀ᶠ F in (p : Filter (Finset ℕ)),
      ∀ idx : Σ j : Fin r, (Fin j.val → (Finset.range n).powerset),
      let S : Fin idx.1.val → Finset ℕ := fun t => (idx.2 t).val
      ValidIdx n S →
      GoodClosed p r P (evalIdx b S ++ [F]) ∧ GoodOpen p r P (evalIdx b S) F := by
    rw [Filter.eventually_all]
    rintro ⟨⟨j, hj⟩, Ssub⟩
    let S : Fin j → Finset ℕ := fun t => (Ssub t).val
    by_cases hS : ValidIdx n S
    · have hgc : GoodClosed p r P (evalIdx b S) := hb.2.2.1 j (le_of_lt hj) S hS
      have hlen : (evalIdx b S).length = j := by simp [evalIdx]
      have hsub : r - (evalIdx b S).length = (r - (j + 1)) + 1 := by omega
      have hQ : ∀ᶠ F in (p : Filter (Finset ℕ)), GoodClosed p r P (evalIdx b S ++ [F]) := by
        unfold GoodClosed at hgc
        rw [hsub] at hgc
        filter_upwards [hgc] with F hF
        unfold GoodClosed
        have hlen' : (evalIdx b S ++ [F]).length = j + 1 := by simp [evalIdx]
        rw [hlen']
        simpa [List.append_assoc] using hF
      have hQ' : ∀ᶠ F in (p : Filter (Finset ℕ)), GoodOpen p r P (evalIdx b S) F :=
        (hp_idem (fun F => GoodClosed p r P (evalIdx b S ++ [F]))).mp hQ
      filter_upwards [hQ, hQ'] with F hF1 hF2
      exact fun _ => ⟨hF1, hF2⟩
    · exact Filter.Eventually.of_forall fun _ h => False.elim (hS h)
  have h3 : ∀ᶠ F in (p : Filter (Finset ℕ)),
      ∀ idx : Σ j : Fin r, (Fin (j.val + 1) → (Finset.range n).powerset),
      let S : Fin (idx.1.val + 1) → Finset ℕ := fun t => (idx.2 t).val
      ValidIdx n S →
      GoodClosed p r P (evalIdx b (fun t : Fin idx.1.val => S t.castSucc) ++
        [(S (Fin.last idx.1.val)).biUnion b ∪ F]) ∧
      GoodOpen p r P (evalIdx b (fun t : Fin idx.1.val => S t.castSucc))
        ((S (Fin.last idx.1.val)).biUnion b ∪ F) := by
    rw [Filter.eventually_all]
    rintro ⟨⟨j, hj⟩, Ssub⟩
    let S : Fin (j + 1) → Finset ℕ := fun t => (Ssub t).val
    by_cases hS : ValidIdx n S
    · let U₀ := evalIdx b (fun t : Fin j => S t.castSucc)
      let W := (S (Fin.last j)).biUnion b
      have hR : ∀ᶠ F in (p : Filter (Finset ℕ)), GoodClosed p r P (U₀ ++ [W ∪ F]) := hb.2.2.2 j hj S hS
      have hR' : ∀ᶠ F in (p : Filter (Finset ℕ)), GoodOpen p r P U₀ (W ∪ F) := by
        have h := (hp_idem (fun F => GoodClosed p r P (U₀ ++ [W ∪ F]))).mp hR
        filter_upwards [h] with F hF
        unfold GoodOpen
        filter_upwards [hF] with G hG
        simpa [Finset.union_assoc] using hG
      filter_upwards [hR, hR'] with F hF1 hF2
      exact fun _ => ⟨hF1, hF2⟩
    · exact Filter.Eventually.of_forall fun _ h => False.elim (hS h)
  obtain ⟨F, hF1, hF2, hF3⟩ := (h1.and (h2.and h3)).exists
  let toSub {m : ℕ} (S : Fin m → Finset ℕ) (hS : ValidIdx n S) :
      Fin m → (Finset.range n).powerset :=
    fun t => ⟨S t, Finset.mem_powerset.mpr fun k hk => Finset.mem_range.mpr (hS.2.1 t k hk)⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · simpa [Function.update_of_ne (Nat.ne_of_lt hlt)] using hb.1 i hlt
    · simpa using hF1.1
  · intro i j hij hjn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hlt | rfl
    · simpa [Function.update_of_ne (Nat.ne_of_lt (lt_trans hij hlt)),
        Function.update_of_ne (Nat.ne_of_lt hlt)] using hb.2.1 i j hij hlt
    · simpa [Function.update_of_ne (Nat.ne_of_lt hij)] using hF1.2 i hij
  · intro m hm S hS
    cases m with
    | zero =>
      have h0 := hb.2.2.1 0 (Nat.zero_le r) Fin.elim0
        ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
      simpa [evalIdx] using h0
    | succ j =>
      rcases validIdx_succ_cases hS with hlt | ⟨hS₀, hlast⟩ | ⟨S₁, hS₁, hcast, hlast⟩
      · rw [evalIdx_update b F hlt.2.1]
        exact hb.2.2.1 (j + 1) hm S hlt
      · have hspec := (hF2 ⟨⟨j, hm⟩, toSub (fun t : Fin j => S t.castSucc) hS₀⟩ hS₀).1
        rw [evalIdx, list_ofFn_snoc, hlast, Finset.singleton_biUnion, Function.update_self]
        rwa [show List.ofFn (fun t : Fin j => (S t.castSucc).biUnion (Function.update b n F)) =
          evalIdx b (fun t : Fin j => S t.castSucc) from evalIdx_update b F hS₀.2.1]
      · have hspec := (hF3 ⟨⟨j, hm⟩, toSub S₁ hS₁⟩ hS₁).1
        rw [evalIdx, list_ofFn_snoc, hlast, Finset.biUnion_insert, Function.update_self,
          biUnion_update_of_lt b F _ (hS₁.2.1 (Fin.last j)), Finset.union_comm]
        have heq : List.ofFn (fun t : Fin j => (S t.castSucc).biUnion (Function.update b n F)) =
            evalIdx b (fun t : Fin j => S₁ t.castSucc) := by
          simp only [evalIdx]; congr 1; funext t; rw [← hcast t]
          exact biUnion_update_of_lt b F _ (hS₁.2.1 t.castSucc)
        rwa [heq]
  · intro j hj S hS
    rcases validIdx_succ_cases hS with hlt | ⟨hS₀, hlast⟩ | ⟨S₁, hS₁, hcast, hlast⟩
    · rw [evalIdx_update b F (fun t => hlt.2.1 t.castSucc),
        biUnion_update_of_lt b F _ (hlt.2.1 (Fin.last j))]
      exact hb.2.2.2 j hj S hlt
    · have hspec := (hF2 ⟨⟨j, hj⟩, toSub (fun t : Fin j => S t.castSucc) hS₀⟩ hS₀).2
      rwa [evalIdx_update b F hS₀.2.1, hlast, Finset.singleton_biUnion, Function.update_self]
    · have hspec := (hF3 ⟨⟨j, hj⟩, toSub S₁ hS₁⟩ hS₁).2
      have heq : evalIdx (Function.update b n F) (fun t : Fin j => S t.castSucc) =
          evalIdx b (fun t : Fin j => S₁ t.castSucc) := by
        simp only [evalIdx]; congr 1; funext t; rw [← hcast t]
        exact biUnion_update_of_lt b F _ (hS₁.2.1 t.castSucc)
      rwa [heq, hlast, Finset.biUnion_insert, Function.update_self,
        biUnion_update_of_lt b F _ (hS₁.2.1 (Fin.last j)), Finset.union_comm]

theorem milliken_taylor_canonical (r : ℕ) (C : Type) [Fintype C]
    (χ : (Fin r → Finset ℕ) → C) :
    ∃ (B : ℕ → Finset ℕ) (c : C),
      (∀ i, (B i).Nonempty) ∧
      (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y) ∧
      (∀ (A : Fin r → Finset ℕ),
        (∀ t, ∃ S : Finset ℕ, S.Nonempty ∧ A t = S.biUnion B) →
        (∀ t₁ t₂, t₁ < t₂ → ∀ x ∈ A t₁, ∀ y ∈ A t₂, x < y) →
        χ A = c) := by
  obtain ⟨p, hp_tail, hp_idem⟩ := exists_idempotent_tail_ultrafilter
  let evalList (L : List (Finset ℕ)) : Fin r → Finset ℕ := fun i => L.getD i.val ∅
  have hcov : Large p r (fun L => ∃ c : C, χ (evalList L) = c) := by
    have hgen : ∀ (m : ℕ) (Q : List (Finset ℕ) → Prop), (∀ L, Q L) → Large p m Q := by
      intro m
      induction m with
      | zero => intro Q hQ; exact hQ []
      | succ m ih => intro Q hQ; exact Filter.Eventually.of_forall fun F => ih (fun L => Q (F :: L)) (fun L => hQ (F :: L))
    exact hgen r _ (fun L => ⟨χ (evalList L), rfl⟩)
  obtain ⟨c, hc⟩ := large_exists_iff.mp hcov
  let P : List (Finset ℕ) → Prop := fun L => χ (evalList L) = c
  let seq : ∀ n : ℕ, { b : ℕ → Finset ℕ // Inv p r P n b } := fun n =>
    Nat.rec ⟨fun _ => ∅, inv_zero hc⟩
      (fun m prev =>
        let hstep := inv_step hp_tail hp_idem prev.val prev.property
        ⟨Function.update prev.val m hstep.choose, hstep.choose_spec⟩) n
  let B' : ℕ → Finset ℕ := fun k => (seq (k + 1)).val k
  have hseq_eq : ∀ (n k : ℕ), k < n → (seq n).val k = B' k := by
    intro n
    induction n with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
    | succ m ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · simp only [seq, Function.update_of_ne (Nat.ne_of_lt hlt)]
        exact ih k hlt
      · rfl
  have hB'_ne : ∀ i, (B' i).Nonempty := fun i => (seq (i + 1)).property.1 i (Nat.lt_succ_self i)
  have hB'_ord : ∀ i j, i < j → BlockLt (B' i) (B' j) := by
    intro i j hij
    have hord := (seq (j + 1)).property.2.1 i j hij (Nat.lt_succ_self j)
    rwa [hseq_eq (j + 1) i (Nat.lt_trans hij (Nat.lt_succ_self j)),
      hseq_eq (j + 1) j (Nat.lt_succ_self j)] at hord
  refine ⟨B', c, hB'_ne, hB'_ord, ?_⟩
  intro A hA_union hA_ord
  choose S hS_ne hS_eq using hA_union
  have hS_ord : ∀ t₁ t₂ : Fin r, t₁ < t₂ → ∀ u ∈ S t₁, ∀ v ∈ S t₂, u < v := by
    intro t₁ t₂ hlt u hu v hv
    by_contra hnot
    rcases lt_or_eq_of_le (Nat.le_of_not_lt hnot) with hvu | heq_vu
    · obtain ⟨x, hx⟩ := hB'_ne u
      obtain ⟨y, hy⟩ := hB'_ne v
      have hxA : x ∈ A t₁ := by rw [hS_eq t₁]; exact Finset.mem_biUnion.mpr ⟨u, hu, hx⟩
      have hyA : y ∈ A t₂ := by rw [hS_eq t₂]; exact Finset.mem_biUnion.mpr ⟨v, hv, hy⟩
      exact lt_asymm (hA_ord t₁ t₂ hlt x hxA y hyA) (hB'_ord v u hvu y hy x hx)
    · subst heq_vu
      obtain ⟨x, hx⟩ := hB'_ne v
      have hxA1 : x ∈ A t₁ := by rw [hS_eq t₁]; exact Finset.mem_biUnion.mpr ⟨v, hu, hx⟩
      have hxA2 : x ∈ A t₂ := by rw [hS_eq t₂]; exact Finset.mem_biUnion.mpr ⟨v, hv, hx⟩
      exact lt_irrefl x (hA_ord t₁ t₂ hlt x hxA1 x hxA2)
  let N : ℕ := (Finset.univ.biUnion S).sup id + 1
  have hltN : ∀ t : Fin r, ∀ u ∈ S t, u < N := by
    intro t u hu
    have hle : u ≤ (Finset.univ.biUnion S).sup id :=
      Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hu⟩)
    omega
  have hgc : GoodClosed p r P (evalIdx (seq N).val S) :=
    (seq N).property.2.2.1 r le_rfl S ⟨hS_ne, hltN, hS_ord⟩
  have heval_eq : evalIdx (seq N).val S = List.ofFn A := by
    simp only [evalIdx]; congr 1; funext t
    rw [hS_eq t]
    exact Finset.biUnion_congr rfl fun u hu => hseq_eq N u (hltN t u hu)
  rw [heval_eq] at hgc
  unfold GoodClosed at hgc
  simp only [List.length_ofFn, Nat.sub_self, Large, List.append_nil] at hgc
  have hevalList : evalList (List.ofFn A) = A := by
    ext i
    simp [evalList]
  simpa [P, hevalList] using hgc

/-! ### Step 4: Public theorem `milliken_taylor` (relative block-subsequence form) -/

theorem milliken_taylor (r : ℕ) (hr : 1 ≤ r) (C : Type) [Fintype C]
    (B : ℕ → Finset ℕ)
    (hB_ne : ∀ i, (B i).Nonempty)
    (hB_ord : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y)
    (χ : (Fin r → Finset ℕ) → C) :
    ∃ (B' : ℕ → Finset ℕ) (c : C),
      (∀ i, (B' i).Nonempty) ∧
      (∀ i j, i < j → ∀ x ∈ B' i, ∀ y ∈ B' j, x < y) ∧
      (∀ i, ∃ S : Finset ℕ, S.Nonempty ∧ B' i = S.biUnion B) ∧
      (∀ (A : Fin r → Finset ℕ),
        (∀ t, ∃ S : Finset ℕ, S.Nonempty ∧ A t = S.biUnion B') →
        (∀ t₁ t₂, t₁ < t₂ → ∀ x ∈ A t₁, ∀ y ∈ A t₂, x < y) →
        χ A = c) := by
  let _ := hr
  let χ₀ : (Fin r → Finset ℕ) → C := fun T => χ (fun t => (T t).biUnion B)
  obtain ⟨S', c, hS'_ne, hS'_ord, hS'_mono⟩ := milliken_taylor_canonical r C χ₀
  let B' : ℕ → Finset ℕ := fun i => (S' i).biUnion B
  refine ⟨B', c, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨u, hu⟩ := hS'_ne i
    obtain ⟨x, hx⟩ := hB_ne u
    exact ⟨x, Finset.mem_biUnion.mpr ⟨u, hu, hx⟩⟩
  · intro i j hij x hx y hy
    rcases Finset.mem_biUnion.mp hx with ⟨u, hu, hxu⟩
    rcases Finset.mem_biUnion.mp hy with ⟨v, hv, hyv⟩
    exact hB_ord u v (hS'_ord i j hij u hu v hv) x hxu y hyv
  · intro i
    exact ⟨S' i, hS'_ne i, rfl⟩
  · intro A hA_union hA_ord
    choose U hU_ne hU_eq using hA_union
    let T : Fin r → Finset ℕ := fun t => (U t).biUnion S'
    have hTB : (fun t => (T t).biUnion B) = A := by
      ext t x
      rw [hU_eq t]
      simp [T, B', Finset.mem_biUnion]
      tauto
    have hT_union : ∀ t, ∃ V : Finset ℕ, V.Nonempty ∧ T t = V.biUnion S' :=
      fun t => ⟨U t, hU_ne t, rfl⟩
    have hT_ord : ∀ t₁ t₂, t₁ < t₂ → BlockLt (T t₁) (T t₂) := by
      intro t₁ t₂ hlt u hu v hv
      by_contra hnot
      rcases lt_or_eq_of_le (Nat.le_of_not_lt hnot) with hvu | heq_vu
      · obtain ⟨x, hx⟩ := hB_ne u
        obtain ⟨y, hy⟩ := hB_ne v
        have hxA : x ∈ A t₁ := by
          rw [← hTB]
          exact Finset.mem_biUnion.mpr ⟨u, hu, hx⟩
        have hyA : y ∈ A t₂ := by
          rw [← hTB]
          exact Finset.mem_biUnion.mpr ⟨v, hv, hy⟩
        exact lt_asymm (hA_ord t₁ t₂ hlt x hxA y hyA) (hB_ord v u hvu y hy x hx)
      · subst heq_vu
        obtain ⟨x, hx⟩ := hB_ne v
        have hxA1 : x ∈ A t₁ := by
          rw [← hTB]
          exact Finset.mem_biUnion.mpr ⟨v, hu, hx⟩
        have hxA2 : x ∈ A t₂ := by
          rw [← hTB]
          exact Finset.mem_biUnion.mpr ⟨v, hv, hx⟩
        exact lt_irrefl x (hA_ord t₁ t₂ hlt x hxA1 x hxA2)
    have hmono := hS'_mono T hT_union hT_ord
    simpa [χ₀, hTB] using hmono


end MillikenTaylor
