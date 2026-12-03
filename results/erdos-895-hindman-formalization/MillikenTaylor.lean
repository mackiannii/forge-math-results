module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

open Filter Set

namespace Erdos895Proof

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
  have hS_mul : ∀ᵉ (U ∈ S) (V ∈ S), U * V ∈ S := by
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

private def ValidIdx {n j : ℕ} (S : Fin j → Finset (Fin n)) : Prop :=
  (∀ t, (S t).Nonempty) ∧
  (∀ t₁ t₂, t₁ < t₂ → ∀ a ∈ S t₁, ∀ b ∈ S t₂, a < b)

private def evalIdx {n j : ℕ} (b : Fin n → Finset ℕ) (S : Fin j → Finset (Fin n)) :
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
    (n : ℕ) (b : Fin n → Finset ℕ) : Prop :=
  (∀ i : Fin n, (b i).Nonempty) ∧
  (∀ i j : Fin n, i < j → BlockLt (b i) (b j)) ∧
  (∀ (j : ℕ), j ≤ r → ∀ (S : Fin j → Finset (Fin n)), ValidIdx S →
    GoodClosed p r P (evalIdx b S)) ∧
  (∀ (j : ℕ), j + 1 ≤ r → ∀ (S : Fin (j + 1) → Finset (Fin n)), ValidIdx S →
    GoodOpen p r P
      (List.ofFn (fun t : Fin j => (S t.castSucc).biUnion b))
      ((S (Fin.last j)).biUnion b))

private def restrictFin {n : ℕ} (T : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun a : Fin n => a.castSucc ∈ T)

private lemma mem_restrictFin {n : ℕ} {T : Finset (Fin (n + 1))} {a : Fin n} :
    a ∈ restrictFin T ↔ a.castSucc ∈ T := by
  simp [restrictFin]

private lemma restrictFin_nonempty {n : ℕ} {T : Finset (Fin (n + 1))}
    (hT : T.Nonempty) (hlast : Fin.last n ∉ T) : (restrictFin T).Nonempty := by
  rcases hT with ⟨c, hc⟩
  refine Fin.lastCases ?_ (fun a ha => ⟨a, mem_restrictFin.mpr ha⟩) c hc
  intro hmem
  exact False.elim (hlast hmem)

private lemma restrictFin_biUnion {n : ℕ} (b : Fin n → Finset ℕ) (F : Finset ℕ)
    {T : Finset (Fin (n + 1))} (hlast : Fin.last n ∉ T) :
    (restrictFin T).biUnion b = T.biUnion (Fin.snoc b F) := by
  ext x
  simp only [Finset.mem_biUnion, mem_restrictFin]
  constructor
  · rintro ⟨a, ha, hxa⟩
    refine ⟨a.castSucc, ha, ?_⟩
    simpa [Fin.snoc_castSucc] using hxa
  · rintro ⟨c, hc, hxc⟩
    refine Fin.lastCases ?_ (fun a ha hxa => ⟨a, ha, by simpa [Fin.snoc_castSucc] using hxa⟩) c hc hxc
    intro hmem _
    exact False.elim (hlast hmem)

private lemma inv_zero {p : Ultrafilter (Finset ℕ)} {r : ℕ} {P : List (Finset ℕ) → Prop}
    (hP : Large p r P) : Inv p r P 0 Fin.elim0 := by
  refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩
  · intro j _ S hS
    cases j with
    | zero =>
      simp only [GoodClosed, evalIdx, List.ofFn_zero, List.length_nil, Nat.sub_zero, List.nil_append]
      exact hP
    | succ j =>
      rcases hS.1 0 with ⟨a, _⟩
      exact Fin.elim0 a
  · intro j _ S hS
    rcases hS.1 0 with ⟨a, _⟩
    exact Fin.elim0 a

private lemma inv_step {p : Ultrafilter (Finset ℕ)} {r : ℕ} {P : List (Finset ℕ) → Prop}
    (hp_tail : ∀ N : ℕ, ∀ᶠ F in (p : Filter (Finset ℕ)), F.Nonempty ∧ ∀ x ∈ F, N < x)
    (hp_idem : ∀ Q : Finset ℕ → Prop,
      (∀ᶠ F in (p : Filter (Finset ℕ)), Q F) ↔
      (∀ᶠ F in (p : Filter (Finset ℕ)), ∀ᶠ G in (p : Filter (Finset ℕ)), Q (F ∪ G)))
    {n : ℕ} (b : Fin n → Finset ℕ) (hb : Inv p r P n b) :
    ∃ F : Finset ℕ, Inv p r P (n + 1) (Fin.snoc b F) := by
  have h1 : ∀ᶠ F in (p : Filter (Finset ℕ)), F.Nonempty ∧ ∀ i : Fin n, BlockLt (b i) F := by
    let M : ℕ := (Finset.univ.biUnion b).sup id
    filter_upwards [hp_tail M] with F hF
    refine ⟨hF.1, fun i x hx y hy => ?_⟩
    have hxM : x ≤ M := Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    exact lt_of_le_of_lt hxM (hF.2 y hy)
  have h2 : ∀ᶠ F in (p : Filter (Finset ℕ)), ∀ idx : Σ j : Fin r, (Fin j.val → Finset (Fin n)),
      ValidIdx idx.2 →
      GoodClosed p r P (evalIdx b idx.2 ++ [F]) ∧ GoodOpen p r P (evalIdx b idx.2) F := by
    rw [Filter.eventually_all]
    rintro ⟨⟨j, hj⟩, S⟩
    by_cases hS : ValidIdx S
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
      filter_upwards [hQ, hQ'] with F hF1 hF2 _
      exact ⟨hF1, hF2⟩
    · exact Filter.Eventually.of_forall fun _ h => False.elim (hS h)
  have h3 : ∀ᶠ F in (p : Filter (Finset ℕ)), ∀ idx : Σ j : Fin r, (Fin (j.val + 1) → Finset (Fin n)),
      ValidIdx idx.2 →
      GoodClosed p r P
        (List.ofFn (fun t : Fin idx.1.val => (idx.2 t.castSucc).biUnion b) ++
          [(idx.2 (Fin.last idx.1.val)).biUnion b ∪ F]) ∧
      GoodOpen p r P
        (List.ofFn (fun t : Fin idx.1.val => (idx.2 t.castSucc).biUnion b))
        ((idx.2 (Fin.last idx.1.val)).biUnion b ∪ F) := by
    rw [Filter.eventually_all]
    rintro ⟨⟨j, hj⟩, S⟩
    by_cases hS : ValidIdx S
    · let U₀ := List.ofFn (fun t : Fin j => (S t.castSucc).biUnion b)
      let W := (S (Fin.last j)).biUnion b
      have hR : ∀ᶠ F in (p : Filter (Finset ℕ)), GoodClosed p r P (U₀ ++ [W ∪ F]) := hb.2.2.2 j hj S hS
      have hR' : ∀ᶠ F in (p : Filter (Finset ℕ)), GoodOpen p r P U₀ (W ∪ F) := by
        have h := (hp_idem (fun F => GoodClosed p r P (U₀ ++ [W ∪ F]))).mp hR
        filter_upwards [h] with F hF
        unfold GoodOpen
        filter_upwards [hF] with G hG
        simpa [Finset.union_assoc] using hG
      filter_upwards [hR, hR'] with F hF1 hF2 _
      exact ⟨hF1, hF2⟩
    · exact Filter.Eventually.of_forall fun _ h => False.elim (hS h)
  obtain ⟨F, hF1, hF2, hF3⟩ := (h1.and (h2.and h3)).exists
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simpa [Fin.snoc_last] using hF1.1
    · simpa [Fin.snoc_castSucc] using hb.1 a
  · intro i j hij
    refine Fin.lastCases ?_ (fun j' => ?_) j hij
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hlt; exact False.elim (lt_irrefl _ hlt)
      · intro _
        simpa [Fin.snoc_last, Fin.snoc_castSucc] using hF1.2 i'
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hlt
        exact False.elim (Nat.not_lt.mpr (Nat.le_of_lt j'.isLt) hlt)
      · intro hlt
        simpa [Fin.snoc_castSucc] using hb.2.1 i' j' hlt
  · intro m hm S hS
    cases m with
    | zero =>
      have h0 := hb.2.2.1 0 (Nat.zero_le r) Fin.elim0 ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
      simpa [evalIdx] using h0
    | succ j =>
      have hj : j < r := hm
      have hnot_last : ∀ t : Fin j, Fin.last n ∉ S t.castSucc := by
        intro t hmem
        rcases hS.1 (Fin.last j) with ⟨a, ha⟩
        have hlt := hS.2 t.castSucc (Fin.last j) (Fin.castSucc_lt_last t) (Fin.last n) hmem a ha
        exact Nat.not_lt.mpr (Nat.le_of_lt_succ a.isLt) hlt
      by_cases hlast : Fin.last n ∈ S (Fin.last j)
      · let Trem := (S (Fin.last j)).erase (Fin.last n)
        by_cases hrem : Trem.Nonempty
        · have hnot_rem : Fin.last n ∉ Trem := Finset.notMem_erase _ _
          let S₁ : Fin (j + 1) → Finset (Fin n) :=
            Fin.lastCases (restrictFin Trem) (fun t => restrictFin (S t.castSucc))
          have hS₁ : ValidIdx S₁ := by
            refine ⟨?_, ?_⟩
            · intro t
              refine Fin.lastCases ?_ (fun t' => ?_) t
              · simpa [S₁] using restrictFin_nonempty hrem hnot_rem
              · simpa [S₁] using restrictFin_nonempty (hS.1 t'.castSucc) (hnot_last t')
            · intro t₁ t₂ hlt a ha b' hb'
              refine Fin.lastCases ?_ (fun t₂' => ?_) t₂ hlt hb'
              · refine Fin.lastCases ?_ (fun t₁' => ?_) t₁ ha
                · intro _ hlt _; exact False.elim (lt_irrefl _ hlt)
                · intro ha' _ hb''
                  simp only [S₁, Fin.lastCases_castSucc, Fin.lastCases_last, mem_restrictFin] at ha' hb''
                  exact hS.2 t₁'.castSucc (Fin.last j) (Fin.castSucc_lt_last t₁')
                    a.castSucc ha' b'.castSucc (Finset.mem_of_mem_erase hb'')
              · refine Fin.lastCases ?_ (fun t₁' => ?_) t₁ ha
                · intro _ hlt _; exact False.elim (Nat.not_lt.mpr (Nat.le_of_lt t₂'.isLt) hlt)
                · intro ha' hlt hb''
                  simp only [S₁, Fin.lastCases_castSucc, mem_restrictFin] at ha' hb''
                  exact hS.2 t₁'.castSucc t₂'.castSucc hlt a.castSucc ha' b'.castSucc hb''
          have hspec := (hF3 ⟨⟨j, hj⟩, S₁⟩ hS₁).1
          have heq : evalIdx (Fin.snoc b F) S =
              List.ofFn (fun t : Fin j => (S₁ t.castSucc).biUnion b) ++
                [(S₁ (Fin.last j)).biUnion b ∪ F] := by
            rw [evalIdx, list_ofFn_snoc]
            congr 1
            · congr 1
              funext t
              simp only [S₁, Fin.lastCases_castSucc]
              exact (restrictFin_biUnion b F (hnot_last t)).symm
            · congr 1
              simp only [S₁, Fin.lastCases_last]
              rw [restrictFin_biUnion b F hnot_rem]
              have hT : S (Fin.last j) = insert (Fin.last n) Trem := (Finset.insert_erase hlast).symm
              rw [hT, Finset.biUnion_insert, Fin.snoc_last, Finset.union_comm]
          rw [heq]
          exact hspec
        · have hrem_empty : Trem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrem
          have hT_eq : S (Fin.last j) = {Fin.last n} := by
            have := (Finset.insert_erase hlast).symm
            simpa [Trem, hrem_empty] using this
          let S₀ : Fin j → Finset (Fin n) := fun t => restrictFin (S t.castSucc)
          have hS₀ : ValidIdx S₀ := by
            refine ⟨fun t => restrictFin_nonempty (hS.1 t.castSucc) (hnot_last t), ?_⟩
            intro t₁ t₂ hlt a ha b' hb'
            rw [mem_restrictFin] at ha hb'
            exact hS.2 t₁.castSucc t₂.castSucc hlt a.castSucc ha b'.castSucc hb'
          have hspec := (hF2 ⟨⟨j, hj⟩, S₀⟩ hS₀).1
          have heq : evalIdx (Fin.snoc b F) S = evalIdx b S₀ ++ [F] := by
            rw [evalIdx, list_ofFn_snoc]
            congr 1
            · unfold evalIdx
              congr 1
              funext t
              exact (restrictFin_biUnion b F (hnot_last t)).symm
            · congr 1
              rw [hT_eq, Finset.singleton_biUnion, Fin.snoc_last]
          rw [heq]
          exact hspec
      · have hnot_all : ∀ t : Fin (j + 1), Fin.last n ∉ S t := by
          intro t
          refine Fin.lastCases hlast hnot_last t
        let S' : Fin (j + 1) → Finset (Fin n) := fun t => restrictFin (S t)
        have hS' : ValidIdx S' := by
          refine ⟨fun t => restrictFin_nonempty (hS.1 t) (hnot_all t), ?_⟩
          intro t₁ t₂ hlt a ha b' hb'
          rw [mem_restrictFin] at ha hb'
          exact hS.2 t₁ t₂ hlt a.castSucc ha b'.castSucc hb'
        have heq : evalIdx (Fin.snoc b F) S = evalIdx b S' := by
          unfold evalIdx
          congr 1
          funext t
          exact (restrictFin_biUnion b F (hnot_all t)).symm
        rw [heq]
        exact hb.2.2.1 (j + 1) hm S' hS'
  · intro j hj S hS
    have hnot_last : ∀ t : Fin j, Fin.last n ∉ S t.castSucc := by
      intro t hmem
      rcases hS.1 (Fin.last j) with ⟨a, ha⟩
      have hlt := hS.2 t.castSucc (Fin.last j) (Fin.castSucc_lt_last t) (Fin.last n) hmem a ha
      exact Nat.not_lt.mpr (Nat.le_of_lt_succ a.isLt) hlt
    by_cases hlast : Fin.last n ∈ S (Fin.last j)
    · let Trem := (S (Fin.last j)).erase (Fin.last n)
      by_cases hrem : Trem.Nonempty
      · have hnot_rem : Fin.last n ∉ Trem := Finset.notMem_erase _ _
        let S₁ : Fin (j + 1) → Finset (Fin n) :=
          Fin.lastCases (restrictFin Trem) (fun t => restrictFin (S t.castSucc))
        have hS₁ : ValidIdx S₁ := by
          refine ⟨?_, ?_⟩
          · intro t
            refine Fin.lastCases ?_ (fun t' => ?_) t
            · simpa [S₁] using restrictFin_nonempty hrem hnot_rem
            · simpa [S₁] using restrictFin_nonempty (hS.1 t'.castSucc) (hnot_last t')
          · intro t₁ t₂ hlt a ha b' hb'
            refine Fin.lastCases ?_ (fun t₂' => ?_) t₂ hlt hb'
            · refine Fin.lastCases ?_ (fun t₁' => ?_) t₁ ha
              · intro _ hlt _; exact False.elim (lt_irrefl _ hlt)
              · intro ha' _ hb''
                simp only [S₁, Fin.lastCases_castSucc, Fin.lastCases_last, mem_restrictFin] at ha' hb''
                exact hS.2 t₁'.castSucc (Fin.last j) (Fin.castSucc_lt_last t₁')
                  a.castSucc ha' b'.castSucc (Finset.mem_of_mem_erase hb'')
            · refine Fin.lastCases ?_ (fun t₁' => ?_) t₁ ha
              · intro _ hlt _; exact False.elim (Nat.not_lt.mpr (Nat.le_of_lt t₂'.isLt) hlt)
              · intro ha' hlt hb''
                simp only [S₁, Fin.lastCases_castSucc, mem_restrictFin] at ha' hb''
                exact hS.2 t₁'.castSucc t₂'.castSucc hlt a.castSucc ha' b'.castSucc hb''
        have hspec := (hF3 ⟨⟨j, hj⟩, S₁⟩ hS₁).2
        have heqU : List.ofFn (fun t : Fin j => (S t.castSucc).biUnion (Fin.snoc b F)) =
            List.ofFn (fun t : Fin j => (S₁ t.castSucc).biUnion b) := by
          congr 1
          funext t
          simp only [S₁, Fin.lastCases_castSucc]
          exact (restrictFin_biUnion b F (hnot_last t)).symm
        have heqW : (S (Fin.last j)).biUnion (Fin.snoc b F) = (S₁ (Fin.last j)).biUnion b ∪ F := by
          simp only [S₁, Fin.lastCases_last]
          rw [restrictFin_biUnion b F hnot_rem]
          have hT : S (Fin.last j) = insert (Fin.last n) Trem := (Finset.insert_erase hlast).symm
          rw [hT, Finset.biUnion_insert, Fin.snoc_last, Finset.union_comm]
        rw [heqU, heqW]
        exact hspec
      · have hrem_empty : Trem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrem
        have hT_eq : S (Fin.last j) = {Fin.last n} := by
          have := (Finset.insert_erase hlast).symm
          simpa [Trem, hrem_empty] using this
        let S₀ : Fin j → Finset (Fin n) := fun t => restrictFin (S t.castSucc)
        have hS₀ : ValidIdx S₀ := by
          refine ⟨fun t => restrictFin_nonempty (hS.1 t.castSucc) (hnot_last t), ?_⟩
          intro t₁ t₂ hlt a ha b' hb'
          rw [mem_restrictFin] at ha hb'
          exact hS.2 t₁.castSucc t₂.castSucc hlt a.castSucc ha b'.castSucc hb'
        have hspec := (hF2 ⟨⟨j, hj⟩, S₀⟩ hS₀).2
        have heqU : List.ofFn (fun t : Fin j => (S t.castSucc).biUnion (Fin.snoc b F)) =
            evalIdx b S₀ := by
          unfold evalIdx
          congr 1
          funext t
          exact (restrictFin_biUnion b F (hnot_last t)).symm
        have heqW : (S (Fin.last j)).biUnion (Fin.snoc b F) = F := by
          rw [hT_eq, Finset.singleton_biUnion, Fin.snoc_last]
        rw [heqU, heqW]
        exact hspec
    · have hnot_all : ∀ t : Fin (j + 1), Fin.last n ∉ S t := by
        intro t
        refine Fin.lastCases hlast hnot_last t
      let S' : Fin (j + 1) → Finset (Fin n) := fun t => restrictFin (S t)
      have hS' : ValidIdx S' := by
        refine ⟨fun t => restrictFin_nonempty (hS.1 t) (hnot_all t), ?_⟩
        intro t₁ t₂ hlt a ha b' hb'
        rw [mem_restrictFin] at ha hb'
        exact hS.2 t₁ t₂ hlt a.castSucc ha b'.castSucc hb'
      have heqU : List.ofFn (fun t : Fin j => (S t.castSucc).biUnion (Fin.snoc b F)) =
          List.ofFn (fun t : Fin j => (S' t.castSucc).biUnion b) := by
        congr 1
        funext t
        exact (restrictFin_biUnion b F (hnot_last t)).symm
      have heqW : (S (Fin.last j)).biUnion (Fin.snoc b F) = (S' (Fin.last j)).biUnion b :=
        (restrictFin_biUnion b F hlast).symm
      rw [heqU, heqW]
      exact hb.2.2.2 j hj S' hS'

private lemma milliken_taylor_canonical (r : ℕ) (C : Type) [Fintype C]
    (χ : (Fin r → Finset ℕ) → C) :
    ∃ (B' : ℕ → Finset ℕ) (c : C),
      (∀ i, (B' i).Nonempty) ∧
      (∀ i j, i < j → BlockLt (B' i) (B' j)) ∧
      (∀ (A : Fin r → Finset ℕ),
        (∀ t, ∃ S : Finset ℕ, S.Nonempty ∧ A t = S.biUnion B') →
        (∀ t₁ t₂, t₁ < t₂ → BlockLt (A t₁) (A t₂)) →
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
  let seq : ∀ n : ℕ, { b : Fin n → Finset ℕ // Inv p r P n b } := fun n =>
    Nat.rec ⟨Fin.elim0, inv_zero hc⟩
      (fun m prev =>
        let hstep := inv_step hp_tail hp_idem prev.val prev.property
        ⟨Fin.snoc prev.val hstep.choose, hstep.choose_spec⟩) n
  let B' : ℕ → Finset ℕ := fun k => (seq (k + 1)).val (Fin.last k)
  have hseq_eq : ∀ (n : ℕ) (k : Fin n), (seq n).val k = B' k.val := by
    intro n
    induction n with
    | zero => intro k; exact Fin.elim0 k
    | succ m ih =>
      intro k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · rfl
      · simp only [seq, Fin.snoc_castSucc]
        exact ih i
  have hB'_ne : ∀ i, (B' i).Nonempty := by
    intro i
    have := (seq (i + 1)).property.1 (Fin.last i)
    simpa [B'] using this
  have hB'_ord : ∀ i j, i < j → BlockLt (B' i) (B' j) := by
    intro i j hij
    have hlt : (⟨i, Nat.lt_trans hij (Nat.lt_succ_self j)⟩ : Fin (j + 1)) < Fin.last j := hij
    have hord := (seq (j + 1)).property.2.1
      ⟨i, Nat.lt_trans hij (Nat.lt_succ_self j)⟩ (Fin.last j) hlt
    rwa [hseq_eq (j + 1) ⟨i, _⟩, hseq_eq (j + 1) (Fin.last j)] at hord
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
  let Sfin : Fin r → Finset (Fin N) := fun t =>
    Finset.univ.filter (fun k : Fin N => k.val ∈ S t)
  have hSfin_valid : ValidIdx Sfin := by
    refine ⟨?_, ?_⟩
    · intro t
      rcases hS_ne t with ⟨u, hu⟩
      exact ⟨⟨u, hltN t u hu⟩, by simp [Sfin, hu]⟩
    · intro t₁ t₂ hlt a ha b' hb'
      simp only [Sfin, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
      exact hS_ord t₁ t₂ hlt a.val ha b'.val hb'
  have hgc : GoodClosed p r P (evalIdx (seq N).val Sfin) :=
    (seq N).property.2.2.1 r le_rfl Sfin hSfin_valid
  have heval_eq : evalIdx (seq N).val Sfin = List.ofFn A := by
    unfold evalIdx
    congr 1
    funext t
    rw [hS_eq t]
    ext x
    simp only [Finset.mem_biUnion, Sfin, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hxk⟩
      rw [hseq_eq N k] at hxk
      exact ⟨k.val, hk, hxk⟩
    · rintro ⟨u, hu, hxu⟩
      refine ⟨⟨u, hltN t u hu⟩, hu, ?_⟩
      rwa [hseq_eq N ⟨u, hltN t u hu⟩]
  rw [heval_eq] at hgc
  unfold GoodClosed at hgc
  simp only [List.length_ofFn, Nat.sub_self, Large, List.append_nil] at hgc
  have hevalList : evalList (List.ofFn A) = A := by
    ext i
    simp [evalList]
  simpa [P, hevalList] using hgc

/-! ### Step 4: Public theorems `milliken_taylor` and `iterated_milliken_taylor` -/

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

theorem iterated_milliken_taylor (k : ℕ) (G : SimpleGraph ℕ) :
    ∃ (B : ℕ → Finset ℕ) (P : ∀ r : ℕ, (Fin r → Fin 3) → Prop),
      (∀ i, (B i).Nonempty) ∧
      (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y) ∧
      ∀ (r : ℕ), 2 ≤ r → r ≤ k →
        ∀ (A : Fin r → Finset ℕ),
          (∀ t, ∃ S : Finset ℕ, S.Nonempty ∧ A t = S.biUnion B) →
          (∀ t₁ t₂, t₁ < t₂ → ∀ x ∈ A t₁, ∀ y ∈ A t₂, x < y) →
          ∀ (c : Fin r → Fin 3),
            G.Adj
              (∑ x ∈ ((Finset.univ : Finset (Fin r)).filter (fun t => c t = 0 ∨ c t = 2)).biUnion A, 2 ^ x)
              (∑ x ∈ ((Finset.univ : Finset (Fin r)).filter (fun t => c t = 1 ∨ c t = 2)).biUnion A, 2 ^ x)
            ↔ P r c := by
  induction k with
  | zero =>
    refine ⟨fun i => {i}, fun _ _ => False, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
    · intro i j hij x hx y hy
      simp only [Finset.mem_singleton] at hx hy
      omega
    · intro r hr2 hr0
      omega
  | succ k ih =>
    obtain ⟨B, P, hB_ne, hB_ord, hB_hom⟩ := ih
    by_cases hk : 2 ≤ k + 1
    · letI : DecidableRel G.Adj := Classical.decRel G.Adj
      let χ : (Fin (k + 1) → Finset ℕ) → ((Fin (k + 1) → Fin 3) → Bool) := fun A c =>
        decide (G.Adj
          (∑ x ∈ ((Finset.univ : Finset (Fin (k + 1))).filter (fun t => c t = 0 ∨ c t = 2)).biUnion A, 2 ^ x)
          (∑ x ∈ ((Finset.univ : Finset (Fin (k + 1))).filter (fun t => c t = 1 ∨ c t = 2)).biUnion A, 2 ^ x))
      obtain ⟨B', col, hB'_ne, hB'_ord, hB'_sub, hB'_mono⟩ :=
        milliken_taylor (k + 1) (by omega) ((Fin (k + 1) → Fin 3) → Bool) B hB_ne hB_ord χ
      let P' : ∀ r : ℕ, (Fin r → Fin 3) → Prop := fun r c =>
        if h : r = k + 1 then col (c ∘ Fin.cast h.symm) = true else P r c
      refine ⟨B', P', hB'_ne, hB'_ord, ?_⟩
      intro r hr2 hrle A hA_union hA_ord c
      by_cases heq : r = k + 1
      · subst heq
        have hcol := congr_fun (hB'_mono A hA_union hA_ord) c
        simp only [P', ↓reduceDIte, Fin.cast_refl, Function.comp_id]
        rw [← hcol]
        simp [χ]
      · have hrk : r ≤ k := by omega
        have hA_union_B : ∀ t, ∃ S : Finset ℕ, S.Nonempty ∧ A t = S.biUnion B := by
          intro t
          obtain ⟨U, hU_ne, hU_eq⟩ := hA_union t
          choose V hV_ne hV_eq using hB'_sub
          refine ⟨U.biUnion V, ?_, ?_⟩
          · obtain ⟨i, hi⟩ := hU_ne
            obtain ⟨u, hu⟩ := hV_ne i
            exact ⟨u, Finset.mem_biUnion.mpr ⟨i, hi, hu⟩⟩
          · ext x
            rw [hU_eq]
            simp only [Finset.mem_biUnion]
            constructor
            · rintro ⟨i, hi, hxi⟩
              rw [hV_eq i] at hxi
              rcases Finset.mem_biUnion.mp hxi with ⟨u, hu, hxu⟩
              exact ⟨u, ⟨i, hi, hu⟩, hxu⟩
            · rintro ⟨u, ⟨i, hi, hu⟩, hxu⟩
              refine ⟨i, hi, ?_⟩
              rw [hV_eq i]
              exact Finset.mem_biUnion.mpr ⟨u, hu, hxu⟩
        simp only [P', heq, ↓reduceDIte]
        exact hB_hom r hr2 hrk A hA_union_B hA_ord c
    · refine ⟨B, P, hB_ne, hB_ord, ?_⟩
      intro r hr2 hrle
      omega

end Erdos895Proof
