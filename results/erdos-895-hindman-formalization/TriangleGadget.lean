module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace Erdos895Proof

/-! ## Section 1: Colors, Dedup, Indexed FilterMap, and Run Compression -/

private inductive Color : Type
  | c0
  | c1
  | c2
  deriving DecidableEq

private def toColor : Fin 3 → Color
  | ⟨0, _⟩ => .c0
  | ⟨1, _⟩ => .c1
  | ⟨2, _⟩ => .c2

private def fromColor : Color → Fin 3
  | .c0 => 0
  | .c1 => 1
  | .c2 => 2

private theorem fromColor_toColor (x : Fin 3) : fromColor (toColor x) = x := by
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

private theorem toColor_fromColor (c : Color) : toColor (fromColor c) = c := by
  cases c <;> rfl

private theorem fromColor_injective {a b : Color} (h : fromColor a = fromColor b) : a = b := by
  have := congrArg toColor h
  simpa [toColor_fromColor] using this

private def pairColor : Bool × Bool → Option Color
  | (false, false) => none
  | (true, false) => some .c0
  | (false, true) => some .c1
  | (true, true) => some .c2

private theorem pairColor_fst_iff (a b : Bool) :
    (∃ col, pairColor (a, b) = some col ∧ (col = .c0 ∨ col = .c2)) ↔ a = true := by
  cases a <;> cases b <;> simp [pairColor]

private theorem pairColor_snd_iff (a b : Bool) :
    (∃ col, pairColor (a, b) = some col ∧ (col = .c1 ∨ col = .c2)) ↔ b = true := by
  cases a <;> cases b <;> simp [pairColor]

private def AdjNe {α : Type*} : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a ≠ b ∧ AdjNe (b :: t)

private theorem adjNe_iff_getElem {α : Type*} :
    ∀ l : List α, AdjNe l ↔ ∀ (i : ℕ) (hi : i + 1 < l.length), l[i] ≠ l[i + 1]
  | [] => by simp [AdjNe]
  | [a] => by simp [AdjNe]
  | a :: b :: t => by
    have ih := adjNe_iff_getElem (b :: t)
    constructor
    · rintro ⟨hab, ht⟩ i hi
      cases i with
      | zero => simpa using hab
      | succ k =>
        have hk : k + 1 < (b :: t).length := by simpa using hi
        simpa using ih.mp ht k hk
    · intro h
      refine ⟨by simpa using h 0 (by simp), ih.mpr fun k hk => ?_⟩
      have hk' : (k + 1) + 1 < (a :: b :: t).length := by simpa using hk
      simpa using h (k + 1) hk'

private def consDedup {α : Type*} [DecidableEq α] (a : α) : List α → List α
  | [] => [a]
  | b :: t => if a = b then b :: t else a :: b :: t

private def dedupAdj {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => consDedup a (dedupAdj t)

private theorem adjNe_consDedup {α : Type*} [DecidableEq α] (a : α) :
    ∀ {l : List α}, AdjNe l → AdjNe (consDedup a l)
  | [], _ => trivial
  | b :: t, h => by
    dsimp only [consDedup]
    split
    · exact h
    · exact ⟨‹a ≠ b›, h⟩

private theorem adjNe_dedupAdj {α : Type*} [DecidableEq α] :
    ∀ l : List α, AdjNe (dedupAdj l)
  | [] => trivial
  | a :: t => adjNe_consDedup a (adjNe_dedupAdj t)

private theorem dedupAdj_eq_self {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, AdjNe l → dedupAdj l = l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, ⟨hab, ht⟩ => by
    change consDedup a (dedupAdj (b :: t)) = a :: b :: t
    rw [dedupAdj_eq_self ht]
    simp [consDedup, hab]

private theorem dedupAdj_cons_head? {α : Type*} [DecidableEq α] (a : α) (t : List α) :
    (dedupAdj (a :: t)).head? = some a := by
  change (consDedup a (dedupAdj t)).head? = some a
  cases dedupAdj t with
  | nil => rfl
  | cons b r =>
    dsimp only [consDedup]
    split
    · rename_i hab; subst hab; rfl
    · rfl

private theorem consDedup_idem {α : Type*} [DecidableEq α] (a : α) :
    ∀ {l : List α}, l.head? = some a → consDedup a l = l
  | [], h => by simp at h
  | b :: t, h => by
    simp at h
    subst h
    simp [consDedup]

private theorem dedupAdj_append_left {α : Type*} [DecidableEq α] :
    ∀ (xs ys : List α), dedupAdj (xs ++ ys) = dedupAdj (dedupAdj xs ++ ys)
  | [], ys => rfl
  | a :: t, ys => by
    simp only [List.cons_append, dedupAdj]
    rw [dedupAdj_append_left t ys]
    cases dedupAdj t with
    | nil =>
      simp [consDedup, dedupAdj]
    | cons b r =>
      by_cases hab : a = b
      · subst hab
        change consDedup a (dedupAdj (a :: r ++ ys)) =
          dedupAdj ((if a = a then a :: r else a :: a :: r) ++ ys)
        simp only [↓reduceIte]
        exact consDedup_idem a (dedupAdj_cons_head? a (r ++ ys))
      · change consDedup a (dedupAdj (b :: r ++ ys)) =
          dedupAdj ((if a = b then b :: r else a :: b :: r) ++ ys)
        simp only [hab, ↓reduceIte, List.cons_append, dedupAdj]

private theorem dedupAdj_append_right {α : Type*} [DecidableEq α] :
    ∀ (xs ys : List α), dedupAdj (xs ++ ys) = dedupAdj (xs ++ dedupAdj ys)
  | [], ys => (dedupAdj_eq_self (adjNe_dedupAdj ys)).symm
  | a :: t, ys => by
    simp only [List.cons_append, dedupAdj]
    rw [dedupAdj_append_right t ys]

private theorem dedupAdj_append {α : Type*} [DecidableEq α] (xs ys : List α) :
    dedupAdj (xs ++ ys) = dedupAdj (dedupAdj xs ++ dedupAdj ys) := by
  rw [dedupAdj_append_left, dedupAdj_append_right]

private theorem dedupAdj_append_of_adjNe {α : Type*} [DecidableEq α]
    (xs : List α) {ys : List α} (hy : AdjNe ys) :
    dedupAdj (xs ++ ys) = xs.foldr consDedup ys := by
  induction xs with
  | nil => exact dedupAdj_eq_self hy
  | cons a t ih =>
    simp only [List.cons_append, dedupAdj, List.foldr_cons, ih]

private def indexedFilterMap {α β : Type*} (f : α → Option β) (offset : ℕ) :
    List α → List (ℕ × β)
  | [] => []
  | x :: xs =>
    match f x with
    | none => indexedFilterMap f (offset + 1) xs
    | some b => (offset, b) :: indexedFilterMap f (offset + 1) xs

private theorem indexedFilterMap_map_snd {α β : Type*} (f : α → Option β) :
    ∀ (offset : ℕ) (xs : List α),
      (indexedFilterMap f offset xs).map Prod.snd = xs.filterMap f
  | _, [] => rfl
  | offset, x :: xs => by
    dsimp only [indexedFilterMap, List.filterMap]
    cases f x with
    | none => exact indexedFilterMap_map_snd f (offset + 1) xs
    | some b =>
      simp only [List.map_cons]
      exact congrArg (b :: ·) (indexedFilterMap_map_snd f (offset + 1) xs)

private theorem indexedFilterMap_length_le {α β : Type*} (f : α → Option β) :
    ∀ (offset : ℕ) (xs : List α), (indexedFilterMap f offset xs).length ≤ xs.length
  | _, [] => Nat.le_refl 0
  | offset, x :: xs => by
    dsimp only [indexedFilterMap]
    cases f x with
    | none =>
      have := indexedFilterMap_length_le f (offset + 1) xs
      simp; omega
    | some b =>
      have := indexedFilterMap_length_le f (offset + 1) xs
      simp; omega

private theorem indexedFilterMap_mem_bounds {α β : Type*} (f : α → Option β) :
    ∀ (offset : ℕ) (xs : List α) (p : ℕ × β),
      p ∈ indexedFilterMap f offset xs → offset ≤ p.1 ∧ p.1 < offset + xs.length
  | _, [], _, hp => by simp [indexedFilterMap] at hp
  | offset, x :: xs, p, hp => by
    dsimp only [indexedFilterMap] at hp
    cases hf : f x with
    | none =>
      rw [hf] at hp
      have h := indexedFilterMap_mem_bounds f (offset + 1) xs p hp
      simp; omega
    | some b =>
      rw [hf] at hp
      rcases List.mem_cons.mp hp with rfl | htail
      · simp
      · have h := indexedFilterMap_mem_bounds f (offset + 1) xs p htail
        simp; omega

private theorem indexedFilterMap_pairwise {α β : Type*} (f : α → Option β) :
    ∀ (offset : ℕ) (xs : List α),
      (indexedFilterMap f offset xs).Pairwise (fun p q => p.1 < q.1)
  | _, [] => List.Pairwise.nil
  | offset, x :: xs => by
    dsimp only [indexedFilterMap]
    cases f x with
    | none => exact indexedFilterMap_pairwise f (offset + 1) xs
    | some b =>
      refine List.pairwise_cons.mpr ⟨fun q hq => ?_, indexedFilterMap_pairwise f (offset + 1) xs⟩
      have h := indexedFilterMap_mem_bounds f (offset + 1) xs q hq
      omega

private theorem mem_indexedFilterMap_iff {α β : Type*} (f : α → Option β) :
    ∀ (offset : ℕ) (xs : List α) (j : ℕ) (b : β),
      (j, b) ∈ indexedFilterMap f offset xs ↔
        ∃ (k : ℕ) (hk : k < xs.length), j = offset + k ∧ f xs[k] = some b
  | _, [], _, _ => by simp [indexedFilterMap]
  | offset, x :: xs, j, b => by
    dsimp only [indexedFilterMap]
    cases hf : f x with
    | none =>
      rw [mem_indexedFilterMap_iff f (offset + 1) xs j b]
      constructor
      · rintro ⟨k, hk, hj, hfk⟩
        exact ⟨k + 1, by simpa using hk, by omega, by simpa using hfk⟩
      · rintro ⟨k, hk, hj, hfk⟩
        cases k with
        | zero => simp [hf] at hfk
        | succ k' =>
          exact ⟨k', by simpa using hk, by omega, by simpa using hfk⟩
    | some b0 =>
      rw [List.mem_cons, mem_indexedFilterMap_iff f (offset + 1) xs j b]
      constructor
      · rintro (heq | ⟨k, hk, hj, hfk⟩)
        · cases heq
          exact ⟨0, by simp, by omega, by simpa using hf⟩
        · exact ⟨k + 1, by simpa using hk, by omega, by simpa using hfk⟩
      · rintro ⟨k, hk, hj, hfk⟩
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero] at hfk
          rw [hf] at hfk
          cases hfk
          left
          apply Prod.ext
          · dsimp; omega
          · rfl
        | succ k' =>
          right
          exact ⟨k', by simpa using hk, by omega, by simpa using hfk⟩

private def compressRuns : List (ℕ × Color) → List (Finset ℕ × Color)
  | [] => []
  | (i, a) :: rest =>
    match compressRuns rest with
    | [] => [({i}, a)]
    | (U, b) :: tail =>
      if a = b then (insert i U, b) :: tail
      else ({i}, a) :: (U, b) :: tail

private theorem compressRuns_eq_nil_iff :
    ∀ L : List (ℕ × Color), compressRuns L = [] ↔ L = []
  | [] => by simp [compressRuns]
  | (i, a) :: rest => by
    simp only [compressRuns, reduceCtorEq, iff_false]
    cases compressRuns rest with
    | nil => simp
    | cons p tail =>
      rcases p with ⟨U, b⟩
      dsimp only
      split <;> simp

private theorem compressRuns_length_le :
    ∀ L : List (ℕ × Color), (compressRuns L).length ≤ L.length
  | [] => Nat.le_refl 0
  | (i, a) :: rest => by
    have ih := compressRuns_length_le rest
    dsimp only [compressRuns]
    cases h : compressRuns rest with
    | nil => simp
    | cons p tail =>
      rcases p with ⟨U, b⟩
      rw [h] at ih
      dsimp only
      split <;> simp at ih ⊢ <;> omega

private theorem compressRuns_map_snd :
    ∀ L : List (ℕ × Color),
      (compressRuns L).map Prod.snd = dedupAdj (L.map Prod.snd)
  | [] => rfl
  | (i, a) :: rest => by
    have ih := compressRuns_map_snd rest
    simp only [compressRuns, List.map_cons, dedupAdj]
    rw [← ih]
    cases compressRuns rest with
    | nil => rfl
    | cons p tail =>
      rcases p with ⟨U, b⟩
      simp only [List.map_cons, consDedup]
      split <;> simp

private theorem compressRuns_nonempty :
    ∀ L : List (ℕ × Color), ∀ p ∈ compressRuns L, p.1.Nonempty
  | [], _, hp => by simp [compressRuns] at hp
  | (i, a) :: rest, p, hp => by
    have ih := compressRuns_nonempty rest
    dsimp only [compressRuns] at hp
    cases h : compressRuns rest with
    | nil =>
      rw [h] at hp
      simp at hp
      subst hp
      exact Finset.singleton_nonempty i
    | cons q tail =>
      rcases q with ⟨U, b⟩
      rw [h] at hp ih
      dsimp only at hp
      split at hp
      · rcases List.mem_cons.mp hp with rfl | htail
        · exact Finset.insert_nonempty i U
        · exact ih p (List.mem_cons_of_mem _ htail)
      · rcases List.mem_cons.mp hp with rfl | htail
        · exact Finset.singleton_nonempty i
        · exact ih p htail

private theorem compressRuns_mem_iff (P : Color → Prop) :
    ∀ (L : List (ℕ × Color)) (x : ℕ),
      (∃ p ∈ compressRuns L, P p.2 ∧ x ∈ p.1) ↔ (∃ q ∈ L, P q.2 ∧ q.1 = x)
  | [], x => by simp [compressRuns]
  | (i, a) :: rest, x => by
    have ih := compressRuns_mem_iff P rest x
    dsimp only [compressRuns]
    cases h : compressRuns rest with
    | nil =>
      have hnil : rest = [] := (compressRuns_eq_nil_iff rest).mp h
      subst hnil
      simp [eq_comm]
    | cons r tail =>
      rcases r with ⟨U, b⟩
      rw [h] at ih
      dsimp only
      split
      · rename_i hab
        subst hab
        constructor
        · rintro ⟨p, hp, hPp, hxp⟩
          rcases List.mem_cons.mp hp with rfl | htail
          · rcases Finset.mem_insert.mp hxp with rfl | hxU
            · exact ⟨(x, a), List.mem_cons_self, hPp, rfl⟩
            · rcases ih.mp ⟨(U, a), List.mem_cons_self, hPp, hxU⟩ with ⟨q, hq, hPq, hqx⟩
              exact ⟨q, List.mem_cons_of_mem _ hq, hPq, hqx⟩
          · rcases ih.mp ⟨p, List.mem_cons_of_mem _ htail, hPp, hxp⟩ with ⟨q, hq, hPq, hqx⟩
            exact ⟨q, List.mem_cons_of_mem _ hq, hPq, hqx⟩
        · rintro ⟨q, hq, hPq, hqx⟩
          rcases List.mem_cons.mp hq with rfl | hqrest
          · exact ⟨(insert i U, a), List.mem_cons_self, hPq,
              by rw [← hqx]; exact Finset.mem_insert_self i U⟩
          · rcases ih.mpr ⟨q, hqrest, hPq, hqx⟩ with ⟨p, hp, hPp, hxp⟩
            rcases List.mem_cons.mp hp with rfl | htail
            · exact ⟨(insert i U, a), List.mem_cons_self, hPp, Finset.mem_insert_of_mem hxp⟩
            · exact ⟨p, List.mem_cons_of_mem _ htail, hPp, hxp⟩
      · constructor
        · rintro ⟨p, hp, hPp, hxp⟩
          rcases List.mem_cons.mp hp with rfl | htail
          · simp only [Finset.mem_singleton] at hxp
            exact ⟨(i, a), List.mem_cons_self, hPp, hxp.symm⟩
          · rcases ih.mp ⟨p, htail, hPp, hxp⟩ with ⟨q, hq, hPq, hqx⟩
            exact ⟨q, List.mem_cons_of_mem _ hq, hPq, hqx⟩
        · rintro ⟨q, hq, hPq, hqx⟩
          rcases List.mem_cons.mp hq with rfl | hqrest
          · exact ⟨({i}, a), List.mem_cons_self, hPq, Finset.mem_singleton.mpr hqx.symm⟩
          · rcases ih.mpr ⟨q, hqrest, hPq, hqx⟩ with ⟨p, hp, hPp, hxp⟩
            exact ⟨p, List.mem_cons_of_mem _ hp, hPp, hxp⟩

private theorem compressRuns_pairwise :
    ∀ {L : List (ℕ × Color)}, L.Pairwise (fun p q => p.1 < q.1) →
      (compressRuns L).Pairwise (fun p q => ∀ x ∈ p.1, ∀ y ∈ q.1, x < y)
  | [], _ => List.Pairwise.nil
  | (i, a) :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hi, hrest⟩
    have ih := compressRuns_pairwise hrest
    have hlt : ∀ p ∈ compressRuns rest, ∀ y ∈ p.1, i < y := by
      intro p hp y hy
      have ⟨q, hq, _, hqy⟩ := (compressRuns_mem_iff (fun _ => True) rest y).mp ⟨p, hp, trivial, hy⟩
      rw [← hqy]
      exact hi q hq
    dsimp only [compressRuns]
    cases h : compressRuns rest with
    | nil => exact List.pairwise_singleton _ _
    | cons r tail =>
      rcases r with ⟨U, b⟩
      rw [h] at ih hlt
      dsimp only
      split
      · rw [List.pairwise_cons] at ih ⊢
        refine ⟨fun q hq x hx y hy => ?_, ih.2⟩
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact hlt q (List.mem_cons_of_mem _ hq) y hy
        · exact ih.1 q hq x hxU y hy
      · rw [List.pairwise_cons]
        refine ⟨fun q hq x hx y hy => ?_, ih⟩
        rw [Finset.mem_singleton] at hx
        subst hx
        exact hlt q hq y hy

/-! ## Section 2: Universal Transitive-Triangle Gadget -/

private abbrev Triple := Bool × Bool × Bool

private def T111 : Triple := (true, true, true)
private def T110 : Triple := (true, true, false)
private def T100 : Triple := (true, false, false)
private def T011 : Triple := (false, true, true)
private def T001 : Triple := (false, false, true)
private def T010 : Triple := (false, true, false)

private def C0 : List Triple := [T100, T010, T001]
private def O0 : List Triple := [T010, T100]
private def C1 : List Triple := [T001, T010, T100]
private def O1 : List Triple := [T010, T001]

private def evalProj (p1 p2 : Triple → Bool) (seq : List Triple) : List Color :=
  dedupAdj (seq.filterMap (fun t => pairColor (p1 t, p2 t)))

private theorem evalProj_append (p1 p2 : Triple → Bool) (s1 s2 : List Triple) :
    evalProj p1 p2 (s1 ++ s2) = dedupAdj (evalProj p1 p2 s1 ++ evalProj p1 p2 s2) := by
  rw [evalProj, evalProj, evalProj, List.filterMap_append, dedupAdj_append]

private def evalUV (seq : List Triple) : List Color := evalProj (fun t => t.1) (fun t => t.2.1) seq
private def evalVW (seq : List Triple) : List Color := evalProj (fun t => t.2.1) (fun t => t.2.2) seq
private def evalUW (seq : List Triple) : List Color := evalProj (fun t => t.1) (fun t => t.2.2) seq

private def gadget : List Color → List Triple
  | [.c2] => [T111]
  | [.c2, .c0] => [T111, T110, T100]
  | [.c2, .c1] => [T111, T011, T001]
  | .c2 :: .c0 :: .c2 :: rest => [T111, T110, T100, T110] ++ gadget (.c2 :: rest)
  | .c2 :: .c1 :: .c2 :: rest => [T111, T011, T001, T011] ++ gadget (.c2 :: rest)
  | .c2 :: a :: b :: rest => [T111] ++ gadget (a :: b :: rest)
  | .c0 :: .c2 :: rest => [T100, T110] ++ gadget (.c2 :: rest)
  | .c1 :: .c2 :: rest => [T001, T011] ++ gadget (.c2 :: rest)
  | [.c0, .c1] => C0
  | [.c0, .c1, .c0] => C0 ++ O0
  | .c0 :: .c1 :: .c0 :: .c2 :: rest => C0 ++ O0 ++ gadget (.c2 :: rest)
  | .c0 :: .c1 :: a :: rest => C0 ++ gadget (a :: rest)
  | [.c1, .c0] => C1
  | [.c1, .c0, .c1] => C1 ++ O1
  | .c1 :: .c0 :: .c1 :: .c2 :: rest => C1 ++ O1 ++ gadget (.c2 :: rest)
  | .c1 :: .c0 :: a :: rest => C1 ++ gadget (a :: rest)
  | _ => []
termination_by l => l.length

private def ValidPattern (l : List Color) : Prop :=
  AdjNe l ∧ (2 ≤ l.length ∨ l = [.c2])

private theorem valid_c2_cons {rest : List Color} (h : AdjNe (.c2 :: rest)) :
    ValidPattern (.c2 :: rest) := by
  refine ⟨h, ?_⟩
  cases rest with
  | nil => right; rfl
  | cons _ _ => left; simp

private theorem gadget_eval_eq (l : List Color) (hv : ValidPattern l) :
    evalUV (gadget l) = l ∧ evalVW (gadget l) = l ∧ evalUW (gadget l) = l := by
  match l with
  | [] =>
    rcases hv.2 with h | h <;> simp at h
  | [.c0] =>
    rcases hv.2 with h | h <;> simp at h
  | [.c1] =>
    rcases hv.2 with h | h <;> simp at h
  | [.c2] =>
    simp only [gadget]; decide
  | [.c2, .c0] =>
    simp only [gadget]; decide
  | [.c2, .c1] =>
    simp only [gadget]; decide
  | [.c0, .c1] =>
    simp only [gadget]; decide
  | [.c1, .c0] =>
    simp only [gadget]; decide
  | [.c0, .c1, .c0] =>
    simp only [gadget]; decide
  | [.c1, .c0, .c1] =>
    simp only [gadget]; decide
  | .c2 :: .c0 :: .c2 :: rest =>
    have hsub : ValidPattern (.c2 :: rest) := valid_c2_cons hv.1.2.2
    have ⟨h1, h2, h3⟩ := gadget_eval_eq (.c2 :: rest) hsub
    simp only [gadget, evalUV, evalVW, evalUW, evalProj_append] at *
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [dedupAdj_append_of_adjNe _ hv.1.2.2] <;> rfl
  | .c2 :: .c1 :: .c2 :: rest =>
    have hsub : ValidPattern (.c2 :: rest) := valid_c2_cons hv.1.2.2
    have ⟨h1, h2, h3⟩ := gadget_eval_eq (.c2 :: rest) hsub
    simp only [gadget, evalUV, evalVW, evalUW, evalProj_append] at *
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [dedupAdj_append_of_adjNe _ hv.1.2.2] <;> rfl
  | .c2 :: .c0 :: .c1 :: rest =>
    have hsub : ValidPattern (.c0 :: .c1 :: rest) := ⟨hv.1.2, Or.inl (by simp)⟩
    have ⟨h1, h2, h3⟩ := gadget_eval_eq (.c0 :: .c1 :: rest) hsub
    simp only [gadget, evalUV, evalVW, evalUW, evalProj_append] at *
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [dedupAdj_append_of_adjNe _ hv.1.2] <;> rfl
  | .c2 :: .c1 :: .c0 :: rest =>
    have hsub : ValidPattern (.c1 :: .c0 :: rest) := ⟨hv.1.2, Or.inl (by simp)⟩
    have ⟨h1, h2, h3⟩ := gadget_eval_eq (.c1 :: .c0 :: rest) hsub
    simp only [gadget, evalUV, evalVW, evalUW, evalProj_append] at *
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [dedupAdj_append_of_adjNe _ hv.1.2] <;> rfl
  | .c0 :: .c2 :: rest =>
    have hsub : ValidPattern (.c2 :: rest) := valid_c2_cons hv.1.2
    have ⟨h1, h2, h3⟩ := gadget_eval_eq (.c2 :: rest) hsub
    simp only [gadget, evalUV, evalVW, evalUW, evalProj_append] at *
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [dedupAdj_append_of_adjNe _ hv.1.2] <;> rfl
  | .c1 :: .c2 :: rest =>
    have hsub : ValidPattern (.c2 :: rest) := valid_c2_cons hv.1.2
    have ⟨h1, h2, h3⟩ := gadget_eval_eq (.c2 :: rest) hsub
    simp only [gadget, evalUV, evalVW, evalUW, evalProj_append] at *
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [dedupAdj_append_of_adjNe _ hv.1.2] <;> rfl
  | .c0 :: .c1 :: .c0 :: .c2 :: rest =>
    have hsub : ValidPattern (.c2 :: rest) := valid_c2_cons hv.1.2.2.2
    have ⟨h1, h2, h3⟩ := gadget_eval_eq (.c2 :: rest) hsub
    simp only [gadget, evalUV, evalVW, evalUW, evalProj_append] at *
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [dedupAdj_append_of_adjNe _ hv.1.2.2.2] <;> rfl
  | .c0 :: .c1 :: .c0 :: .c1 :: rest =>
    have hsub : ValidPattern (.c0 :: .c1 :: rest) := ⟨hv.1.2.2, Or.inl (by simp)⟩
    have ⟨h1, h2, h3⟩ := gadget_eval_eq (.c0 :: .c1 :: rest) hsub
    simp only [gadget, evalUV, evalVW, evalUW, evalProj_append] at *
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [dedupAdj_append_of_adjNe _ hv.1.2.2] <;> rfl
  | .c0 :: .c1 :: .c2 :: rest =>
    have hsub : ValidPattern (.c2 :: rest) := valid_c2_cons hv.1.2.2
    have ⟨h1, h2, h3⟩ := gadget_eval_eq (.c2 :: rest) hsub
    simp only [gadget, evalUV, evalVW, evalUW, evalProj_append] at *
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [dedupAdj_append_of_adjNe _ hv.1.2.2] <;> rfl
  | .c1 :: .c0 :: .c1 :: .c2 :: rest =>
    have hsub : ValidPattern (.c2 :: rest) := valid_c2_cons hv.1.2.2.2
    have ⟨h1, h2, h3⟩ := gadget_eval_eq (.c2 :: rest) hsub
    simp only [gadget, evalUV, evalVW, evalUW, evalProj_append] at *
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [dedupAdj_append_of_adjNe _ hv.1.2.2.2] <;> rfl
  | .c1 :: .c0 :: .c1 :: .c0 :: rest =>
    have hsub : ValidPattern (.c1 :: .c0 :: rest) := ⟨hv.1.2.2, Or.inl (by simp)⟩
    have ⟨h1, h2, h3⟩ := gadget_eval_eq (.c1 :: .c0 :: rest) hsub
    simp only [gadget, evalUV, evalVW, evalUW, evalProj_append] at *
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [dedupAdj_append_of_adjNe _ hv.1.2.2] <;> rfl
  | .c1 :: .c0 :: .c2 :: rest =>
    have hsub : ValidPattern (.c2 :: rest) := valid_c2_cons hv.1.2.2
    have ⟨h1, h2, h3⟩ := gadget_eval_eq (.c2 :: rest) hsub
    simp only [gadget, evalUV, evalVW, evalUW, evalProj_append] at *
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [dedupAdj_append_of_adjNe _ hv.1.2.2] <;> rfl
  | .c0 :: .c0 :: _ => exact absurd rfl hv.1.1
  | .c1 :: .c1 :: _ => exact absurd rfl hv.1.1
  | .c2 :: .c2 :: _ => exact absurd rfl hv.1.1
  | .c2 :: .c0 :: .c0 :: _ => exact absurd rfl hv.1.2.1
  | .c2 :: .c1 :: .c1 :: _ => exact absurd rfl hv.1.2.1
  | .c0 :: .c1 :: .c1 :: _ => exact absurd rfl hv.1.2.1
  | .c1 :: .c0 :: .c0 :: _ => exact absurd rfl hv.1.2.1
  | .c0 :: .c1 :: .c0 :: .c0 :: _ => exact absurd rfl hv.1.2.2.1
  | .c1 :: .c0 :: .c1 :: .c1 :: _ => exact absurd rfl hv.1.2.2.1
termination_by l.length

/-! ## Section 3: Bridge from `evalProj` to Graph Adjacency -/

private def setOf (B : ℕ → Finset ℕ) (seq : List Triple) (p : Triple → Bool) : Finset ℕ :=
  ((Finset.univ : Finset (Fin seq.length)).filter (fun j => p seq[j.val] = true)).biUnion
    (fun j => B j.val)

private theorem adj_of_evalProj_eq
    (G : SimpleGraph ℕ) (r : ℕ)
    (B : ℕ → Finset ℕ)
    (hB_ord : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y)
    (c : Fin r → Fin 3)
    (hadj : ∀ A : Fin r → Finset ℕ,
      (∀ t, ∃ S : Finset ℕ, S.Nonempty ∧ A t = S.biUnion B) →
      (∀ t₁ t₂, t₁ < t₂ → ∀ x ∈ A t₁, ∀ y ∈ A t₂, x < y) →
      G.Adj
        (∑ x ∈ ((Finset.univ : Finset (Fin r)).filter (fun t => c t = 0 ∨ c t = 2)).biUnion A, 2 ^ x)
        (∑ x ∈ ((Finset.univ : Finset (Fin r)).filter (fun t => c t = 1 ∨ c t = 2)).biUnion A, 2 ^ x))
    (seq : List Triple) (p1 p2 : Triple → Bool)
    (heval : evalProj p1 p2 seq = List.ofFn (fun t : Fin r => toColor (c t))) :
    G.Adj (∑ x ∈ setOf B seq p1, 2 ^ x) (∑ x ∈ setOf B seq p2, 2 ^ x) := by
  let L : List (ℕ × Color) := indexedFilterMap (fun t => pairColor (p1 t, p2 t)) 0 seq
  let R : List (Finset ℕ × Color) := compressRuns L
  have hRsnd : R.map Prod.snd = List.ofFn (fun t : Fin r => toColor (c t)) := by
    change (compressRuns L).map Prod.snd = _
    rw [compressRuns_map_snd, indexedFilterMap_map_snd]
    exact heval
  have hRlen : R.length = r := by
    have := congrArg List.length hRsnd
    simpa using this
  have hltR : ∀ t : Fin r, t.val < R.length := fun t => hRlen ▸ t.isLt
  have hRcol : ∀ t : Fin r, (R[t.val]'(hltR t)).2 = toColor (c t) := by
    intro t
    have h1 := congrArg (fun l => l[t.val]?) hRsnd
    simp [hRlen, t.isLt] at h1
    exact h1
  let A : Fin r → Finset ℕ := fun t => (R[t.val]'(hltR t)).1.biUnion B
  have hA_ne : ∀ t : Fin r, ∃ S : Finset ℕ, S.Nonempty ∧ A t = S.biUnion B := by
    intro t
    refine ⟨(R[t.val]'(hltR t)).1, ?_, rfl⟩
    exact compressRuns_nonempty L _ (List.getElem_mem (hltR t))
  have hRpw : R.Pairwise (fun p q => ∀ x ∈ p.1, ∀ y ∈ q.1, x < y) :=
    compressRuns_pairwise (indexedFilterMap_pairwise (fun t => pairColor (p1 t, p2 t)) 0 seq)
  have hA_ord : ∀ t₁ t₂ : Fin r, t₁ < t₂ → ∀ x ∈ A t₁, ∀ y ∈ A t₂, x < y := by
    intro t₁ t₂ ht x hx y hy
    simp only [A, Finset.mem_biUnion] at hx hy
    rcases hx with ⟨u, hu, hxu⟩
    rcases hy with ⟨v, hv, hyv⟩
    have huv : u < v :=
      (List.pairwise_iff_getElem.mp hRpw) t₁.val t₂.val (hltR t₁) (hltR t₂) ht u hu v hv
    exact hB_ord u v huv x hxu y hyv
  have hset1 :
      ((Finset.univ : Finset (Fin r)).filter (fun t => c t = 0 ∨ c t = 2)).biUnion A =
        setOf B seq p1 := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, A, setOf]
    constructor
    · rintro ⟨t, hct, u, hu, hxu⟩
      have hRcolt : (R[t.val]'(hltR t)).2 = .c0 ∨ (R[t.val]'(hltR t)).2 = .c2 := by
        rw [hRcol t]
        rcases hct with h | h <;> simp [h, toColor]
      have ⟨q, hqL, hqcol, hqu⟩ :=
        (compressRuns_mem_iff (fun col => col = .c0 ∨ col = .c2) L u).mp
          ⟨R[t.val]'(hltR t), List.getElem_mem (hltR t), hRcolt, hu⟩
      rcases q with ⟨j, col⟩
      dsimp at hqcol hqu
      subst hqu
      have ⟨k, hk, hjk, hfk⟩ :=
        (mem_indexedFilterMap_iff (fun t => pairColor (p1 t, p2 t)) 0 seq j col).mp hqL
      have hjk' : j = k := by omega
      subst hjk'
      have hp1 : p1 seq[j] = true :=
        (pairColor_fst_iff (p1 seq[j]) (p2 seq[j])).mp ⟨col, hfk, hqcol⟩
      exact ⟨⟨j, hk⟩, hp1, hxu⟩
    · rintro ⟨⟨j, hj⟩, hp1, hxj⟩
      obtain ⟨col, hfk, hcol⟩ := (pairColor_fst_iff (p1 seq[j]) (p2 seq[j])).mpr hp1
      have hjL : (j, col) ∈ L :=
        (mem_indexedFilterMap_iff (fun t => pairColor (p1 t, p2 t)) 0 seq j col).mpr
          ⟨j, hj, by omega, hfk⟩
      have ⟨p, hpR, hpcol, hjp⟩ :=
        (compressRuns_mem_iff (fun col => col = .c0 ∨ col = .c2) L j).mpr ⟨(j, col), hjL, hcol, rfl⟩
      change p ∈ R at hpR
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpR
      let t : Fin r := ⟨idx, hRlen ▸ hidx⟩
      have hct : c t = 0 ∨ c t = 2 := by
        have htcol := hRcol t
        dsimp [t] at htcol
        rw [htcol] at hpcol
        have hc := fromColor_toColor (c t)
        rcases hpcol with h | h <;> rw [h] at hc <;> simp [fromColor] at hc <;> simp [hc.symm]
      exact ⟨t, hct, j, hjp, hxj⟩
  have hset2 :
      ((Finset.univ : Finset (Fin r)).filter (fun t => c t = 1 ∨ c t = 2)).biUnion A =
        setOf B seq p2 := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, A, setOf]
    constructor
    · rintro ⟨t, hct, u, hu, hxu⟩
      have hRcolt : (R[t.val]'(hltR t)).2 = .c1 ∨ (R[t.val]'(hltR t)).2 = .c2 := by
        rw [hRcol t]
        rcases hct with h | h <;> simp [h, toColor]
      have ⟨q, hqL, hqcol, hqu⟩ :=
        (compressRuns_mem_iff (fun col => col = .c1 ∨ col = .c2) L u).mp
          ⟨R[t.val]'(hltR t), List.getElem_mem (hltR t), hRcolt, hu⟩
      rcases q with ⟨j, col⟩
      dsimp at hqcol hqu
      subst hqu
      have ⟨k, hk, hjk, hfk⟩ :=
        (mem_indexedFilterMap_iff (fun t => pairColor (p1 t, p2 t)) 0 seq j col).mp hqL
      have hjk' : j = k := by omega
      subst hjk'
      have hp2 : p2 seq[j] = true :=
        (pairColor_snd_iff (p1 seq[j]) (p2 seq[j])).mp ⟨col, hfk, hqcol⟩
      exact ⟨⟨j, hk⟩, hp2, hxu⟩
    · rintro ⟨⟨j, hj⟩, hp2, hxj⟩
      obtain ⟨col, hfk, hcol⟩ := (pairColor_snd_iff (p1 seq[j]) (p2 seq[j])).mpr hp2
      have hjL : (j, col) ∈ L :=
        (mem_indexedFilterMap_iff (fun t => pairColor (p1 t, p2 t)) 0 seq j col).mpr
          ⟨j, hj, by omega, hfk⟩
      have ⟨p, hpR, hpcol, hjp⟩ :=
        (compressRuns_mem_iff (fun col => col = .c1 ∨ col = .c2) L j).mpr ⟨(j, col), hjL, hcol, rfl⟩
      change p ∈ R at hpR
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpR
      let t : Fin r := ⟨idx, hRlen ▸ hidx⟩
      have hct : c t = 1 ∨ c t = 2 := by
        have htcol := hRcol t
        dsimp [t] at htcol
        rw [htcol] at hpcol
        have hc := fromColor_toColor (c t)
        rcases hpcol with h | h <;> rw [h] at hc <;> simp [fromColor] at hc <;> simp [hc.symm]
      exact ⟨t, hct, j, hjp, hxj⟩
  have h := hadj A hA_ne hA_ord
  rw [hset1, hset2] at h
  exact h

/-! ## Section 4: Required Public Theorems -/

theorem reduced_pattern_forces_triangle
    (G : SimpleGraph ℕ) (hG : G.CliqueFree 3)
    (r : ℕ) (hr : 2 ≤ r)
    (B : ℕ → Finset ℕ)
    (hB_ne : ∀ i, (B i).Nonempty)
    (hB_ord : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y)
    (c : Fin r → Fin 3)
    (hc_red : ∀ i j : Fin r, i.val + 1 = j.val → c i ≠ c j)
    (hadj : ∀ A : Fin r → Finset ℕ,
      (∀ t, ∃ S : Finset ℕ, S.Nonempty ∧ A t = S.biUnion B) →
      (∀ t₁ t₂, t₁ < t₂ → ∀ x ∈ A t₁, ∀ y ∈ A t₂, x < y) →
      G.Adj
        (∑ x ∈ ((Finset.univ : Finset (Fin r)).filter (fun t => c t = 0 ∨ c t = 2)).biUnion A, 2 ^ x)
        (∑ x ∈ ((Finset.univ : Finset (Fin r)).filter (fun t => c t = 1 ∨ c t = 2)).biUnion A, 2 ^ x)) :
    False := by
  have _ := hB_ne
  let l : List Color := List.ofFn (fun t : Fin r => toColor (c t))
  have hl_adj : AdjNe l := by
    rw [adjNe_iff_getElem]
    intro i hi
    have hir : i + 1 < r := by simpa [l] using hi
    have hne : c ⟨i, by omega⟩ ≠ c ⟨i + 1, hir⟩ := hc_red ⟨i, by omega⟩ ⟨i + 1, hir⟩ rfl
    intro heq
    apply hne
    have h1 : toColor (c ⟨i, by omega⟩) = toColor (c ⟨i + 1, hir⟩) := by
      simpa [l] using heq
    have h2 := congrArg fromColor h1
    simpa [fromColor_toColor] using h2
  have hv : ValidPattern l := ⟨hl_adj, Or.inl (by simpa [l] using hr)⟩
  let seq : List Triple := gadget l
  have ⟨huv_eq, hvw_eq, huw_eq⟩ := gadget_eval_eq l hv
  have huv := adj_of_evalProj_eq G r B hB_ord c hadj seq (fun t => t.1) (fun t => t.2.1) huv_eq
  have hvw := adj_of_evalProj_eq G r B hB_ord c hadj seq (fun t => t.2.1) (fun t => t.2.2) hvw_eq
  have huw := adj_of_evalProj_eq G r B hB_ord c hadj seq (fun t => t.1) (fun t => t.2.2) huw_eq
  let u := ∑ x ∈ setOf B seq (fun t => t.1), 2 ^ x
  let v := ∑ x ∈ setOf B seq (fun t => t.2.1), 2 ^ x
  let w := ∑ x ∈ setOf B seq (fun t => t.2.2), 2 ^ x
  have hclique : G.IsNClique 3 ({u, v, w} : Finset ℕ) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact huv
      · exact huw
      · exact huv.symm
      · exact absurd rfl hab
      · exact hvw
      · exact huw.symm
      · exact hvw.symm
      · exact absurd rfl hab
    · have h1 : u ≠ v := huv.ne
      have h2 : u ≠ w := huw.ne
      have h3 : v ≠ w := hvw.ne
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h3]
      · simp [h1, h2]
  exact hG {u, v, w} hclique

theorem subset_pair_run_compression
    (k : ℕ) (B : ℕ → Finset ℕ)
    (hB_ne : ∀ i, (B i).Nonempty)
    (hB_ord : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y)
    (S T : Finset (Fin k)) (hS : S.Nonempty) (hT : T.Nonempty) (hST : S ≠ T) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ k ∧
      ∃ (c : Fin r → Fin 3) (A : Fin r → Finset ℕ),
        (∀ i j : Fin r, i.val + 1 = j.val → c i ≠ c j) ∧
        (∀ t, ∃ U : Finset ℕ, U.Nonempty ∧ A t = U.biUnion B) ∧
        (∀ t₁ t₂, t₁ < t₂ → ∀ x ∈ A t₁, ∀ y ∈ A t₂, x < y) ∧
        S.biUnion (fun i => B i.val) =
          ((Finset.univ : Finset (Fin r)).filter (fun t => c t = 0 ∨ c t = 2)).biUnion A ∧
        T.biUnion (fun i => B i.val) =
          ((Finset.univ : Finset (Fin r)).filter (fun t => c t = 1 ∨ c t = 2)).biUnion A := by
  have _ := hB_ne
  let xs : List (Bool × Bool) := List.ofFn (fun i : Fin k => (decide (i ∈ S), decide (i ∈ T)))
  let L : List (ℕ × Color) := indexedFilterMap pairColor 0 xs
  let R : List (Finset ℕ × Color) := compressRuns L
  have hR_le_k : R.length ≤ k := by
    have h1 : R.length ≤ L.length := compressRuns_length_le L
    have h2 : L.length ≤ xs.length := indexedFilterMap_length_le pairColor 0 xs
    have h3 : xs.length = k := List.length_ofFn
    omega
  have hmemS : ∀ i : Fin k, i ∈ S ↔ ∃ q ∈ L, (q.2 = .c0 ∨ q.2 = .c2) ∧ q.1 = i.val := by
    intro i
    constructor
    · intro hiS
      have hp : (decide (i ∈ S)) = true := decide_eq_true hiS
      obtain ⟨col, hcol, h02⟩ := (pairColor_fst_iff (decide (i ∈ S)) (decide (i ∈ T))).mpr hp
      refine ⟨(i.val, col), ?_, h02, rfl⟩
      exact (mem_indexedFilterMap_iff pairColor 0 xs i.val col).mpr
        ⟨i.val, by simp [xs], by omega, by simpa [xs] using hcol⟩
    · rintro ⟨⟨j, col⟩, hqL, h02, rfl⟩
      have ⟨m, hm, hjm, hfm⟩ := (mem_indexedFilterMap_iff pairColor 0 xs i.val col).mp hqL
      have him : i.val = m := by omega
      subst him
      have hxs : xs[i.val] = (decide (i ∈ S), decide (i ∈ T)) := by simp [xs]
      rw [hxs] at hfm
      have hp := (pairColor_fst_iff (decide (i ∈ S)) (decide (i ∈ T))).mp ⟨col, hfm, h02⟩
      exact of_decide_eq_true hp
  have hmemT : ∀ i : Fin k, i ∈ T ↔ ∃ q ∈ L, (q.2 = .c1 ∨ q.2 = .c2) ∧ q.1 = i.val := by
    intro i
    constructor
    · intro hiT
      have hp : (decide (i ∈ T)) = true := decide_eq_true hiT
      obtain ⟨col, hcol, h12⟩ := (pairColor_snd_iff (decide (i ∈ S)) (decide (i ∈ T))).mpr hp
      refine ⟨(i.val, col), ?_, h12, rfl⟩
      exact (mem_indexedFilterMap_iff pairColor 0 xs i.val col).mpr
        ⟨i.val, by simp [xs], by omega, by simpa [xs] using hcol⟩
    · rintro ⟨⟨j, col⟩, hqL, h12, rfl⟩
      have ⟨m, hm, hjm, hfm⟩ := (mem_indexedFilterMap_iff pairColor 0 xs i.val col).mp hqL
      have him : i.val = m := by omega
      subst him
      have hxs : xs[i.val] = (decide (i ∈ S), decide (i ∈ T)) := by simp [xs]
      rw [hxs] at hfm
      have hp := (pairColor_snd_iff (decide (i ∈ S)) (decide (i ∈ T))).mp ⟨col, hfm, h12⟩
      exact of_decide_eq_true hp
  have h2_le_R : 2 ≤ R.length := by
    by_contra hlt
    have hle1 : R.length ≤ 1 := by omega
    cases hR : R with
    | nil =>
      obtain ⟨i, hiS⟩ := hS
      obtain ⟨q, hqL, h02, hqi⟩ := (hmemS i).mp hiS
      have ⟨p, hpR, _, _⟩ :=
        (compressRuns_mem_iff (fun col => col = .c0 ∨ col = .c2) L i.val).mpr ⟨q, hqL, h02, hqi⟩
      change p ∈ R at hpR
      rw [hR] at hpR
      simp at hpR
    | cons p0 tail =>
      have htail : tail = [] := by
        rw [hR] at hle1
        cases tail with
        | nil => rfl
        | cons _ _ => simp at hle1
      subst htail
      rcases p0 with ⟨U0, a0⟩
      have hall : ∀ q ∈ L, q.2 = a0 := by
        intro q hqL
        by_contra hne
        have ⟨p, hpR, hpne, _⟩ :=
          (compressRuns_mem_iff (fun col => col ≠ a0) L q.1).mpr ⟨q, hqL, hne, rfl⟩
        change p ∈ R at hpR
        rw [hR] at hpR
        simp at hpR
        subst hpR
        exact hpne rfl
      cases a0 with
      | c0 =>
        obtain ⟨i, hiT⟩ := hT
        obtain ⟨q, hqL, h12, _⟩ := (hmemT i).mp hiT
        have := hall q hqL
        rw [this] at h12
        simp at h12
      | c1 =>
        obtain ⟨i, hiS⟩ := hS
        obtain ⟨q, hqL, h02, _⟩ := (hmemS i).mp hiS
        have := hall q hqL
        rw [this] at h02
        simp at h02
      | c2 =>
        apply hST
        ext i
        rw [hmemS i, hmemT i]
        constructor
        · rintro ⟨q, hqL, _, hqi⟩
          exact ⟨q, hqL, Or.inr (hall q hqL), hqi⟩
        · rintro ⟨q, hqL, _, hqi⟩
          exact ⟨q, hqL, Or.inr (hall q hqL), hqi⟩
  let r : ℕ := R.length
  let c : Fin r → Fin 3 := fun t => fromColor (R[t.val]).2
  let A : Fin r → Finset ℕ := fun t => (R[t.val]).1.biUnion B
  refine ⟨r, h2_le_R, hR_le_k, c, A, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij heq
    have hcol : (R[i.val]).2 = (R[j.val]).2 := fromColor_injective heq
    have hadj : AdjNe (R.map Prod.snd) := by
      change AdjNe ((compressRuns L).map Prod.snd)
      rw [compressRuns_map_snd]
      exact adjNe_dedupAdj _
    have hget := (adjNe_iff_getElem _).mp hadj i.val (by simp [r]; omega)
    simp only [List.getElem_map] at hget
    have hRij : (R[i.val + 1]'(by omega)).2 = (R[j.val]).2 := by
      have hj : (⟨i.val + 1, by omega⟩ : Fin R.length) = j := Fin.ext hij
      exact congrArg (fun idx : Fin R.length => (R[idx.val]).2) hj
    exact hget (hcol.trans hRij.symm)
  · intro t
    exact ⟨(R[t.val]).1, compressRuns_nonempty L _ (List.getElem_mem t.isLt), rfl⟩
  · intro t₁ t₂ ht x hx y hy
    simp only [A, Finset.mem_biUnion] at hx hy
    rcases hx with ⟨u, hu, hxu⟩
    rcases hy with ⟨v, hv, hyv⟩
    have hRpw : R.Pairwise (fun p q => ∀ x ∈ p.1, ∀ y ∈ q.1, x < y) :=
      compressRuns_pairwise (indexedFilterMap_pairwise pairColor 0 xs)
    have huv : u < v :=
      (List.pairwise_iff_getElem.mp hRpw) t₁.val t₂.val t₁.isLt t₂.isLt ht u hu v hv
    exact hB_ord u v huv x hxu y hyv
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, A]
    constructor
    · rintro ⟨i, hiS, hxi⟩
      obtain ⟨q, hqL, h02, hqi⟩ := (hmemS i).mp hiS
      have ⟨p, hpR, hp02, hip⟩ :=
        (compressRuns_mem_iff (fun col => col = .c0 ∨ col = .c2) L i.val).mpr ⟨q, hqL, h02, hqi⟩
      change p ∈ R at hpR
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpR
      let t : Fin r := ⟨idx, hidx⟩
      have hct : c t = 0 ∨ c t = 2 := by
        dsimp [c, t]
        rcases hp02 with h | h <;> rw [h] <;> simp [fromColor]
      exact ⟨t, hct, i.val, hip, hxi⟩
    · rintro ⟨t, hct, u, hu, hxu⟩
      have ht02 : (R[t.val]).2 = .c0 ∨ (R[t.val]).2 = .c2 := by
        dsimp [c] at hct
        cases hcol : (R[t.val]).2 <;> rw [hcol] at hct <;> simp [fromColor] at hct ⊢
      have ⟨q, hqL, hq02, hqu⟩ :=
        (compressRuns_mem_iff (fun col => col = .c0 ∨ col = .c2) L u).mp
          ⟨R[t.val], List.getElem_mem t.isLt, ht02, hu⟩
      have hlt : u < k := by
        have hb := indexedFilterMap_mem_bounds pairColor 0 xs q hqL
        have hxs : xs.length = k := List.length_ofFn
        omega
      let i : Fin k := ⟨u, hlt⟩
      have hiS : i ∈ S := (hmemS i).mpr ⟨q, hqL, hq02, hqu⟩
      exact ⟨i, hiS, hxu⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, A]
    constructor
    · rintro ⟨i, hiT, hxi⟩
      obtain ⟨q, hqL, h12, hqi⟩ := (hmemT i).mp hiT
      have ⟨p, hpR, hp12, hip⟩ :=
        (compressRuns_mem_iff (fun col => col = .c1 ∨ col = .c2) L i.val).mpr ⟨q, hqL, h12, hqi⟩
      change p ∈ R at hpR
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpR
      let t : Fin r := ⟨idx, hidx⟩
      have hct : c t = 1 ∨ c t = 2 := by
        dsimp [c, t]
        rcases hp12 with h | h <;> rw [h] <;> simp [fromColor]
      exact ⟨t, hct, i.val, hip, hxi⟩
    · rintro ⟨t, hct, u, hu, hxu⟩
      have ht12 : (R[t.val]).2 = .c1 ∨ (R[t.val]).2 = .c2 := by
        dsimp [c] at hct
        cases hcol : (R[t.val]).2 <;> rw [hcol] at hct <;> simp [fromColor] at hct ⊢
      have ⟨q, hqL, hq12, hqu⟩ :=
        (compressRuns_mem_iff (fun col => col = .c1 ∨ col = .c2) L u).mp
          ⟨R[t.val], List.getElem_mem t.isLt, ht12, hu⟩
      have hlt : u < k := by
        have hb := indexedFilterMap_mem_bounds pairColor 0 xs q hqL
        have hxs : xs.length = k := List.length_ofFn
        omega
      let i : Fin k := ⟨u, hlt⟩
      have hiT : i ∈ T := (hmemT i).mpr ⟨q, hqL, hq12, hqu⟩
      exact ⟨i, hiT, hxu⟩

private theorem sum_range_two_pow (n : ℕ) : (∑ x ∈ Finset.range n, 2 ^ x) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem single_le_sum_nat {s : Finset ℕ} {f : ℕ → ℕ} {a : ℕ} (ha : a ∈ s) :
    f a ≤ ∑ x ∈ s, f x := by
  rw [← Finset.add_sum_erase s f ha]
  omega

private theorem sum_le_sum_of_subset_nat {s t : Finset ℕ} {f : ℕ → ℕ} (h : s ⊆ t) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x := by
  rw [← Finset.sum_sdiff h]
  omega

theorem binary_block_sums_properties
    (k : ℕ) (B : ℕ → Finset ℕ)
    (hB_ne : ∀ i, (B i).Nonempty)
    (hB_ord : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y) :
    StrictMono (fun i : Fin k => ∑ x ∈ B i.val, 2 ^ x) ∧
    (∀ i : Fin k, 1 ≤ ∑ x ∈ B i.val, 2 ^ x) ∧
    (∀ S : Finset (Fin k),
      ∑ i ∈ S, (∑ x ∈ B i.val, 2 ^ x) = ∑ x ∈ S.biUnion (fun i => B i.val), 2 ^ x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    obtain ⟨y, hy⟩ := hB_ne j.val
    have hsub : B i.val ⊆ Finset.range y := by
      intro x hx
      rw [Finset.mem_range]
      exact hB_ord i.val j.val hij x hx y hy
    have h1 : ∑ x ∈ B i.val, 2 ^ x ≤ ∑ x ∈ Finset.range y, 2 ^ x :=
      sum_le_sum_of_subset_nat hsub
    have h2 : (∑ x ∈ Finset.range y, 2 ^ x) + 1 = 2 ^ y := sum_range_two_pow y
    have h3 : 2 ^ y ≤ ∑ x ∈ B j.val, 2 ^ x := single_le_sum_nat hy
    omega
  · intro i
    obtain ⟨x, hx⟩ := hB_ne i.val
    have h1 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
    have h2 : 2 ^ x ≤ ∑ z ∈ B i.val, 2 ^ z := single_le_sum_nat hx
    omega
  · intro S
    symm
    apply Finset.sum_biUnion
    intro i _ j _ hij
    change Disjoint (B i.val) (B j.val)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact Nat.lt_irrefl x (hB_ord i.val j.val hlt x hxi x hxj)
    · exact Nat.lt_irrefl x (hB_ord j.val i.val hgt x hxj x hxi)

end Erdos895Proof
