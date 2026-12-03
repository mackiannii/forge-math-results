module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace Sharp.Tile

abbrev Label (r d : ℕ) := Fin r → Fin d
abbrev Vertex (r d : ℕ) := Option (Fin r × Fin d)

variable {r d : ℕ} {α : Type} [DecidableEq α]

variable (e : Vertex r d ↪ α)

def point (j : Fin r) (y : Fin d) : α := e (some (j,y))

def apex : α := e none

def petal (x : Label r d) : Finset α := Finset.univ.image (fun j => point e j (x j))

def face (x : Label r d) : Finset α := insert (apex e) (petal e x)

def shade [NeZero d] (x : Label r d) : Fin d := ∑ j, x j

omit [DecidableEq α] in
theorem point_eq {j k : Fin r} {a b : Fin d} (h : point e j a = point e k b) : j = k ∧ a = b := by
  have t := e.injective h
  simpa using t

omit [DecidableEq α] in
theorem apex_ne (j : Fin r) (a : Fin d) : apex e ≠ point e j a := by
  intro h; have t := e.injective h; contradiction

theorem apex_not (x : Label r d) : apex e ∉ petal e x := by
  simp only [petal, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun j => (apex_ne e j (x j)).symm

theorem point_mem (x : Label r d) (j : Fin r) : point e j (x j) ∈ petal e x :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem petal_card (x : Label r d) : (petal e x).card = r := by
  rw [petal, Finset.card_image_of_injective _ (fun j k h => (point_eq e h).1)]
  simp

theorem face_card (x : Label r d) : (face e x).card = r+1 := by
  rw [face, Finset.card_insert_of_notMem (apex_not e x), petal_card]

theorem petal_face (x : Label r d) : petal e x ⊆ face e x := Finset.subset_insert _ _

theorem coord (x : Label r d) (j : Fin r) (u : Fin d) (h : point e j u ∈ face e x) : u = x j := by
  rcases Finset.mem_insert.mp h with h | h
  · exact ((apex_ne e j u) h.symm).elim
  · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    obtain ⟨rfl, ht⟩ := point_eq e hk
    exact ht.symm

theorem word_of_petal_subset {x y : Label r d} (h : petal e x ⊆ face e y) : x=y :=
  funext fun j => coord e y j _ (h (point_mem e x j))

def omitPoint (x : Label r d) (j : Fin r) : Finset α := (face e x).erase (point e j (x j))

theorem omit_card (x : Label r d) (j : Fin r) : (omitPoint e x j).card = r := by
  rw [omitPoint, Finset.card_erase_of_mem (petal_face e x (point_mem e x j)), face_card]; omega

theorem omit_apex (x : Label r d) (j : Fin r) : apex e ∈ omitPoint e x j :=
  Finset.mem_erase.mpr ⟨apex_ne e _ _, Finset.mem_insert_self _ _⟩

theorem omit_subset_iff (x y : Label r d) (j : Fin r) :
    omitPoint e x j ⊆ face e y ↔ ∀ k, k ≠ j → x k = y k := by
  constructor
  · intro h k hk
    exact coord e y k _ (h (Finset.mem_erase.mpr ⟨fun eq => hk (point_eq e eq).1, petal_face e x (point_mem e x k)⟩))
  · intro h u hu
    obtain ⟨hne, huv⟩ := Finset.mem_erase.mp hu
    rcases Finset.mem_insert.mp huv with rfl | hu'
    · exact Finset.mem_insert_self _ _
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu'
      have hk : k ≠ j := by rintro rfl; exact hne rfl
      rw [h k hk]; exact petal_face e y (point_mem e y k)

theorem unique_shade [NeZero d] (x : Label r d) (j : Fin r) (c : Fin d) :
    ∃! y : Label r d, (∀ k, k ≠ j → x k = y k) ∧ shade y = c := by
  classical
  let rest := ∑ k ∈ Finset.univ.erase j, x k
  let y : Label r d := Function.update x j (c-rest)
  have hs : ∀ z : Label r d, (∀ k, k ≠ j → x k = z k) → shade z = z j + rest := by
    intro z hz
    rw [shade, ← Finset.add_sum_erase Finset.univ z (Finset.mem_univ j)]
    congr 1
    exact Finset.sum_congr rfl fun k hk => (hz k (Finset.ne_of_mem_erase hk)).symm
  have hy : ∀ k, k ≠ j → x k = y k := fun k hk => (Function.update_of_ne hk _ _).symm
  have hyj : y j = c-rest := Function.update_self _ _ _
  refine ⟨y, ⟨hy, ?_⟩, ?_⟩
  · rw [hs y hy, hyj, sub_add_cancel]
  · rintro z ⟨hz, hzc⟩
    apply funext; intro k
    by_cases h : k = j
    · subst k; rw [hyj]; exact eq_sub_of_add_eq (hs z hz ▸ hzc)
    · exact (hz k h).symm.trans (hy k h)

end Sharp.Tile

end
