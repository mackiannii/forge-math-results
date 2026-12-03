module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Explicit 18-Point Local Template via 7-STS(9) Partition

Constructs an explicit partition of all `84` triples of `Fin 9` into `7` Steiner triple
systems (`STS(9)`), lifts two copies onto `V18 := Bool × Fin 9`, and proves all local
incidence, unique bare-extension, mark-color agreement, counting (`648` bare triples,
`216 * d` facets for `2 ≤ d ≤ 4`), and `5`-set obstruction properties.
-/

@[expose] public section

namespace InfiniteGeometricExtremizers.Local18
open Finset

def stsRaw : Fin 7 → Fin 12 → Fin 9 × Fin 9 × Fin 9 :=
  ![ ![ (0,1,2), (0,3,4), (1,3,5), (2,4,6), (0,5,6), (1,4,7),
        (2,5,7), (3,6,7), (2,3,8), (4,5,8), (1,6,8), (0,7,8) ],
     ![ (0,1,3), (0,2,4), (1,2,5), (2,3,6), (4,5,6), (3,4,7),
        (0,5,7), (1,6,7), (1,4,8), (3,5,8), (0,6,8), (2,7,8) ],
     ![ (0,2,3), (0,1,4), (2,4,5), (3,4,6), (1,5,6), (1,2,7),
        (3,5,7), (0,6,7), (1,3,8), (0,5,8), (2,6,8), (4,7,8) ],
     ![ (2,3,4), (0,2,5), (1,4,5), (0,1,6), (3,5,6), (1,3,7),
        (0,4,7), (2,6,7), (1,2,8), (0,3,8), (4,6,8), (5,7,8) ],
     ![ (1,2,3), (0,1,5), (3,4,5), (0,2,6), (1,4,6), (0,3,7),
        (2,4,7), (5,6,7), (0,4,8), (2,5,8), (3,6,8), (1,7,8) ],
     ![ (1,2,4), (0,3,5), (1,3,6), (0,4,6), (2,5,6), (0,1,7),
        (2,3,7), (4,5,7), (0,2,8), (3,4,8), (1,5,8), (6,7,8) ],
     ![ (1,3,4), (2,3,5), (0,4,5), (1,2,6), (0,3,6), (0,2,7),
        (1,5,7), (4,6,7), (0,1,8), (2,4,8), (5,6,8), (3,7,8) ] ]

private def stsCode (p : Fin 7 × Fin 12) : ℕ :=
  let t := stsRaw p.1 p.2
  t.1.val * 81 + t.2.1.val * 9 + t.2.2.val

private def inTriple (x : Fin 9) (t : Fin 9 × Fin 9 × Fin 9) : ℕ :=
  if x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 then 1 else 0

private def overlapCount (t₁ t₂ : Fin 9 × Fin 9 × Fin 9) : ℕ :=
  inTriple t₁.1 t₂ + inTriple t₁.2.1 t₂ + inTriple t₁.2.2 t₂

private theorem stsRaw_sorted :
    ∀ p : Fin 7 × Fin 12,
      (stsRaw p.1 p.2).1 < (stsRaw p.1 p.2).2.1 ∧
      (stsRaw p.1 p.2).2.1 < (stsRaw p.1 p.2).2.2 := by
  decide

private theorem stsCode_list_nodup :
    ((List.finRange 7).flatMap fun i => (List.finRange 12).map fun k => stsCode (i, k)).Nodup := by
  decide

private theorem stsRaw_overlap :
    ∀ i : Fin 7, ∀ k l : Fin 12, k < l → overlapCount (stsRaw i k) (stsRaw i l) ≤ 1 := by
  decide

private theorem stsCode_inj : Function.Injective stsCode := by
  have hmem : ∀ p : Fin 7 × Fin 12,
      p ∈ (List.finRange 7).flatMap (fun i => (List.finRange 12).map fun k => (i, k)) := by
    intro ⟨i, k⟩
    simp [List.mem_flatMap, List.mem_map, List.mem_finRange]
  have hnodup :
      (((List.finRange 7).flatMap fun i => (List.finRange 12).map fun k => (i, k)).map stsCode).Nodup := by
    simpa [List.map_flatMap, Function.comp_def] using stsCode_list_nodup
  intro p q hpq
  exact List.inj_on_of_nodup_map hnodup (hmem p) (hmem q) hpq

private theorem stsRaw_inj : Function.Injective (fun p : Fin 7 × Fin 12 => stsRaw p.1 p.2) := by
  intro p q h
  exact stsCode_inj (by simp [stsCode, h])

/-- The `Finset (Fin 9)` represented by a raw triple `(a, b, c)`. -/
def tripleSet (t : Fin 9 × Fin 9 × Fin 9) : Finset (Fin 9) :=
  {t.1, t.2.1, t.2.2}

private lemma tripleSet_card {t : Fin 9 × Fin 9 × Fin 9} (ht : t.1 < t.2.1 ∧ t.2.1 < t.2.2) :
    (tripleSet t).card = 3 := by
  have h12 : t.1 ≠ t.2.1 := ne_of_lt ht.1
  have h13 : t.1 ≠ t.2.2 := ne_of_lt (lt_trans ht.1 ht.2)
  have h23 : t.2.1 ≠ t.2.2 := ne_of_lt ht.2
  rw [tripleSet, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [h23]
  · simp [h12, h13]

private lemma mem_tripleSet_iff (x : Fin 9) (t : Fin 9 × Fin 9 × Fin 9) :
    x ∈ tripleSet t ↔ x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
  simp [tripleSet]

private lemma tripleSet_inj {t₁ t₂ : Fin 9 × Fin 9 × Fin 9}
    (h₁ : t₁.1 < t₁.2.1 ∧ t₁.2.1 < t₁.2.2) (h₂ : t₂.1 < t₂.2.1 ∧ t₂.2.1 < t₂.2.2)
    (heq : tripleSet t₁ = tripleSet t₂) : t₁ = t₂ := by
  have hm₁ : ∀ x ∈ tripleSet t₁, t₁.1 ≤ x := by
    intro x hx; rcases (mem_tripleSet_iff x t₁).mp hx with rfl | rfl | rfl
    · exact le_rfl
    · exact h₁.1.le
    · exact (h₁.1.trans h₁.2).le
  have hm₂ : ∀ x ∈ tripleSet t₂, t₂.1 ≤ x := by
    intro x hx; rcases (mem_tripleSet_iff x t₂).mp hx with rfl | rfl | rfl
    · exact le_rfl
    · exact h₂.1.le
    · exact (h₂.1.trans h₂.2).le
  have hx1 : t₁.1 = t₂.1 := le_antisymm
    (hm₁ t₂.1 (heq ▸ (mem_tripleSet_iff _ t₂).mpr (Or.inl rfl)))
    (hm₂ t₁.1 (heq ▸ (mem_tripleSet_iff _ t₁).mpr (Or.inl rfl)))
  have hM₁ : ∀ x ∈ tripleSet t₁, x ≤ t₁.2.2 := by
    intro x hx; rcases (mem_tripleSet_iff x t₁).mp hx with rfl | rfl | rfl
    · exact (h₁.1.trans h₁.2).le
    · exact h₁.2.le
    · exact le_rfl
  have hM₂ : ∀ x ∈ tripleSet t₂, x ≤ t₂.2.2 := by
    intro x hx; rcases (mem_tripleSet_iff x t₂).mp hx with rfl | rfl | rfl
    · exact (h₂.1.trans h₂.2).le
    · exact h₂.2.le
    · exact le_rfl
  have hx3 : t₁.2.2 = t₂.2.2 := le_antisymm
    (hM₂ t₁.2.2 (heq ▸ (mem_tripleSet_iff _ t₁).mpr (Or.inr (Or.inr rfl))))
    (hM₁ t₂.2.2 (heq ▸ (mem_tripleSet_iff _ t₂).mpr (Or.inr (Or.inr rfl))))
  have hm2 : t₁.2.1 ∈ tripleSet t₂ := heq ▸ (mem_tripleSet_iff _ t₁).mpr (Or.inr (Or.inl rfl))
  rcases (mem_tripleSet_iff _ t₂).mp hm2 with h | hx2 | h
  · exfalso; rw [hx1] at h₁; omega
  · rcases t₁ with ⟨a₁, b₁, c₁⟩
    rcases t₂ with ⟨a₂, b₂, c₂⟩
    dsimp only at hx1 hx2 hx3
    subst hx1 hx2 hx3; rfl
  · exfalso; rw [hx3] at h₁; omega

/-- The `i`-th Steiner triple system on `Fin 9` (`i : Fin 7`). -/
def stsSet (i : Fin 7) : Finset (Finset (Fin 9)) :=
  Finset.univ.image (fun k : Fin 12 => tripleSet (stsRaw i k))

private lemma mem_stsSet (i : Fin 7) (k : Fin 12) : tripleSet (stsRaw i k) ∈ stsSet i := by
  rw [stsSet]
  exact mem_image_of_mem _ (mem_univ k)

private lemma stsEntry_inj {i₁ i₂ : Fin 7} {k₁ k₂ : Fin 12}
    (h : tripleSet (stsRaw i₁ k₁) = tripleSet (stsRaw i₂ k₂)) : i₁ = i₂ ∧ k₁ = k₂ := by
  have heq : (i₁, k₁) = (i₂, k₂) :=
    stsRaw_inj (tripleSet_inj (stsRaw_sorted (i₁, k₁)) (stsRaw_sorted (i₂, k₂)) h)
  exact Prod.ext_iff.mp heq

theorem stsSet_card (i : Fin 7) : (stsSet i).card = 12 := by
  rw [stsSet, card_image_of_injective _ (fun k l h => (stsEntry_inj h).2)]
  simp

theorem mem_stsSet_card {i : Fin 7} {T : Finset (Fin 9)} (hT : T ∈ stsSet i) : T.card = 3 := by
  rw [stsSet, mem_image] at hT
  obtain ⟨k, _, rfl⟩ := hT
  exact tripleSet_card (stsRaw_sorted (i, k))

theorem stsSet_disjoint {i j : Fin 7} {T : Finset (Fin 9)}
    (hi : T ∈ stsSet i) (hj : T ∈ stsSet j) : i = j := by
  rw [stsSet, mem_image] at hi hj
  obtain ⟨k, _, rfl⟩ := hi
  obtain ⟨l, _, hl⟩ := hj
  exact (stsEntry_inj hl.symm).1

theorem stsSet_cover {T : Finset (Fin 9)} (hT : T.card = 3) : ∃ i : Fin 7, T ∈ stsSet i := by
  let allTriples : Finset (Finset (Fin 9)) :=
    Finset.univ.image (fun p : Fin 7 × Fin 12 => tripleSet (stsRaw p.1 p.2))
  have hinj : Function.Injective (fun p : Fin 7 × Fin 12 => tripleSet (stsRaw p.1 p.2)) := by
    intro p q h
    have hp := stsEntry_inj h
    exact Prod.ext hp.1 hp.2
  have hsub : allTriples ⊆ (Finset.univ : Finset (Fin 9)).powersetCard 3 := by
    intro S hS
    obtain ⟨p, _, rfl⟩ := mem_image.mp hS
    exact mem_powersetCard.mpr ⟨subset_univ _, tripleSet_card (stsRaw_sorted p)⟩
  have hcard : allTriples.card = ((Finset.univ : Finset (Fin 9)).powersetCard 3).card := by
    rw [card_image_of_injective _ hinj, card_powersetCard, card_univ, card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    decide
  have heq := eq_of_subset_of_card_le hsub hcard.ge
  have hmem : T ∈ allTriples := heq ▸ mem_powersetCard.mpr ⟨subset_univ _, hT⟩
  obtain ⟨⟨i, k⟩, _, rfl⟩ := mem_image.mp hmem
  exact ⟨i, mem_stsSet i k⟩

private lemma card_ite_singleton_eq_inTriple (x : Fin 9) (t₂ : Fin 9 × Fin 9 × Fin 9) :
    (if x ∈ tripleSet t₂ then ({x} : Finset (Fin 9)) else ∅).card = inTriple x t₂ := by
  split_ifs with h
  · have hmem : x = t₂.1 ∨ x = t₂.2.1 ∨ x = t₂.2.2 := (mem_tripleSet_iff x t₂).mp h
    simp [inTriple, hmem]
  · have hnmem : ¬(x = t₂.1 ∨ x = t₂.2.1 ∨ x = t₂.2.2) := (mem_tripleSet_iff x t₂).not.mp h
    simp [inTriple, hnmem]

private lemma card_inter_tripleSet_le_overlap (t₁ t₂ : Fin 9 × Fin 9 × Fin 9) :
    (tripleSet t₁ ∩ tripleSet t₂).card ≤ overlapCount t₁ t₂ := by
  have hsplit : tripleSet t₁ ∩ tripleSet t₂ =
      (if t₁.1 ∈ tripleSet t₂ then {t₁.1} else ∅) ∪
      (if t₁.2.1 ∈ tripleSet t₂ then {t₁.2.1} else ∅) ∪
      (if t₁.2.2 ∈ tripleSet t₂ then {t₁.2.2} else ∅) := by
    ext x
    simp only [mem_inter, mem_tripleSet_iff, mem_union]
    by_cases h1 : x = t₁.1 <;>
    by_cases h2 : x = t₁.2.1 <;>
    by_cases h3 : x = t₁.2.2 <;>
    split_ifs <;> simp_all
  rw [hsplit]
  have h1 := card_union_le
    ((if t₁.1 ∈ tripleSet t₂ then ({t₁.1} : Finset (Fin 9)) else ∅) ∪
     (if t₁.2.1 ∈ tripleSet t₂ then ({t₁.2.1} : Finset (Fin 9)) else ∅))
    (if t₁.2.2 ∈ tripleSet t₂ then ({t₁.2.2} : Finset (Fin 9)) else ∅)
  have h2 := card_union_le
    (if t₁.1 ∈ tripleSet t₂ then ({t₁.1} : Finset (Fin 9)) else ∅)
    (if t₁.2.1 ∈ tripleSet t₂ then ({t₁.2.1} : Finset (Fin 9)) else ∅)
  have ha := card_ite_singleton_eq_inTriple t₁.1 t₂
  have hb := card_ite_singleton_eq_inTriple t₁.2.1 t₂
  have hc := card_ite_singleton_eq_inTriple t₁.2.2 t₂
  dsimp [overlapCount]
  omega

private lemma card_inter_stsRaw_le_one {i : Fin 7} {k l : Fin 12} (hkl : k ≠ l) :
    (tripleSet (stsRaw i k) ∩ tripleSet (stsRaw i l)).card ≤ 1 := by
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · exact (card_inter_tripleSet_le_overlap _ _).trans (stsRaw_overlap i k l hlt)
  · rw [inter_comm]
    exact (card_inter_tripleSet_le_overlap _ _).trans (stsRaw_overlap i l k hgt)

theorem stsSet_inter_le_one {i : Fin 7} {T₁ T₂ : Finset (Fin 9)}
    (h₁ : T₁ ∈ stsSet i) (h₂ : T₂ ∈ stsSet i) (hne : T₁ ≠ T₂) : (T₁ ∩ T₂).card ≤ 1 := by
  rw [stsSet, mem_image] at h₁ h₂
  obtain ⟨k, _, rfl⟩ := h₁
  obtain ⟨l, _, rfl⟩ := h₂
  exact card_inter_stsRaw_le_one (fun h => hne (by subst h; rfl))

private lemma sts_abstract_pair_unique (S : Finset (Finset (Fin 9)))
    (hScard : S.card = 12) (hS3 : ∀ T ∈ S, T.card = 3)
    (hSinter : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ ≠ T₂ → (T₁ ∩ T₂).card ≤ 1)
    {P : Finset (Fin 9)} (hP : P.card = 2) :
    ∃! T ∈ S, P ⊆ T := by
  have hdisj : Set.PairwiseDisjoint (S : Set (Finset (Fin 9))) (·.powersetCard 2) := by
    intro T₁ h₁ T₂ h₂ hne
    rw [Function.onFun, disjoint_left]
    intro Q hQ₁ hQ₂
    rw [mem_powersetCard] at hQ₁ hQ₂
    have hle : 2 ≤ (T₁ ∩ T₂).card := hQ₁.2 ▸ card_le_card (subset_inter hQ₁.1 hQ₂.1)
    have := hSinter T₁ (Finset.mem_coe.mp h₁) T₂ (Finset.mem_coe.mp h₂) hne
    omega
  have hsub : S.biUnion (·.powersetCard 2) ⊆
      (Finset.univ : Finset (Fin 9)).powersetCard 2 := by
    intro Q hQ
    rw [mem_biUnion] at hQ
    obtain ⟨T, _, hQT⟩ := hQ
    rw [mem_powersetCard] at hQT ⊢
    exact ⟨subset_univ _, hQT.2⟩
  have hcard : (S.biUnion (·.powersetCard 2)).card =
      ((Finset.univ : Finset (Fin 9)).powersetCard 2).card := by
    rw [card_biUnion hdisj]
    have hsum : ∑ T ∈ S, (T.powersetCard 2).card = 36 := by
      calc
        ∑ T ∈ S, (T.powersetCard 2).card
            = ∑ _T ∈ S, 3 := sum_congr rfl fun T hT => by
              rw [card_powersetCard, hS3 T hT]; rfl
        _ = S.card * 3 := by simp
        _ = 36 := by rw [hScard]
    rw [hsum, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have heq : S.biUnion (·.powersetCard 2) =
      (Finset.univ : Finset (Fin 9)).powersetCard 2 :=
    eq_of_subset_of_card_le hsub hcard.ge
  have hcov : P ∈ S.biUnion (·.powersetCard 2) := by
    rw [heq]
    exact mem_powersetCard.mpr ⟨subset_univ _, hP⟩
  rw [mem_biUnion] at hcov
  obtain ⟨T, hT, hPT⟩ := hcov
  refine ⟨T, ⟨hT, (mem_powersetCard.mp hPT).1⟩, ?_⟩
  rintro T' ⟨hT', hPT'⟩
  by_contra hne
  have hle : 2 ≤ (T' ∩ T).card := hP ▸ card_le_card (subset_inter hPT' (mem_powersetCard.mp hPT).1)
  have := hSinter T' hT' T hT hne
  omega

theorem stsSet_pair_unique (i : Fin 7) {P : Finset (Fin 9)} (hP : P.card = 2) :
    ∃! T ∈ stsSet i, P ⊆ T :=
  sts_abstract_pair_unique (stsSet i) (stsSet_card i) (fun _ h => mem_stsSet_card h)
    (fun _ h₁ _ h₂ => stsSet_inter_le_one h₁ h₂) hP

/-- The 18-point template vertex set `Bool × Fin 9`. -/
abbrev V18 : Type := Bool × Fin 9

/-- Lift a subset of `Fin 9` to side `b : Bool` of `V18`. -/
def liftHalf (b : Bool) (S : Finset (Fin 9)) : Finset V18 :=
  S.image (fun x => (b, x))

private lemma liftHalf_inj (b : Bool) : Function.Injective (fun x : Fin 9 => (b, x)) := by
  intro x y h
  exact (Prod.ext_iff.mp h).2

private lemma liftHalf_card (b : Bool) (S : Finset (Fin 9)) : (liftHalf b S).card = S.card :=
  card_image_of_injective _ (liftHalf_inj b)

private lemma mem_liftHalf (b : Bool) (S : Finset (Fin 9)) (p : V18) :
    p ∈ liftHalf b S ↔ p.1 = b ∧ p.2 ∈ S := by
  simp only [liftHalf, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨hb, hx⟩
    exact ⟨p.2, hx, by ext <;> simp [hb]⟩

private lemma image_snd_liftHalf (b : Bool) (S : Finset (Fin 9)) :
    (liftHalf b S).image Prod.snd = S := by
  ext y
  simp only [mem_image, mem_liftHalf]
  constructor
  · rintro ⟨p, ⟨_, hp⟩, rfl⟩
    exact hp
  · intro hy
    exact ⟨(b, y), ⟨rfl, hy⟩, rfl⟩

private lemma half_filter_insert (b : Bool) (x : Fin 9) (S : Finset (Fin 9)) :
    (insert (b, x) (liftHalf (!b) S)).filter (fun p => p.1 = b) = {(b, x)} ∧
    (insert (b, x) (liftHalf (!b) S)).filter (fun p => p.1 = !b) = liftHalf (!b) S := by
  have hbne : b ≠ !b := by cases b <;> decide
  constructor
  · ext p
    simp only [mem_filter, mem_insert, mem_liftHalf, mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨h1, _⟩, h2⟩
      · rfl
      · exact absurd (h1.symm.trans h2) hbne.symm
    · rintro rfl
      exact ⟨Or.inl rfl, rfl⟩
  · ext p
    simp only [mem_filter, mem_insert, mem_liftHalf]
    constructor
    · rintro ⟨rfl | ⟨h1, hS⟩, h2⟩
      · exact absurd h2 hbne
      · exact ⟨h1, hS⟩
    · rintro ⟨h1, hS⟩
      exact ⟨Or.inr ⟨h1, hS⟩, h1⟩

/-- The `648` bare triples of the 18-point template (2+1 split across halves). -/
def localBare : Finset (Finset V18) :=
  ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Fin 9)) ×ˢ
    ((Finset.univ : Finset (Fin 9)).powersetCard 2)).image
      (fun p => insert (p.1, p.2.1) (liftHalf (!p.1) p.2.2))

theorem mem_localBare_iff {B : Finset V18} :
    B ∈ localBare ↔ B.card = 3 ∧ ¬ ∃ b : Bool, ∀ p ∈ B, p.1 = b := by
  constructor
  · intro hB
    rw [localBare, mem_image] at hB
    obtain ⟨⟨b, x, P⟩, hp, rfl⟩ := hB
    dsimp only at *
    simp only [mem_product, mem_univ, true_and, mem_powersetCard] at hp
    have hnot : (b, x) ∉ liftHalf (!b) P := by
      rw [mem_liftHalf]
      rintro ⟨h, _⟩
      cases b <;> contradiction
    constructor
    · rw [card_insert_of_notMem hnot, liftHalf_card, hp.2]
    · rintro ⟨b', hb'⟩
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < P.card)
      have hb1 : b = b' := hb' (b, x) (mem_insert_self _ _)
      have hb2 : (!b) = b' := hb' (!b, y) (mem_insert_of_mem ((mem_liftHalf (!b) P (!b, y)).mpr ⟨rfl, hy⟩))
      cases b <;> cases b' <;> simp_all
  · rintro ⟨hcard, hnot⟩
    let B₀ := B.filter (fun p => p.1 = false)
    let B₁ := B.filter (fun p => p.1 = true)
    have hdisj : Disjoint B₀ B₁ := by
      rw [disjoint_left]
      intro p h0 h1
      simp only [B₀, B₁, mem_filter] at h0 h1
      exact absurd (h0.2.symm.trans h1.2) (by decide)
    have hunion : B₀ ∪ B₁ = B := by
      ext p
      simp only [B₀, B₁, mem_union, mem_filter]
      cases p.1 <;> simp
    have hsum : B₀.card + B₁.card = 3 := by
      rw [← card_union_of_disjoint hdisj, hunion, hcard]
    have h0pos : 0 < B₀.card := by
      rw [card_pos]
      by_contra h0
      rw [not_nonempty_iff_eq_empty] at h0
      apply hnot ⟨true, ?_⟩
      intro p hp
      cases hpf : p.1
      · have : p ∈ B₀ := mem_filter.mpr ⟨hp, hpf⟩
        rw [h0] at this
        exact (notMem_empty _ this).elim
      · rfl
    have h1pos : 0 < B₁.card := by
      rw [card_pos]
      by_contra h1
      rw [not_nonempty_iff_eq_empty] at h1
      apply hnot ⟨false, ?_⟩
      intro p hp
      cases hpt : p.1
      · rfl
      · have : p ∈ B₁ := mem_filter.mpr ⟨hp, hpt⟩
        rw [h1] at this
        exact (notMem_empty _ this).elim
    have hsplit : (B₀.card = 1 ∧ B₁.card = 2) ∨ (B₀.card = 2 ∧ B₁.card = 1) := by omega
    rw [localBare, mem_image]
    rcases hsplit with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
    · obtain ⟨⟨b, x⟩, hx⟩ := card_eq_one.mp hc0
      have hb : b = false := by
        have hmem : (b, x) ∈ B₀ := hx ▸ mem_singleton_self _
        exact (mem_filter.mp hmem).2
      subst hb
      refine ⟨(false, x, B₁.image Prod.snd), ?_, ?_⟩
      · simp only [mem_product, mem_univ, true_and, mem_powersetCard]
        refine ⟨subset_univ _, ?_⟩
        rw [card_image_of_injOn, hc1]
        intro p hp q hq heq
        have hp' := (mem_filter.mp hp).2
        have hq' := (mem_filter.mp hq).2
        ext <;> simp [hp', hq', heq]
      · dsimp only
        rw [← hunion, hx]
        ext p
        simp only [Bool.not_false, mem_insert, mem_liftHalf, mem_union, mem_singleton, mem_image]
        constructor
        · rintro (rfl | ⟨hp1, q, hq, hqp⟩)
          · exact Or.inl rfl
          · right
            have hq1 : q.1 = true := (mem_filter.mp hq).2
            have hpq : p = q := by ext <;> simp [hp1, hq1, hqp]
            exact hpq ▸ hq
        · rintro (rfl | hp1)
          · exact Or.inl rfl
          · right
            exact ⟨(mem_filter.mp hp1).2, p, hp1, rfl⟩
    · obtain ⟨⟨b, x⟩, hx⟩ := card_eq_one.mp hc1
      have hb : b = true := by
        have hmem : (b, x) ∈ B₁ := hx ▸ mem_singleton_self _
        exact (mem_filter.mp hmem).2
      subst hb
      refine ⟨(true, x, B₀.image Prod.snd), ?_, ?_⟩
      · simp only [mem_product, mem_univ, true_and, mem_powersetCard]
        refine ⟨subset_univ _, ?_⟩
        rw [card_image_of_injOn, hc0]
        intro p hp q hq heq
        have hp' := (mem_filter.mp hp).2
        have hq' := (mem_filter.mp hq).2
        ext <;> simp [hp', hq', heq]
      · dsimp only
        rw [← hunion, hx]
        ext p
        simp only [Bool.not_true, mem_insert, mem_liftHalf, mem_union, mem_singleton, mem_image]
        constructor
        · rintro (rfl | ⟨hp1, q, hq, hqp⟩)
          · exact Or.inr rfl
          · left
            have hq1 : q.1 = false := (mem_filter.mp hq).2
            have hpq : p = q := by ext <;> simp [hp1, hq1, hqp]
            exact hpq ▸ hq
        · rintro (hp0 | rfl)
          · right
            exact ⟨(mem_filter.mp hp0).2, p, hp0, rfl⟩
          · exact Or.inl rfl

theorem localBare_card : localBare.card = 648 := by
  have hinj : Set.InjOn (fun p : Bool × Fin 9 × Finset (Fin 9) =>
      insert (p.1, p.2.1) (liftHalf (!p.1) p.2.2))
      ↑((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Fin 9)) ×ˢ
        ((Finset.univ : Finset (Fin 9)).powersetCard 2)) := by
    rintro ⟨b₁, x₁, P₁⟩ h₁ ⟨b₂, x₂, P₂⟩ h₂ heq
    rw [mem_coe, mem_product, mem_product, mem_powersetCard] at h₁ h₂
    have hP₁ : P₁.card = 2 := h₁.2.2.2
    have hP₂ : P₂.card = 2 := h₂.2.2.2
    dsimp only at heq
    have hb : b₁ = b₂ := by
      by_contra hne
      have hb₂ : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> first | rfl | exact absurd rfl hne
      subst hb₂
      have hc := congrArg (fun X => (X.filter (fun p : V18 => p.1 = b₁)).card) heq
      dsimp only at hc
      rw [(half_filter_insert b₁ x₁ P₁).1, card_singleton] at hc
      have h2 := (half_filter_insert (!b₁) x₂ P₂).2
      rw [Bool.not_not] at h2 hc
      rw [h2, liftHalf_card, hP₂] at hc
      omega
    subst hb
    have hx : x₁ = x₂ := by
      have hc := congrArg (fun X => X.filter (fun p : V18 => p.1 = b₁)) heq
      dsimp only at hc
      rw [(half_filter_insert b₁ x₁ P₁).1, (half_filter_insert b₁ x₂ P₂).1] at hc
      exact (Prod.ext_iff.mp (singleton_injective hc)).2
    subst hx
    have hP : P₁ = P₂ := by
      have hc := congrArg (fun X => (X.filter (fun p : V18 => p.1 = !b₁)).image Prod.snd) heq
      dsimp only at hc
      rw [(half_filter_insert b₁ x₁ P₁).2, (half_filter_insert b₁ x₁ P₂).2,
        image_snd_liftHalf, image_snd_liftHalf] at hc
      exact hc
    subst hP
    rfl
  rw [localBare, card_image_of_injOn hinj]
  simp only [card_product, card_univ, Fintype.card_bool, Fintype.card_fin, card_powersetCard]
  decide

/-- Every subset of `V18` of cardinality `≤ 2` extends to a bare triple. -/
theorem pair_extends_to_bare {X : Finset V18} (hX : X.card ≤ 2) : ∃ B ∈ localBare, X ⊆ B := by
  by_cases hsame : ∃ b : Bool, ∀ p ∈ X, p.1 = b
  · obtain ⟨b, hb⟩ := hsame
    let X₀ : Finset (Fin 9) := X.image Prod.snd
    have hX₀ : X₀.card ≤ 2 := card_image_le.trans hX
    obtain ⟨P, hXP, _, hP⟩ := exists_subsuperset_card_eq (subset_univ X₀) hX₀ (by simp)
    refine ⟨insert (!b, 0) (liftHalf b P), ?_, ?_⟩
    · rw [localBare, mem_image]
      refine ⟨(!b, 0, P), ?_, by simp⟩
      simp only [mem_product, mem_univ, true_and, mem_powersetCard]
      exact ⟨subset_univ _, hP⟩
    · intro p hp
      apply mem_insert_of_mem
      rw [mem_liftHalf]
      exact ⟨hb p hp, hXP (mem_image_of_mem _ hp)⟩
  · have hcard2 : X.card = 2 := by
      by_contra hlt
      have h1 : X.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1
      · rw [card_eq_zero.mp h0] at hsame
        exact hsame ⟨false, fun _ hp => (notMem_empty _ hp).elim⟩
      · obtain ⟨p, rfl⟩ := card_eq_one.mp h1
        exact hsame ⟨p.1, fun q hq => by rw [mem_singleton.mp hq]⟩
    obtain ⟨z, hz⟩ : ((Finset.univ : Finset V18) \ X).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ X)]
      simp only [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      omega
    have hzX : z ∉ X := (mem_sdiff.mp hz).2
    refine ⟨insert z X, mem_localBare_iff.mpr ⟨by rw [card_insert_of_notMem hzX, hcard2], ?_⟩,
      subset_insert z X⟩
    rintro ⟨b, hb⟩
    exact hsame ⟨b, fun p hp => hb p (mem_insert_of_mem hp)⟩

/-- List of STS(9) system indices congruent to `c` modulo `d`. -/
def colorSystems (d : ℕ) (c : Fin d) : List (Fin 7) :=
  (List.finRange 7).filter (fun i => i.val % d = c.val)

theorem colorSystems_nonempty {d : ℕ} (hd : d ≤ 7) (c : Fin d) :
    (colorSystems d c).length ≠ 0 := by
  have hc : c.val < 7 := lt_of_lt_of_le c.isLt hd
  have hmem : (⟨c.val, hc⟩ : Fin 7) ∈ colorSystems d c := by
    simp [colorSystems, Nat.mod_eq_of_lt c.isLt]
  exact List.length_pos_of_mem hmem |>.ne'

private lemma colorSystems_length_le (d : ℕ) (c : Fin d) : (colorSystems d c).length ≤ 7 := by
  simpa [colorSystems] using (List.length_filter_le _ (List.finRange 7))

/-- System choice for apex coordinate `x : Fin 9` and color `c : Fin d`. -/
def sysChoice (d : ℕ) (hd : d ≤ 7) (c : Fin d) (x : Fin 9) : Fin 7 :=
  let L := colorSystems d c
  L[x.val % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (colorSystems_nonempty hd c)))

private lemma sysChoice_mod {d : ℕ} (hd : d ≤ 7) (c : Fin d) (x : Fin 9) :
    (sysChoice d hd c x).val % d = c.val := by
  have hmem : sysChoice d hd c x ∈ colorSystems d c := List.getElem_mem _
  simp only [colorSystems, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
  exact hmem

private lemma sysChoice_surj {d : ℕ} (hd : d ≤ 7) (c : Fin d) {i : Fin 7} (hi : i.val % d = c.val) :
    ∃ x : Fin 9, sysChoice d hd c x = i := by
  have hmem : i ∈ colorSystems d c := by
    simp [colorSystems, hi]
  obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
  have hidx9 : idx < 9 := lt_of_lt_of_le hidx ((colorSystems_length_le d c).trans (by decide))
  refine ⟨⟨idx, hidx9⟩, ?_⟩
  simp only [sysChoice, Nat.mod_eq_of_lt hidx, heq]

/-- Construct a local facet from apex `(b, x)` and a triple `T` on the opposite half. -/
def mkFacet (b : Bool) (x : Fin 9) (T : Finset (Fin 9)) : Finset V18 :=
  insert (b, x) (liftHalf (!b) T)

/-- All `216 * d` local facets of the 18-point template. -/
def localFacet (d : ℕ) (hd : d ≤ 7) : Finset (Finset V18) :=
  ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Fin 9)) ×ˢ (Finset.univ : Finset (Fin d))).biUnion
    fun p => (stsSet (sysChoice d hd p.2.2 p.2.1)).image (mkFacet p.1 p.2.1)

/-- The marked triple inside a local set `F` (the 3-element side when one side has card 3). -/
def localMark (F : Finset V18) : Finset V18 :=
  if (F.filter (fun p => p.1 = false)).card = 3 then
    F.filter (fun p => p.1 = false)
  else
    F.filter (fun p => p.1 = true)

/-- The STS(9) index of a marked triple (or `0` if none). -/
noncomputable def tripleSys (M : Finset V18) : Fin 7 :=
  open Classical in
  if h : ∃ i : Fin 7, M.image Prod.snd ∈ stsSet i then h.choose else 0

/-- The color of a local facet, determined solely by `localMark F`. -/
noncomputable def localColor (d : ℕ) (hd0 : 0 < d) (F : Finset V18) : Fin d :=
  ⟨(tripleSys (localMark F)).val % d, Nat.mod_lt _ hd0⟩

private lemma mkFacet_split (b : Bool) (x : Fin 9) (T : Finset (Fin 9)) :
    (mkFacet b x T).filter (fun p => p.1 = b) = {(b, x)} ∧
    (mkFacet b x T).filter (fun p => p.1 = !b) = liftHalf (!b) T :=
  half_filter_insert b x T

private lemma mkFacet_card {b : Bool} {x : Fin 9} {T : Finset (Fin 9)} (hT : T.card = 3) :
    (mkFacet b x T).card = 4 := by
  have hnot : (b, x) ∉ liftHalf (!b) T := by
    rw [mem_liftHalf]
    rintro ⟨h, _⟩
    cases b <;> contradiction
  rw [mkFacet, card_insert_of_notMem hnot, liftHalf_card, hT]

private lemma localMark_mkFacet {b : Bool} {x : Fin 9} {T : Finset (Fin 9)} (hT : T.card = 3) :
    localMark (mkFacet b x T) = liftHalf (!b) T := by
  obtain ⟨hb1, hb3⟩ := mkFacet_split b x T
  have h3 : (liftHalf (!b) T).card = 3 := by rw [liftHalf_card, hT]
  cases b <;> simp only [localMark, Bool.not_false, Bool.not_true] at *
  · have hc1 : ((mkFacet false x T).filter (fun p => p.1 = false)).card = 1 := by
      rw [hb1, card_singleton]
    rw [if_neg (by omega), hb3]
  · have hc3 : ((mkFacet true x T).filter (fun p => p.1 = false)).card = 3 := by
      rw [hb3, h3]
    rw [if_pos hc3, hb3]

private lemma tripleSys_liftHalf {b : Bool} {i : Fin 7} {T : Finset (Fin 9)} (hT : T ∈ stsSet i) :
    tripleSys (liftHalf b T) = i := by
  classical
  rw [tripleSys]
  have hex : ∃ j : Fin 7, (liftHalf b T).image Prod.snd ∈ stsSet j := by
    rw [image_snd_liftHalf]
    exact ⟨i, hT⟩
  rw [dif_pos hex]
  have hs : T ∈ stsSet hex.choose := by
    simpa only [image_snd_liftHalf] using hex.choose_spec
  exact stsSet_disjoint hs hT

private lemma localColor_mkFacet {d : ℕ} (hd0 : 0 < d) (hd7 : d ≤ 7)
    (b : Bool) (x : Fin 9) (c : Fin d) {T : Finset (Fin 9)}
    (hT : T ∈ stsSet (sysChoice d hd7 c x)) :
    localColor d hd0 (mkFacet b x T) = c := by
  unfold localColor
  ext
  dsimp only
  rw [localMark_mkFacet (mem_stsSet_card hT), tripleSys_liftHalf hT]
  exact sysChoice_mod hd7 c x

private lemma mem_localFacet_iff {d : ℕ} {hd7 : d ≤ 7} {F : Finset V18} :
    F ∈ localFacet d hd7 ↔
      ∃ (b : Bool) (x : Fin 9) (c : Fin d) (T : Finset (Fin 9)),
        T ∈ stsSet (sysChoice d hd7 c x) ∧ F = mkFacet b x T := by
  rw [localFacet, mem_biUnion]
  constructor
  · rintro ⟨⟨b, x, c⟩, _, hF⟩
    rw [mem_image] at hF
    obtain ⟨T, hT, rfl⟩ := hF
    exact ⟨b, x, c, T, hT, rfl⟩
  · rintro ⟨b, x, c, T, hT, rfl⟩
    refine ⟨(b, x, c), mem_univ _, ?_⟩
    rw [mem_image]
    exact ⟨T, hT, rfl⟩

private lemma mkFacet_inj {b₁ b₂ : Bool} {x₁ x₂ : Fin 9} {T₁ T₂ : Finset (Fin 9)}
    (h1 : T₁.card = 3) (h2 : T₂.card = 3) (heq : mkFacet b₁ x₁ T₁ = mkFacet b₂ x₂ T₂) :
    b₁ = b₂ ∧ x₁ = x₂ ∧ T₁ = T₂ := by
  have hb : b₁ = b₂ := by
    by_contra hne
    have hb₂ : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> first | rfl | exact absurd rfl hne
    subst hb₂
    have hc := congrArg (fun S => (S.filter (fun p : V18 => p.1 = b₁)).card) heq
    dsimp only at hc
    rw [(mkFacet_split b₁ x₁ T₁).1, card_singleton] at hc
    have hs := (mkFacet_split (!b₁) x₂ T₂).2
    rw [Bool.not_not] at hs
    rw [hs, liftHalf_card, h2] at hc
    omega
  subst hb
  have hx : x₁ = x₂ := by
    have hc := congrArg (fun S => S.filter (fun p : V18 => p.1 = b₁)) heq
    dsimp only at hc
    rw [(mkFacet_split b₁ x₁ T₁).1, (mkFacet_split b₁ x₂ T₂).1] at hc
    exact (Prod.ext_iff.mp (singleton_injective hc)).2
  subst hx
  have hm := congrArg localMark heq
  rw [localMark_mkFacet h1, localMark_mkFacet h2] at hm
  have hT : T₁ = T₂ := by
    have := congrArg (fun S => S.image Prod.snd) hm
    dsimp only at this
    simpa only [image_snd_liftHalf] using this
  exact ⟨rfl, rfl, hT⟩

theorem localFacet_card (d : ℕ) (hd : d ≤ 7) : (localFacet d hd).card = 216 * d := by
  let S := (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Fin 9)) ×ˢ (Finset.univ : Finset (Fin d))
  have hdisj : Set.PairwiseDisjoint (S : Set (Bool × Fin 9 × Fin d))
      (fun p => (stsSet (sysChoice d hd p.2.2 p.2.1)).image (mkFacet p.1 p.2.1)) := by
    rintro ⟨b₁, x₁, c₁⟩ _ ⟨b₂, x₂, c₂⟩ _ hne
    rw [Function.onFun, disjoint_left]
    intro F hF₁ hF₂
    rw [mem_image] at hF₁ hF₂
    obtain ⟨T₁, hT₁, rfl⟩ := hF₁
    obtain ⟨T₂, hT₂, heq⟩ := hF₂
    obtain ⟨hb, hx, hTeq⟩ := mkFacet_inj (mem_stsSet_card hT₂) (mem_stsSet_card hT₁) heq
    subst hb hx hTeq
    have hsys := stsSet_disjoint hT₂ hT₁
    have hc : c₁ = c₂ := by
      ext
      have hmod := congrArg (fun i : Fin 7 => i.val % d) hsys
      simpa [sysChoice_mod] using hmod.symm
    subst hc
    exact hne rfl
  rw [localFacet, card_biUnion hdisj]
  have hterm : ∀ p ∈ S, ((stsSet (sysChoice d hd p.2.2 p.2.1)).image (mkFacet p.1 p.2.1)).card = 12 := by
    intro p _
    rw [card_image_of_injOn, stsSet_card]
    intro T₁ hT₁ T₂ hT₂ heq
    exact (mkFacet_inj (mem_stsSet_card (mem_coe.mp hT₁)) (mem_stsSet_card (mem_coe.mp hT₂)) heq).2.2
  rw [sum_congr rfl hterm, sum_const]
  simp [S, card_product]
  ring

theorem localFacet_pos (d : ℕ) (hd0 : 0 < d) (hd7 : d ≤ 7) : 0 < (localFacet d hd7).card := by
  rw [localFacet_card d hd7]
  omega

theorem localFacet_mem_card {d : ℕ} {hd : d ≤ 7} {F : Finset V18} (hF : F ∈ localFacet d hd) :
    F.card = 4 := by
  obtain ⟨_, _, _, _, hT, rfl⟩ := mem_localFacet_iff.mp hF
  exact mkFacet_card (mem_stsSet_card hT)

theorem localMark_card {d : ℕ} {hd : d ≤ 7} {F : Finset V18} (hF : F ∈ localFacet d hd) :
    (localMark F).card = 3 := by
  obtain ⟨b, x, _, T, hT, rfl⟩ := mem_localFacet_iff.mp hF
  rw [localMark_mkFacet (mem_stsSet_card hT), liftHalf_card, mem_stsSet_card hT]

theorem localMark_sub {d : ℕ} {hd : d ≤ 7} {F : Finset V18} (hF : F ∈ localFacet d hd) :
    localMark F ⊆ F := by
  obtain ⟨b, x, _, T, hT, rfl⟩ := mem_localFacet_iff.mp hF
  rw [localMark_mkFacet (mem_stsSet_card hT), mkFacet]
  exact subset_insert _ _

theorem localMark_same_side {d : ℕ} {hd : d ≤ 7} {F : Finset V18} (hF : F ∈ localFacet d hd) :
    ∃ b : Bool, ∀ p ∈ localMark F, p.1 = b := by
  obtain ⟨b, x, _, T, hT, rfl⟩ := mem_localFacet_iff.mp hF
  rw [localMark_mkFacet (mem_stsSet_card hT)]
  exact ⟨!b, fun p hp => (mem_liftHalf (!b) _ p).mp hp |>.1⟩

theorem local_mark_color_agree {d : ℕ} (hd0 : 0 < d) (hd7 : d ≤ 7) {F G : Finset V18}
    (hF : F ∈ localFacet d hd7) (hG : G ∈ localFacet d hd7) (hsub : localMark G ⊆ F) :
    localColor d hd0 G = localColor d hd0 F := by
  obtain ⟨bF, xF, _, TF, hTF, rfl⟩ := mem_localFacet_iff.mp hF
  obtain ⟨bG, hbG⟩ := localMark_same_side hG
  have hmG_card : (localMark G).card = 3 := localMark_card hG
  have hnot : bG ≠ bF := by
    rintro rfl
    have hsub1 : localMark G ⊆ (mkFacet bG xF TF).filter (fun p => p.1 = bG) := by
      intro p hp
      exact mem_filter.mpr ⟨hsub hp, hbG p hp⟩
    rw [(mkFacet_split bG xF TF).1] at hsub1
    have hle := card_le_card hsub1
    rw [hmG_card, card_singleton] at hle
    omega
  have hbg_eq : bG = !bF := by cases bG <;> cases bF <;> simp_all
  have hsub3 : localMark G ⊆ localMark (mkFacet bF xF TF) := by
    rw [localMark_mkFacet (mem_stsSet_card hTF), ← (mkFacet_split bF xF TF).2]
    intro p hp
    exact mem_filter.mpr ⟨hsub hp, (hbG p hp).trans hbg_eq⟩
  have h3 : (localMark (mkFacet bF xF TF)).card = 3 := by
    rw [localMark_mkFacet (mem_stsSet_card hTF), liftHalf_card, mem_stsSet_card hTF]
  have heq : localMark G = localMark (mkFacet bF xF TF) :=
    eq_of_subset_of_card_le hsub3 (by rw [hmG_card, h3])
  simp only [localColor, heq]

theorem local_bare_unmarked {d : ℕ} {hd7 : d ≤ 7} {B F : Finset V18}
    (hB : B ∈ localBare) (hF : F ∈ localFacet d hd7) : ¬ localMark F ⊆ B := by
  intro hsub
  have heq : localMark F = B :=
    eq_of_subset_of_card_le hsub (by rw [localMark_card hF, (mem_localBare_iff.mp hB).1])
  obtain ⟨b, hb⟩ := localMark_same_side hF
  rw [heq] at hb
  exact (mem_localBare_iff.mp hB).2 ⟨b, hb⟩

theorem local_small {d : ℕ} (hd0 : 0 < d) (hd7 : d ≤ 7) (X : Finset V18) (hX : X.card ≤ 3) :
    (∃ B ∈ localBare, X ⊆ B) ∨ (∃ F ∈ localFacet d hd7, X = localMark F) := by
  by_cases h2 : X.card ≤ 2
  · left
    exact pair_extends_to_bare h2
  · have h3 : X.card = 3 := by omega
    by_cases hsame : ∃ b : Bool, ∀ p ∈ X, p.1 = b
    · right
      obtain ⟨b, hb⟩ := hsame
      let T : Finset (Fin 9) := X.image Prod.snd
      have hTcard : T.card = 3 := by
        dsimp only [T]
        rw [card_image_of_injOn, h3]
        intro p hp q hq heq
        ext <;> simp [hb p hp, hb q hq, heq]
      have hXT : X = liftHalf b T := by
        ext p
        rw [mem_liftHalf]
        constructor
        · intro hp
          exact ⟨hb p hp, mem_image_of_mem _ hp⟩
        · rintro ⟨hpb, hpT⟩
          obtain ⟨q, hq, hqp⟩ := mem_image.mp hpT
          have hqb : q.1 = b := hb q hq
          rwa [show p = q by ext <;> simp [hpb, hqb, hqp]]
      obtain ⟨i, hi⟩ := stsSet_cover hTcard
      let c : Fin d := ⟨i.val % d, Nat.mod_lt _ hd0⟩
      obtain ⟨x, hx⟩ := sysChoice_surj hd7 c (i := i) rfl
      refine ⟨mkFacet (!b) x T, mem_localFacet_iff.mpr ⟨!b, x, c, T, hx ▸ hi, rfl⟩, ?_⟩
      rw [localMark_mkFacet hTcard, Bool.not_not, hXT]
    · left
      exact ⟨X, mem_localBare_iff.mpr ⟨h3, hsame⟩, Subset.rfl⟩

theorem local_no_five {d : ℕ} (hd7 : d ≤ 7) {Y : Finset V18} (hY : Y.card = 5) :
    ∃ U ⊆ Y, U.card = 4 ∧ U ∉ localFacet d hd7 := by
  have facet_sides : ∀ F ∈ localFacet d hd7,
      (F.filter (fun p => p.1 = false)).card = 1 ∨
      (F.filter (fun p => p.1 = false)).card = 3 := by
    intro F hF
    obtain ⟨b, x, _, T, hT, rfl⟩ := mem_localFacet_iff.mp hF
    obtain ⟨h1, h3⟩ := mkFacet_split b x T
    cases b
    · left; rw [h1, card_singleton]
    · right; simp only [Bool.not_true] at h3; rw [h3, liftHalf_card, mem_stsSet_card hT]
  let Y₀ := Y.filter (fun p => p.1 = false)
  let Y₁ := Y.filter (fun p => p.1 = true)
  have hdisj : Disjoint Y₀ Y₁ := by
    rw [disjoint_left]
    intro p h0 h1
    simp only [Y₀, Y₁, mem_filter] at h0 h1
    exact absurd (h0.2.symm.trans h1.2) (by decide)
  have hunion : Y₀ ∪ Y₁ = Y := by
    ext p
    simp only [Y₀, Y₁, mem_union, mem_filter]
    cases p.1 <;> simp
  have hsum : Y₀.card + Y₁.card = 5 := by
    rw [← card_union_of_disjoint hdisj, hunion, hY]
  by_cases h04 : 4 ≤ Y₀.card
  · obtain ⟨U, hUY₀, hU4⟩ := exists_subset_card_eq h04
    have hU0 : (U.filter (fun p => p.1 = false)).card = 4 := by
      have : U.filter (fun p => p.1 = false) = U := by
        rw [filter_eq_self]
        intro p hp
        exact (mem_filter.mp (hUY₀ hp)).2
      rw [this, hU4]
    refine ⟨U, hUY₀.trans (filter_subset _ _), hU4, fun hmem => ?_⟩
    rcases facet_sides U hmem with h | h <;> omega
  · by_cases h14 : 4 ≤ Y₁.card
    · obtain ⟨U, hUY₁, hU4⟩ := exists_subset_card_eq h14
      have hU0 : (U.filter (fun p => p.1 = false)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro p hp hpf
        have hp1 : p.1 = true := (mem_filter.mp (hUY₁ hp)).2
        simp_all
      refine ⟨U, hUY₁.trans (filter_subset _ _), hU4, fun hmem => ?_⟩
      rcases facet_sides U hmem with h | h <;> omega
    · have h02 : 2 ≤ Y₀.card := by omega
      have h12 : 2 ≤ Y₁.card := by omega
      obtain ⟨A, hAY₀, hA2⟩ := exists_subset_card_eq h02
      obtain ⟨B, hBY₁, hB2⟩ := exists_subset_card_eq h12
      have hABdisj : Disjoint A B := hdisj.mono hAY₀ hBY₁
      let U := A ∪ B
      have hUsub : U ⊆ Y := union_subset (hAY₀.trans (filter_subset _ _)) (hBY₁.trans (filter_subset _ _))
      have hU4 : U.card = 4 := by
        rw [card_union_of_disjoint hABdisj, hA2, hB2]
      have hUf : U.filter (fun p => p.1 = false) = A := by
        ext p
        simp only [U, mem_filter, mem_union]
        constructor
        · rintro ⟨hpA | hpB, hpf⟩
          · exact hpA
          · have hp1 : p.1 = true := (mem_filter.mp (hBY₁ hpB)).2
            simp_all
        · intro hpA
          exact ⟨Or.inl hpA, (mem_filter.mp (hAY₀ hpA)).2⟩
      have hU0 : (U.filter (fun p => p.1 = false)).card = 2 := by rw [hUf, hA2]
      refine ⟨U, hUsub, hU4, fun hmem => ?_⟩
      rcases facet_sides U hmem with h | h <;> omega

theorem local_rainbow {d : ℕ} (hd0 : 0 < d) (hd7 : d ≤ 7) {B : Finset V18}
    (hB : B ∈ localBare) (c : Fin d) :
    ∃ F ∈ localFacet d hd7, B ⊆ F ∧ localColor d hd0 F = c := by
  rw [localBare, mem_image] at hB
  obtain ⟨⟨b, x, P⟩, hp, rfl⟩ := hB
  dsimp only
  have hP : P.card = 2 := (mem_powersetCard.mp (mem_product.mp (mem_product.mp hp).2).2).2
  obtain ⟨T, ⟨hT, hPT⟩, _⟩ := stsSet_pair_unique (sysChoice d hd7 c x) hP
  refine ⟨mkFacet b x T, mem_localFacet_iff.mpr ⟨b, x, c, T, hT, rfl⟩, ?_,
    localColor_mkFacet hd0 hd7 b x c hT⟩
  intro p hpB
  rcases mem_insert.mp hpB with rfl | hpP
  · exact mem_insert_self _ _
  · apply mem_insert_of_mem
    rw [mem_liftHalf] at hpP ⊢
    exact ⟨hpP.1, hPT hpP.2⟩

end InfiniteGeometricExtremizers.Local18
