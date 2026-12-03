module

public import Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Arithmetic Obstruction on the Minimum Palette

Proves Theorem 4 (`steiner_minimum_palette_forces_prime`): if a Steiner system
`S(s - 2, s - 1, 2s - 2)` exists (`s ≥ 2`), then `Nat.Prime s`.

The proof counts blocks through a fixed `((s - 2) - i)`-subset to show
`(i + 1) ∣ Nat.choose (s + i) i` for `0 ≤ i ≤ s - 2`, and specializes to `i = p - 1`
for a proper prime factor `p ∣ s`, where `Nat.choose (s + p - 1) (p - 1) ≡ 1 [MOD p]`.
-/

@[expose] public section

namespace ExtremizerRigidity

private lemma prod_range_mul_choose (s k : ℕ) :
    (∏ j ∈ Finset.range k, (j + 1)) * Nat.choose (s + k) k =
      ∏ j ∈ Finset.range k, (s + j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
    have hch : (k + 1) * Nat.choose (s + (k + 1)) (k + 1) =
        (s + k + 1) * Nat.choose (s + k) k := by
      have h := Nat.add_one_mul_choose_eq (s + k) k
      rw [show s + (k + 1) = s + k + 1 by omega, mul_comm (k + 1)]
      exact h.symm
    rw [hch, ← mul_assoc, mul_comm (∏ j ∈ Finset.range k, (j + 1)) (s + k + 1),
      mul_assoc, ih, mul_comm]

private lemma prod_range_add_mod (s p k : ℕ) (hdvd : p ∣ s) :
    (∏ j ∈ Finset.range k, (s + j + 1)) % p =
      (∏ j ∈ Finset.range k, (j + 1)) % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.mul_mod, ih]
    have hlast : (s + k + 1) % p = (k + 1) % p := by
      obtain ⟨q, rfl⟩ := hdvd
      rw [show p * q + k + 1 = p * q + (k + 1) by omega]
      simp [Nat.add_mod]
    rw [hlast, ← Nat.mul_mod]

private lemma not_dvd_prod_range {p k : ℕ} (hp : Nat.Prime p) (hk : k < p) :
    ¬ p ∣ ∏ j ∈ Finset.range k, (j + 1) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact hp.not_dvd_one
  | succ k ih =>
    rw [Finset.prod_range_succ]
    intro hdiv
    rcases hp.dvd_mul.mp hdiv with h1 | h2
    · exact ih (by omega) h1
    · have hle := Nat.le_of_dvd (by omega) h2
      omega

private lemma not_dvd_choose_add_pred {p s : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ s) :
    ¬ p ∣ Nat.choose (s + (p - 1)) (p - 1) := by
  intro hdiv
  have hmul : p ∣ (∏ j ∈ Finset.range (p - 1), (j + 1)) * Nat.choose (s + (p - 1)) (p - 1) :=
    dvd_mul_of_dvd_right hdiv _
  rw [prod_range_mul_choose] at hmul
  have hmod : (∏ j ∈ Finset.range (p - 1), (j + 1)) % p = 0 := by
    rw [← prod_range_add_mod s p (p - 1) hdvd]
    exact Nat.dvd_iff_mod_eq_zero.mp hmul
  have hdvd_prod : p ∣ ∏ j ∈ Finset.range (p - 1), (j + 1) :=
    Nat.dvd_iff_mod_eq_zero.mpr hmod
  have hp2 : 2 ≤ p := hp.two_le
  exact not_dvd_prod_range hp (by omega) hdvd_prod

open Classical in
private lemma powersetCard_filter_subset_card {α : Type} [DecidableEq α]
    {E K : Finset α} (hKE : K ⊆ E) {t i : ℕ} (ht : K.card + i = t) :
    ((E.powersetCard t).filter (fun T => K ⊆ T)).card = Nat.choose (E.card - K.card) i := by
  have hbij : ((E.powersetCard t).filter (fun T => K ⊆ T)) =
      ((E \ K).powersetCard i).image (fun S => K ∪ S) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨hTE, hTc⟩, hKT⟩
      refine ⟨T \ K, ⟨Finset.sdiff_subset_sdiff hTE Finset.Subset.rfl, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hKT, hTc, ← ht]
        omega
      · exact Finset.union_sdiff_of_subset hKT
    · rintro ⟨S, ⟨hSEK, hSc⟩, rfl⟩
      have hSE : S ⊆ E := hSEK.trans Finset.sdiff_subset
      have hdisj : Disjoint K S :=
        Finset.disjoint_left.mpr fun x hxK hxS => (Finset.mem_sdiff.mp (hSEK hxS)).2 hxK
      refine ⟨⟨Finset.union_subset hKE hSE, ?_⟩, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hSc, ht]
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hKE]
  · intro S₁ hS₁ S₂ hS₂ hEq
    have hS₁d : Disjoint K S₁ := by
      have hsub := (Finset.mem_powersetCard.mp hS₁).1
      exact Finset.disjoint_left.mpr fun x hxK hxS => (Finset.mem_sdiff.mp (hsub hxS)).2 hxK
    have hS₂d : Disjoint K S₂ := by
      have hsub := (Finset.mem_powersetCard.mp hS₂).1
      exact Finset.disjoint_left.mpr fun x hxK hxS => (Finset.mem_sdiff.mp (hsub hxS)).2 hxK
    calc
      S₁ = (K ∪ S₁) \ K := (Finset.union_sdiff_cancel_left hS₁d).symm
      _ = (K ∪ S₂) \ K := by dsimp only at hEq; rw [hEq]
      _ = S₂ := Finset.union_sdiff_cancel_left hS₂d

open Classical in
private lemma steiner_block_count_mul {α : Type} [DecidableEq α]
    {s i : ℕ} (hs : 2 ≤ s) (hi : i ≤ s - 2)
    {E : Finset α} (hE : E.card = 2 * s - 2)
    {ℬ : Finset (Finset α)} (hℬ : IsSteinerSystem (s - 2) (s - 1) E ℬ) :
    ∃ K ⊆ E, K.card = (s - 2) - i ∧
      (i + 1) * (ℬ.filter (fun B => K ⊆ B)).card = Nat.choose (s + i) i := by
  have hKle : (s - 2) - i ≤ E.card := by rw [hE]; omega
  obtain ⟨K, hKE, hKc⟩ := Finset.exists_subset_card_eq hKle
  refine ⟨K, hKE, hKc, ?_⟩
  set Ts := (E.powersetCard (s - 2)).filter (fun T => K ⊆ T)
  set P := (Ts ×ˢ ℬ).filter (fun p => p.1 ⊆ p.2)
  have hP1 : P.card = ∑ T ∈ Ts, (P.filter (fun p => p.1 = T)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hP1_eval : P.card = Nat.choose (s + i) i := by
    rw [hP1]
    have hfib1 : ∀ T ∈ Ts, (P.filter (fun p => p.1 = T)).card = 1 := by
      intro T hT
      have hTE := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
      have hTc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
      obtain ⟨B₀, ⟨hB₀mem, hTB₀⟩, hB₀uniq⟩ := hℬ.2 T hTE hTc
      have hsingleton : P.filter (fun p => p.1 = T) = {(T, B₀)} := by
        ext ⟨T', B'⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.ext_iff]
        constructor
        · rintro ⟨⟨⟨_, hB'⟩, hT'B'⟩, rfl⟩
          exact ⟨rfl, hB₀uniq B' ⟨hB', hT'B'⟩⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨⟨hT, hB₀mem⟩, hTB₀⟩, rfl⟩
      rw [hsingleton, Finset.card_singleton]
    rw [Finset.sum_congr rfl hfib1, Finset.sum_const, smul_eq_mul, mul_one]
    have ht : K.card + i = s - 2 := by rw [hKc]; omega
    rw [powersetCard_filter_subset_card hKE ht, hE, hKc]
    have hsub : 2 * s - 2 - (s - 2 - i) = s + i := by omega
    rw [hsub]
  have hP2 : P.card = ∑ B ∈ ℬ, (P.filter (fun p => p.2 = B)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd)]
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have hP2_eval : P.card = (i + 1) * (ℬ.filter (fun B => K ⊆ B)).card := by
    rw [hP2]
    have hsplit : ∑ B ∈ ℬ, (P.filter (fun p => p.2 = B)).card =
        ∑ B ∈ ℬ.filter (fun B => K ⊆ B), (P.filter (fun p => p.2 = B)).card := by
      rw [← Finset.sum_filter_add_sum_filter_not ℬ (fun B => K ⊆ B)]
      have hzero : ∑ B ∈ ℬ.filter (fun B => ¬ K ⊆ B), (P.filter (fun p => p.2 = B)).card = 0 := by
        refine Finset.sum_eq_zero fun B hB => ?_
        have hnKB : ¬ K ⊆ B := (Finset.mem_filter.mp hB).2
        have hemp : P.filter (fun p => p.2 = B) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ⟨T, B'⟩ hp
          simp only [P, Ts, Finset.mem_filter, Finset.mem_product] at hp
          rcases hp with ⟨⟨⟨⟨_, hKT⟩, _⟩, hTB'⟩, rfl⟩
          exact hnKB (hKT.trans hTB')
        rw [hemp, Finset.card_empty]
      rw [hzero, add_zero]
    rw [hsplit]
    have hfib2 : ∀ B ∈ ℬ.filter (fun B => K ⊆ B),
        (P.filter (fun p => p.2 = B)).card = i + 1 := by
      intro B hB
      have hBm : B ∈ ℬ := (Finset.mem_filter.mp hB).1
      have hKB : K ⊆ B := (Finset.mem_filter.mp hB).2
      have hBE : B ⊆ E := (hℬ.1 B hBm).1
      have hBc : B.card = s - 1 := (hℬ.1 B hBm).2
      have hmap : P.filter (fun p => p.2 = B) =
          ((B.powersetCard (s - 2)).filter (fun T => K ⊆ T)).image (fun T => (T, B)) := by
        ext ⟨T, B'⟩
        simp only [P, Ts, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨⟨⟨_, hTc⟩, hKT⟩, _⟩, hTB'⟩, rfl⟩
          exact ⟨T, ⟨⟨hTB', hTc⟩, hKT⟩, rfl⟩
        · rintro ⟨T', ⟨⟨hT'B, hT'c⟩, hKT'⟩, hEq⟩
          obtain ⟨hT'eq, hBeq⟩ := Prod.ext_iff.mp hEq
          dsimp only at hT'eq hBeq
          subst hT'eq; subst hBeq
          exact ⟨⟨⟨⟨⟨hT'B.trans hBE, hT'c⟩, hKT'⟩, hBm⟩, hT'B⟩, rfl⟩
      rw [hmap, Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.mp h).1)]
      have ht : K.card + i = s - 2 := by rw [hKc]; omega
      rw [powersetCard_filter_subset_card hKB ht, hBc, hKc]
      have hsub : s - 1 - (s - 2 - i) = i + 1 := by omega
      rw [hsub]
      simp
    rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]
  exact hP2_eval.symm.trans hP1_eval

theorem steiner_minimum_palette_forces_prime {α : Type} [DecidableEq α]
    (s : ℕ) (hs : 2 ≤ s) (E : Finset α) (hE : E.card = 2 * s - 2)
    (ℬ : Finset (Finset α)) (hℬ : IsSteinerSystem (s - 2) (s - 1) E ℬ) :
    Nat.Prime s := by
  by_contra hnot
  set p := s.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hdvd : p ∣ s := Nat.minFac_dvd s
  have hpne : p ≠ s := fun heq => hnot (heq ▸ hp)
  have hplt : p < s := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hpne
  have hp2 : 2 ≤ p := hp.two_le
  have hi : p - 1 ≤ s - 2 := by omega
  obtain ⟨K, _, _, hmul⟩ := steiner_block_count_mul hs hi hE hℬ
  have hp_eq : p - 1 + 1 = p := by omega
  rw [hp_eq] at hmul
  exact not_dvd_choose_add_pred hp hdvd ⟨_, hmul.symm⟩

end ExtremizerRigidity
