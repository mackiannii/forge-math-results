module

public import Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Elliptic Paraboloid Construction and Operation GHOST Seed for Erdős #600(ii)

Unconditionally proves:
1. `elliptic_paraboloid_3ap_free`: for every odd prime `p` and non-square `ε : ZMod p`,
   the elliptic paraboloid `P_p = {(x, y, x^2 - ε y^2) : x, y ∈ ZMod p} ⊆ (ZMod p)^3`
   has cardinality `p^2` and is 3-AP-free.
2. `elliptic_paraboloid_sum_multiplicity`: every `w ∈ (ZMod p)^3 \ 2 P_p` satisfies
   `r_{P_p + P_p}(w) = p + 1`.
3. `elliptic_paraboloid_twominus_multiplicity`: every `w ∉ P_p` satisfies
   `r_{2 P_p - P_p}(w) = p + 1`.
4. `ghost_seed_101_properties`: the concrete 15-element Operation GHOST seed `B_{101} ⊆ ZMod 101`
   is 3-AP-free and admits two vertex-disjoint distinct-element triples for every `t ≠ 0`
   (`a + b - 2c = t`) and every `t` (`a + b - c = t`), proved via kernel `decide` without
   `native_decide`.
-/

@[expose] public section

namespace Erdos600GlobalExtremality

section GhostSeed101

private def ghostElem : Fin 15 → ZMod 101
  | 0 => 7
  | 1 => 18
  | 2 => 20
  | 3 => 27
  | 4 => 37
  | 5 => 42
  | 6 => 49
  | 7 => 51
  | 8 => 55
  | 9 => 58
  | 10 => 62
  | 11 => 70
  | 12 => 72
  | 13 => 76
  | 14 => 81

private def ghostWitnessTwoList :
    List (Fin 15 × Fin 15 × Fin 15 × Fin 15 × Fin 15 × Fin 15) :=
  [ (0,1,2,3,4,5), (0,4,12,1,14,6), (0,1,10,3,6,4), (0,11,4,2,14,6), (0,2,10,1,4,13),
    (0,4,11,1,3,2), (0,5,12,1,3,11), (0,7,13,5,14,9), (0,4,1,2,3,11), (0,5,2,4,11,6),
    (0,1,9,2,7,14), (0,3,10,2,5,13), (0,2,9,1,4,12), (0,5,1,3,4,13), (0,9,13,1,11,4),
    (0,7,12,1,2,10), (0,1,8,2,11,4), (0,6,11,1,5,12), (0,2,8,1,7,13), (0,3,9,1,10,14),
    (0,6,1,2,7,13), (0,4,10,1,5,11), (0,7,1,2,13,4), (0,8,11,1,2,9), (0,1,7,2,3,10),
    (0,3,8,1,9,13), (0,2,7,1,10,3), (1,6,2,3,7,13), (0,1,6,2,7,12), (0,4,9,1,2,8),
    (0,2,6,1,3,9), (1,3,0,2,10,13), (1,4,10,2,3,9), (0,3,7,1,8,2), (0,5,9,1,8,11),
    (0,4,8,2,7,1), (1,3,8,4,5,12), (0,3,6,1,2,7), (2,3,8,4,10,14), (0,8,10,1,12,13),
    (0,5,8,1,4,9), (0,6,9,1,10,11), (0,1,5,2,4,9), (0,4,7,2,10,11), (0,2,5,1,3,7),
    (0,14,12,1,5,9), (1,4,8,2,3,7), (0,4,6,2,5,9), (0,5,7,1,3,6), (0,7,8,3,4,9),
    (1,8,10,2,3,6), (0,3,5,1,12,11), (0,1,4,2,8,10), (1,6,0,2,5,8), (0,2,4,1,7,9),
    (0,6,7,1,2,5), (0,9,8,1,14,12), (2,7,0,3,14,13), (1,4,6,2,14,12), (1,5,7,3,8,10),
    (0,10,8,1,14,11), (0,3,4,2,5,7), (0,11,9,1,3,5), (1,5,6,3,4,7), (0,9,7,2,3,5),
    (0,1,14,2,5,6), (1,6,7,8,10,13), (0,2,14,1,9,8), (0,9,6,3,5,7), (2,9,8,3,14,11),
    (0,12,8,5,7,10), (1,10,8,3,9,0), (0,1,3,4,9,10), (0,6,5,1,11,9), (0,2,3,4,13,11),
    (0,1,13,2,11,9), (0,5,4,1,8,6), (0,2,13,4,6,8), (0,12,7,1,2,14), (0,8,5,1,9,6),
    (0,11,6,3,10,8), (1,12,8,2,9,6), (0,9,5,4,14,1), (0,1,12,5,14,2), (0,3,13,1,6,5),
    (0,2,12,1,3,14), (0,1,2,4,9,8), (0,1,11,2,3,14), (1,2,13,3,9,6), (0,2,11,1,12,7),
    (1,8,5,4,13,10), (0,4,3,1,11,6), (0,2,1,3,10,6), (1,9,5,2,11,6), (0,4,13,6,14,1),
    (0,3,2,1,4,14), (0,3,11,1,2,12), (1,10,5,2,3,13), (0,7,14,4,9,6), (0,3,1,2,10,5),
    (0,13,5,1,2,11) ]

private def ghostWitnessOneList :
    List (Fin 15 × Fin 15 × Fin 15 × Fin 15 × Fin 15 × Fin 15) :=
  [ (0,2,3,1,4,8), (0,6,8,1,2,4), (0,4,5,2,9,13), (0,7,8,1,3,5), (0,8,9,1,4,7),
    (0,1,2,4,6,14), (1,4,6,2,9,12), (1,7,10,2,5,8), (1,3,4,2,9,11), (0,2,1,3,4,8),
    (0,9,8,1,10,11), (0,8,7,1,2,3), (0,5,4,1,6,8), (0,8,6,1,4,5), (0,3,2,1,7,8),
    (0,11,10,1,8,9), (0,3,1,2,7,8), (0,4,3,2,8,9), (0,10,7,2,11,12), (0,6,4,3,10,11),
    (0,8,5,1,7,6), (0,7,4,1,9,8), (0,5,3,1,8,7), (0,9,5,1,14,13), (0,4,2,1,8,6),
    (0,8,4,1,3,2), (0,4,1,2,8,6), (0,10,5,1,9,6), (0,9,4,1,12,10), (0,5,2,1,10,7),
    (0,12,6,1,11,9), (0,5,1,2,10,7), (0,10,4,1,12,9), (0,14,8,1,5,3), (0,13,6,1,9,5),
    (0,8,3,1,4,2), (0,6,2,1,8,4), (0,12,5,1,11,7), (0,6,1,2,8,4), (0,14,6,1,9,4),
    (0,7,1,2,10,5), (0,13,5,1,12,6), (0,8,2,1,7,3), (1,10,4,2,12,6), (0,8,1,2,7,3),
    (0,1,14,2,10,4), (0,13,4,1,8,3), (0,2,14,3,10,5), (1,4,0,2,8,3), (0,10,2,1,9,3),
    (0,1,13,2,12,5), (0,10,1,2,9,3), (0,2,13,3,10,4), (1,5,0,2,11,4), (0,1,12,2,13,5),
    (2,5,0,4,13,9), (0,1,11,3,6,2), (0,11,2,1,13,4), (0,2,11,3,6,1), (0,3,13,2,14,5),
    (1,6,0,3,11,4), (0,12,1,3,13,5), (1,7,0,3,8,2), (0,3,12,1,2,13), (0,1,10,2,14,4),
    (0,3,11,5,12,6), (0,2,10,3,13,4), (1,2,12,4,14,7), (0,1,9,4,7,2), (0,4,13,1,2,11),
    (0,2,9,1,3,13), (0,1,8,3,14,4), (1,14,3,4,5,0), (0,2,8,5,6,1), (0,5,13,1,3,12),
    (0,1,7,4,9,2), (0,6,14,1,3,11), (0,1,6,2,4,14), (0,5,12,2,3,11), (0,2,6,3,11,1),
    (0,3,8,1,4,13), (0,6,13,1,2,9), (0,8,14,2,4,13), (0,4,10,2,14,1), (0,1,5,3,4,14),
    (0,6,12,1,5,13), (0,2,5,1,4,11), (0,4,9,1,6,14), (0,5,10,1,2,7), (0,1,4,2,6,14),
    (0,4,8,1,2,6), (0,2,4,1,3,8), (0,5,9,1,6,13), (0,3,5,1,8,14), (0,4,7,2,6,13),
    (0,5,8,1,3,7), (0,4,6,1,9,14), (0,7,10,1,2,5), (0,3,4,1,6,11), (0,1,3,4,5,14),
    (0,10,11,2,4,9) ]

private def allSixDistinct (i₁ i₂ i₃ i₄ i₅ i₆ : Fin 15) : Bool :=
  i₁ != i₂ && i₁ != i₃ && i₁ != i₄ && i₁ != i₅ && i₁ != i₆ &&
  i₂ != i₃ && i₂ != i₄ && i₂ != i₅ && i₂ != i₆ &&
  i₃ != i₄ && i₃ != i₅ && i₃ != i₆ &&
  i₄ != i₅ && i₄ != i₆ &&
  i₅ != i₆

private lemma ghostElem_inj : Function.Injective ghostElem := by
  intro i j hij
  revert i j hij
  decide

private lemma ghostElem_mem (i : Fin 15) : ghostElem i ∈ ghostSeed101 := by
  revert i
  decide

private lemma mem_ghostSeed101_exists {x : ZMod 101} (hx : x ∈ ghostSeed101) :
    ∃ i : Fin 15, ghostElem i = x := by
  simp only [ghostSeed101, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨10, rfl⟩
  · exact ⟨11, rfl⟩
  · exact ⟨12, rfl⟩
  · exact ⟨13, rfl⟩
  · exact ⟨14, rfl⟩

private lemma ghostSeed101_eq_image :
    ghostSeed101 = (Finset.univ : Finset (Fin 15)).image ghostElem := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨mem_ghostSeed101_exists, fun ⟨i, hi⟩ => hi ▸ ghostElem_mem i⟩

private lemma ghost_no_3ap_idx :
    ∀ i j : Fin 15, i ≠ j →
      ∀ k : Fin 15, ghostElem i + ghostElem j ≠ ghostElem k + ghostElem k := by
  decide

private lemma card_six_of_allSixDistinct
    {i₁ i₂ i₃ i₄ i₅ i₆ : Fin 15} (h : allSixDistinct i₁ i₂ i₃ i₄ i₅ i₆ = true) :
    ({ghostElem i₁, ghostElem i₂, ghostElem i₃,
      ghostElem i₄, ghostElem i₅, ghostElem i₆} : Finset (ZMod 101)).card = 6 := by
  simp only [allSixDistinct, Bool.and_eq_true, bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, h13⟩, h14⟩, h15⟩, h16⟩, h23⟩, h24⟩, h25⟩, h26⟩,
    h34⟩, h35⟩, h36⟩, h45⟩, h46⟩, h56⟩
  have inj := fun {a b : Fin 15} (hab : a ≠ b) => ghostElem_inj.ne hab
  rw [Finset.card_insert_of_notMem (by simp [inj h12, inj h13, inj h14, inj h15, inj h16]),
    Finset.card_insert_of_notMem (by simp [inj h23, inj h24, inj h25, inj h26]),
    Finset.card_insert_of_notMem (by simp [inj h34, inj h35, inj h36]),
    Finset.card_insert_of_notMem (by simp [inj h45, inj h46]),
    Finset.card_insert_of_notMem (by simp [inj h56]),
    Finset.card_singleton]

private lemma ghostWitnessTwo_ok :
    ∀ t : Fin 101, t ≠ 0 →
      let w := ghostWitnessTwoList.getD t.val (0, 1, 2, 3, 4, 5)
      allSixDistinct w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 = true ∧
      ghostElem w.1 + ghostElem w.2.1 - 2 * ghostElem w.2.2.1 = (t : ZMod 101) ∧
      ghostElem w.2.2.2.1 + ghostElem w.2.2.2.2.1 - 2 * ghostElem w.2.2.2.2.2 =
        (t : ZMod 101) := by
  decide

private lemma ghostWitnessOne_ok :
    ∀ t : Fin 101,
      let w := ghostWitnessOneList.getD t.val (0, 1, 2, 3, 4, 5)
      allSixDistinct w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 = true ∧
      ghostElem w.1 + ghostElem w.2.1 - ghostElem w.2.2.1 = (t : ZMod 101) ∧
      ghostElem w.2.2.2.1 + ghostElem w.2.2.2.2.1 - ghostElem w.2.2.2.2.2 =
        (t : ZMod 101) := by
  decide

/-- Theorem 13: concrete Operation GHOST seed `B_{101} ⊆ ZMod 101` has cardinality `15`, is
3-AP-free, and admits two vertex-disjoint distinct-element triples for every `t ≠ 0`
(`a + b - 2c = t`) and every `t` (`a + b - c = t`), proved without `native_decide`. -/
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
        a₁ + b₁ - c₁ = t ∧ a₂ + b₂ - c₂ = t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ghostSeed101_eq_image, Finset.card_image_of_injective _ ghostElem_inj, Finset.card_fin]
  · intro a ha b hb c hc heq
    obtain ⟨i, rfl⟩ := mem_ghostSeed101_exists ha
    obtain ⟨j, rfl⟩ := mem_ghostSeed101_exists hb
    obtain ⟨k, rfl⟩ := mem_ghostSeed101_exists hc
    have hij : i = j := by
      by_contra hne
      exact ghost_no_3ap_idx i j hne k heq
    subst hij
    refine ⟨rfl, ?_⟩
    have h2 : (2 : ZMod 101) * ghostElem i = (2 : ZMod 101) * ghostElem k := by
      calc (2 : ZMod 101) * ghostElem i = ghostElem i + ghostElem i := two_mul _
        _ = ghostElem k + ghostElem k := heq
        _ = (2 : ZMod 101) * ghostElem k := (two_mul _).symm
    have h51 : (51 : ZMod 101) * 2 = 1 := by decide
    calc ghostElem i = ((51 : ZMod 101) * 2) * ghostElem i := by rw [h51, one_mul]
      _ = 51 * (2 * ghostElem i) := by rw [mul_assoc]
      _ = 51 * (2 * ghostElem k) := by rw [h2]
      _ = ((51 : ZMod 101) * 2) * ghostElem k := by rw [mul_assoc]
      _ = ghostElem k := by rw [h51, one_mul]
  · intro t ht
    obtain ⟨hd, hEq1, hEq2⟩ := ghostWitnessTwo_ok t ht
    let w := ghostWitnessTwoList.getD (t : Fin 101).val (0, 1, 2, 3, 4, 5)
    exact ⟨ghostElem w.1, ghostElem_mem _, ghostElem w.2.1, ghostElem_mem _,
      ghostElem w.2.2.1, ghostElem_mem _, ghostElem w.2.2.2.1, ghostElem_mem _,
      ghostElem w.2.2.2.2.1, ghostElem_mem _, ghostElem w.2.2.2.2.2, ghostElem_mem _,
      card_six_of_allSixDistinct hd, hEq1, hEq2⟩
  · intro t
    obtain ⟨hd, hEq1, hEq2⟩ := ghostWitnessOne_ok t
    let w := ghostWitnessOneList.getD (t : Fin 101).val (0, 1, 2, 3, 4, 5)
    exact ⟨ghostElem w.1, ghostElem_mem _, ghostElem w.2.1, ghostElem_mem _,
      ghostElem w.2.2.1, ghostElem_mem _, ghostElem w.2.2.2.1, ghostElem_mem _,
      ghostElem w.2.2.2.2.1, ghostElem_mem _, ghostElem w.2.2.2.2.2, ghostElem_mem _,
      card_six_of_allSixDistinct hd, hEq1, hEq2⟩

end GhostSeed101

section Paraboloid

open Classical

private def qNorm {p : ℕ} (ε : ZMod p) (uv : ZMod p × ZMod p) : ZMod p :=
  uv.1 ^ 2 - ε * uv.2 ^ 2

private def qMul {p : ℕ} (ε : ZMod p) (u v : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (u.1 * v.1 + ε * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

private noncomputable def qInv {p : ℕ} [Fact p.Prime] (ε : ZMod p)
    (u : ZMod p × ZMod p) : ZMod p × ZMod p :=
  let n := qNorm ε u
  (n⁻¹ * u.1, -(n⁻¹ * u.2))

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro hzero
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hzero)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have h2le : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  omega

private lemma ne_zero_of_not_isSquare {p : ℕ} {ε : ZMod p} (hε : ¬ IsSquare ε) :
    ε ≠ 0 := by
  intro rfl
  exact hε ⟨0, (mul_zero 0).symm⟩

private lemma qNorm_eq_zero_iff {p : ℕ} [Fact p.Prime] {ε : ZMod p} (hε : ¬ IsSquare ε)
    (uv : ZMod p × ZMod p) :
    qNorm ε uv = 0 ↔ uv = (0, 0) := by
  constructor
  · intro hzero
    rcases uv with ⟨u, v⟩
    dsimp only [qNorm] at hzero
    have hv : v = 0 := by
      by_contra hvne
      have hsq : u ^ 2 = ε * v ^ 2 := sub_eq_zero.1 hzero
      apply hε
      refine ⟨u * v⁻¹, ?_⟩
      calc ε = ε * (v * v⁻¹) ^ 2 := by rw [mul_inv_cancel₀ hvne, one_pow, mul_one]
        _ = (ε * v ^ 2) * (v⁻¹) ^ 2 := by ring
        _ = u ^ 2 * (v⁻¹) ^ 2 := by rw [hsq]
        _ = (u * v⁻¹) * (u * v⁻¹) := by ring
    subst hv
    have hu2 : u ^ 2 = 0 := by simpa using hzero
    have hu : u = 0 := sq_eq_zero_iff.1 hu2
    subst hu
    rfl
  · rintro rfl
    simp [qNorm]

private lemma qNorm_qMul {p : ℕ} (ε : ZMod p) (u v : ZMod p × ZMod p) :
    qNorm ε (qMul ε u v) = qNorm ε u * qNorm ε v := by
  dsimp only [qNorm, qMul]
  ring

private lemma qMul_qInv_cancel_left {p : ℕ} [Fact p.Prime] {ε : ZMod p}
    {w : ZMod p × ZMod p} (hw : qNorm ε w ≠ 0) (z : ZMod p × ZMod p) :
    qMul ε (qInv ε w) (qMul ε w z) = z := by
  dsimp only [qMul, qInv]
  ext
  · dsimp only
    calc (qNorm ε w)⁻¹ * w.1 * (w.1 * z.1 + ε * w.2 * z.2) +
          ε * -((qNorm ε w)⁻¹ * w.2) * (w.1 * z.2 + w.2 * z.1)
        = (qNorm ε w)⁻¹ * (w.1 ^ 2 - ε * w.2 ^ 2) * z.1 := by ring
      _ = (qNorm ε w)⁻¹ * qNorm ε w * z.1 := by rfl
      _ = 1 * z.1 := by rw [inv_mul_cancel₀ hw]
      _ = z.1 := one_mul _
  · dsimp only
    calc (qNorm ε w)⁻¹ * w.1 * (w.1 * z.2 + w.2 * z.1) +
          -((qNorm ε w)⁻¹ * w.2) * (w.1 * z.1 + ε * w.2 * z.2)
        = (qNorm ε w)⁻¹ * (w.1 ^ 2 - ε * w.2 ^ 2) * z.2 := by ring
      _ = (qNorm ε w)⁻¹ * qNorm ε w * z.2 := by rfl
      _ = 1 * z.2 := by rw [inv_mul_cancel₀ hw]
      _ = z.2 := one_mul _

private lemma qMul_qInv_cancel_right {p : ℕ} [Fact p.Prime] {ε : ZMod p}
    {w : ZMod p × ZMod p} (hw : qNorm ε w ≠ 0) (z : ZMod p × ZMod p) :
    qMul ε w (qMul ε (qInv ε w) z) = z := by
  dsimp only [qMul, qInv]
  ext
  · dsimp only
    calc w.1 * ((qNorm ε w)⁻¹ * w.1 * z.1 + ε * -((qNorm ε w)⁻¹ * w.2) * z.2) +
          ε * w.2 * ((qNorm ε w)⁻¹ * w.1 * z.2 + -((qNorm ε w)⁻¹ * w.2) * z.1)
        = (qNorm ε w)⁻¹ * (w.1 ^ 2 - ε * w.2 ^ 2) * z.1 := by ring
      _ = (qNorm ε w)⁻¹ * qNorm ε w * z.1 := by rfl
      _ = 1 * z.1 := by rw [inv_mul_cancel₀ hw]
      _ = z.1 := one_mul _
  · dsimp only
    calc w.1 * ((qNorm ε w)⁻¹ * w.1 * z.2 + -((qNorm ε w)⁻¹ * w.2) * z.1) +
          w.2 * ((qNorm ε w)⁻¹ * w.1 * z.1 + ε * -((qNorm ε w)⁻¹ * w.2) * z.2)
        = (qNorm ε w)⁻¹ * (w.1 ^ 2 - ε * w.2 ^ 2) * z.2 := by ring
      _ = (qNorm ε w)⁻¹ * qNorm ε w * z.2 := by rfl
      _ = 1 * z.2 := by rw [inv_mul_cancel₀ hw]
      _ = z.2 := one_mul _

private lemma qNorm_surjective {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {ε : ZMod p} (hε : ¬ IsSquare ε) (c : ZMod p) :
    ∃ uv : ZMod p × ZMod p, qNorm ε uv = c := by
  haveI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hε_ne : ε ≠ 0 := ne_zero_of_not_isSquare hε
  let sqSet : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  have h0_mem : (0 : ZMod p) ∈ sqSet := Finset.mem_image.2 ⟨0, Finset.mem_univ _, by ring⟩
  let U : Finset (ZMod p) := Finset.univ.erase 0
  have hU_card : U.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hMaps : ∀ x ∈ U, x ^ 2 ∈ sqSet.erase 0 := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    exact ⟨pow_ne_zero 2 hx.1, Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩⟩
  have hFib : ∀ s ∈ sqSet.erase 0, (U.filter (fun x => x ^ 2 = s)).card ≤ 2 := by
    intro s hs
    by_cases hne : (U.filter (fun x => x ^ 2 = s)).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      rw [Finset.mem_filter] at hx₀
      have hsub_clean : U.filter (fun x => x ^ 2 = s) ⊆ ({x₀, -x₀} : Finset (ZMod p)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hdiff : (x - x₀) * (x + x₀) = 0 := by
          calc (x - x₀) * (x + x₀) = x ^ 2 - x₀ ^ 2 := by ring
            _ = s - s := by rw [hx.2, hx₀.2]
            _ = 0 := sub_self _
        rcases mul_eq_zero.1 hdiff with h1 | h2
        · simp [sub_eq_zero.1 h1]
        · simp [eq_neg_of_add_eq_zero_left h2]
      exact (Finset.card_le_card hsub_clean).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
      exact Nat.zero_le _
  have hPartition : U.card = ∑ s ∈ sqSet.erase 0, (U.filter (fun x => x ^ 2 = s)).card :=
    Finset.card_eq_sum_card_fiberwise hMaps
  have hLeSum : p - 1 ≤ 2 * (sqSet.erase 0).card := by
    calc p - 1 = U.card := hU_card.symm
      _ = ∑ s ∈ sqSet.erase 0, (U.filter (fun x => x ^ 2 = s)).card := hPartition
      _ ≤ ∑ _s ∈ sqSet.erase 0, 2 := Finset.sum_le_sum hFib
      _ = 2 * (sqSet.erase 0).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.card_erase_of_mem h0_mem] at hLeSum
  have hSqPos : 1 ≤ sqSet.card := Finset.card_pos.2 ⟨0, h0_mem⟩
  have hp2_ge : 3 ≤ p := by
    have := (Fact.out : Nat.Prime p).two_le
    omega
  have hTwice : p + 1 ≤ 2 * sqSet.card := by omega
  let sqSet2 : Finset (ZMod p) := sqSet.image (fun s => c + ε * s)
  have hInj2 : Function.Injective (fun s : ZMod p => c + ε * s) := by
    intro a b hab
    exact mul_left_cancel₀ hε_ne (add_left_cancel hab)
  have hCard2 : sqSet2.card = sqSet.card := Finset.card_image_of_injective _ hInj2
  have hInter : (sqSet ∩ sqSet2).Nonempty := by
    by_contra hDisj
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hDisj
    have hUnion : (sqSet ∪ sqSet2).card = sqSet.card + sqSet2.card :=
      Finset.card_union_of_disjoint hDisj
    have hLeUniv : (sqSet ∪ sqSet2).card ≤ p := by
      calc (sqSet ∪ sqSet2).card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
        _ = p := ZMod.card p
    omega
  obtain ⟨t, ht⟩ := hInter
  rw [Finset.mem_inter] at ht
  obtain ⟨x, _, hxt⟩ := Finset.mem_image.1 ht.1
  obtain ⟨s, hs, hst⟩ := Finset.mem_image.1 ht.2
  obtain ⟨y, _, hys⟩ := Finset.mem_image.1 hs
  refine ⟨(x, y), ?_⟩
  dsimp only [qNorm]
  rw [hxt, ← hst, hys]
  ring

private lemma card_qNorm_fiber_eq_succ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {ε : ZMod p} (hε : ¬ IsSquare ε) {c : ZMod p} (hc : c ≠ 0) :
    (Finset.univ.filter (fun uv : ZMod p × ZMod p => qNorm ε uv = c)).card = p + 1 := by
  haveI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have fib_eq : ∀ d : ZMod p, d ≠ 0 →
      (Finset.univ.filter (fun uv : ZMod p × ZMod p => qNorm ε uv = d)).card =
      (Finset.univ.filter (fun uv : ZMod p × ZMod p => qNorm ε uv = 1)).card := by
    intro d hd
    obtain ⟨w, hw⟩ := qNorm_surjective hp2 hε d
    have hw_ne : qNorm ε w ≠ 0 := hw ▸ hd
    symm
    refine Finset.card_bij (fun uv _ => qMul ε w uv) ?_ ?_ ?_
    · intro uv huv
      rw [Finset.mem_filter] at huv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [qNorm_qMul, hw, huv.2, mul_one]
    · intro u₁ _ u₂ _ hEq
      have := congrArg (qMul ε (qInv ε w)) hEq
      simpa [qMul_qInv_cancel_left hw_ne] using this
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨qMul ε (qInv ε w) z, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        qMul_qInv_cancel_right hw_ne z⟩
      rw [qNorm_qMul]
      have hInvNorm : qNorm ε (qInv ε w) = (qNorm ε w)⁻¹ := by
        dsimp only [qNorm, qInv]
        calc ((qNorm ε w)⁻¹ * w.1) ^ 2 - ε * (-((qNorm ε w)⁻¹ * w.2)) ^ 2
            = (qNorm ε w)⁻¹ ^ 2 * (w.1 ^ 2 - ε * w.2 ^ 2) := by ring
          _ = (qNorm ε w)⁻¹ * ((qNorm ε w)⁻¹ * qNorm ε w) := by dsimp only [qNorm]; ring
          _ = (qNorm ε w)⁻¹ * 1 := by rw [inv_mul_cancel₀ hw_ne]
          _ = (qNorm ε w)⁻¹ := mul_one _
      rw [hInvNorm, hz.2, hw, inv_mul_cancel₀ hd]
  let S : Finset (ZMod p × ZMod p) := Finset.univ.erase (0, 0)
  have hS_card : S.card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ZMod.card, sq]
  have hMaps : ∀ uv ∈ S, qNorm ε uv ∈ (Finset.univ.erase (0 : ZMod p)) := by
    intro uv huv
    rw [Finset.mem_erase] at huv ⊢
    exact ⟨fun h0 => huv.1 ((qNorm_eq_zero_iff hε uv).1 h0), Finset.mem_univ _⟩
  have hSum : S.card = ∑ d ∈ Finset.univ.erase (0 : ZMod p),
      (S.filter (fun uv => qNorm ε uv = d)).card :=
    Finset.card_eq_sum_card_fiberwise hMaps
  have hS_eq : ∀ d ∈ Finset.univ.erase (0 : ZMod p),
      S.filter (fun uv => qNorm ε uv = d) =
      Finset.univ.filter (fun uv : ZMod p × ZMod p => qNorm ε uv = d) := by
    intro d hd
    rw [Finset.mem_erase] at hd
    ext uv
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      intro huv0
      rw [huv0] at h
      simp [qNorm] at h
      exact hd.1 h.symm
  have hConstSum : S.card = (p - 1) *
      (Finset.univ.filter (fun uv : ZMod p × ZMod p => qNorm ε uv = 1)).card := by
    rw [hSum]
    calc ∑ d ∈ Finset.univ.erase (0 : ZMod p), (S.filter (fun uv => qNorm ε uv = d)).card
        = ∑ d ∈ Finset.univ.erase (0 : ZMod p),
            (Finset.univ.filter (fun uv : ZMod p × ZMod p => qNorm ε uv = d)).card := by
            refine Finset.sum_congr rfl fun d hd => by rw [hS_eq d hd]
      _ = ∑ _d ∈ Finset.univ.erase (0 : ZMod p),
            (Finset.univ.filter (fun uv : ZMod p × ZMod p => qNorm ε uv = 1)).card := by
            refine Finset.sum_congr rfl fun d hd => fib_eq d (Finset.mem_erase.1 hd).1
      _ = (Finset.univ.erase (0 : ZMod p)).card *
            (Finset.univ.filter (fun uv : ZMod p × ZMod p => qNorm ε uv = 1)).card := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = (p - 1) * (Finset.univ.filter (fun uv : ZMod p × ZMod p => qNorm ε uv = 1)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hp_ge : 3 ≤ p := by
    have := (Fact.out : Nat.Prime p).two_le
    omega
  have hMul : (p - 1) *
      (Finset.univ.filter (fun uv : ZMod p × ZMod p => qNorm ε uv = 1)).card =
      (p - 1) * (p + 1) := by
    rw [← hConstSum, hS_card]
    zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
    ring
  have hm1 : (Finset.univ.filter (fun uv : ZMod p × ZMod p => qNorm ε uv = 1)).card = p + 1 :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hMul
  rw [fib_eq c hc, hm1]

/-- Theorem 10: the elliptic paraboloid `P_p ⊂ (ZMod p)^3` for odd prime `p` and non-square `ε`
has cardinality `p^2` and is 3-AP-free. -/
theorem elliptic_paraboloid_3ap_free {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ε : ZMod p) (hε : ¬ IsSquare ε) :
    (paraboloidSet p ε).card = p ^ 2 ∧ IsThreeAPFree (paraboloidSet p ε) := by
  haveI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have hInj : Function.Injective (fun xy : ZMod p × ZMod p => paraboloidPoint ε xy.1 xy.2) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
    simp only [paraboloidPoint, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.1 hEq.2.1
  refine ⟨?_, ?_⟩
  · rw [paraboloidSet, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_prod,
      ZMod.card, sq]
  · intro a ha b hb c hc hAP
    simp only [paraboloidSet, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at ha hb hc
    obtain ⟨x₁, y₁, rfl⟩ := ha
    obtain ⟨x₂, y₂, rfl⟩ := hb
    obtain ⟨x₃, y₃, rfl⟩ := hc
    simp only [paraboloidPoint, Prod.mk_add_mk, Prod.mk.injEq] at hAP
    rcases hAP with ⟨hx, hy, hz⟩
    have hDiffNorm : qNorm ε (x₁ - x₂, y₁ - y₂) = 0 := by
      dsimp only [qNorm]
      have hCalc : (x₁ - x₂) ^ 2 - ε * (y₁ - y₂) ^ 2 =
          (2 * ((x₁ ^ 2 - ε * y₁ ^ 2) + (x₂ ^ 2 - ε * y₂ ^ 2)) -
            2 * ((x₃ ^ 2 - ε * y₃ ^ 2) + (x₃ ^ 2 - ε * y₃ ^ 2))) -
          ((x₁ + x₂) ^ 2 - (x₃ + x₃) ^ 2) +
          ε * ((y₁ + y₂) ^ 2 - (y₃ + y₃) ^ 2) := by ring
      rw [hCalc, hx, hy, hz]
      ring
    have hDiffZero : (x₁ - x₂, y₁ - y₂) = (0, 0) := (qNorm_eq_zero_iff hε _).1 hDiffNorm
    simp only [Prod.mk.injEq, sub_eq_zero] at hDiffZero
    rcases hDiffZero with ⟨hx12, hy12⟩
    have hx23 : x₂ = x₃ := by
      have h2x : (2 : ZMod p) * x₂ = (2 : ZMod p) * x₃ := by
        calc (2 : ZMod p) * x₂ = x₂ + x₂ := two_mul _
          _ = x₁ + x₂ := by rw [hx12]
          _ = x₃ + x₃ := hx
          _ = (2 : ZMod p) * x₃ := (two_mul _).symm
      exact mul_left_cancel₀ h2ne h2x
    have hy23 : y₂ = y₃ := by
      have h2y : (2 : ZMod p) * y₂ = (2 : ZMod p) * y₃ := by
        calc (2 : ZMod p) * y₂ = y₂ + y₂ := two_mul _
          _ = y₁ + y₂ := by rw [hy12]
          _ = y₃ + y₃ := hy
          _ = (2 : ZMod p) * y₃ := (two_mul _).symm
      exact mul_left_cancel₀ h2ne h2y
    refine ⟨?_, ?_⟩
    · rw [hx12, hy12]
    · rw [hx23, hy23]

/-- Theorem 11: every `w ∈ (ZMod p)^3 \ 2 P_p` has `r_{P_p + P_p}(w) = p + 1`. -/
theorem elliptic_paraboloid_sum_multiplicity {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ε : ZMod p) (hε : ¬ IsSquare ε)
    (w : ZMod p × ZMod p × ZMod p)
    (hw : ∀ q ∈ paraboloidSet p ε, q + q ≠ w) :
    ((paraboloidSet p ε ×ˢ paraboloidSet p ε).filter
      (fun ab => ab.1 + ab.2 = w)).card = p + 1 := by
  haveI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  rcases w with ⟨w₁, w₂, w₃⟩
  let x₀ : ZMod p := w₁ * (2 : ZMod p)⁻¹
  let y₀ : ZMod p := w₂ * (2 : ZMod p)⁻¹
  have hx₀ : x₀ + x₀ = w₁ := by
    calc x₀ + x₀ = w₁ * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by dsimp only [x₀]; ring
      _ = w₁ * 1 := by rw [mul_inv_cancel₀ h2ne]
      _ = w₁ := mul_one _
  have hy₀ : y₀ + y₀ = w₂ := by
    calc y₀ + y₀ = w₂ * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by dsimp only [y₀]; ring
      _ = w₂ * 1 := by rw [mul_inv_cancel₀ h2ne]
      _ = w₂ := mul_one _
  let c : ZMod p := (w₃ - 2 * (x₀ ^ 2 - ε * y₀ ^ 2)) * (2 : ZMod p)⁻¹
  have h2c : 2 * c = w₃ - 2 * (x₀ ^ 2 - ε * y₀ ^ 2) := by
    calc 2 * c = (w₃ - 2 * (x₀ ^ 2 - ε * y₀ ^ 2)) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by
          dsimp only [c]; ring
      _ = (w₃ - 2 * (x₀ ^ 2 - ε * y₀ ^ 2)) * 1 := by rw [mul_inv_cancel₀ h2ne]
      _ = w₃ - 2 * (x₀ ^ 2 - ε * y₀ ^ 2) := mul_one _
  have hc : c ≠ 0 := by
    intro hc0
    have hw3 : w₃ = 2 * (x₀ ^ 2 - ε * y₀ ^ 2) := by
      have h0 : w₃ - 2 * (x₀ ^ 2 - ε * y₀ ^ 2) = 0 := by rw [← h2c, hc0, mul_zero]
      exact sub_eq_zero.1 h0
    apply hw (paraboloidPoint ε x₀ y₀)
    · exact Finset.mem_image.2 ⟨(x₀, y₀), Finset.mem_univ _, rfl⟩
    · simp only [paraboloidPoint, Prod.mk_add_mk, Prod.mk.injEq]
      refine ⟨hx₀, hy₀, ?_⟩
      rw [hw3]; ring
  rw [← card_qNorm_fiber_eq_succ hp2 hε hc]
  symm
  refine Finset.card_bij
    (fun uv _ => (paraboloidPoint ε (x₀ + uv.1) (y₀ + uv.2),
      paraboloidPoint ε (x₀ - uv.1) (y₀ - uv.2))) ?_ ?_ ?_
  · intro uv huv
    rw [Finset.mem_filter] at huv ⊢
    refine ⟨Finset.mem_product.2
      ⟨Finset.mem_image.2 ⟨(x₀ + uv.1, y₀ + uv.2), Finset.mem_univ _, rfl⟩,
       Finset.mem_image.2 ⟨(x₀ - uv.1, y₀ - uv.2), Finset.mem_univ _, rfl⟩⟩, ?_⟩
    simp only [paraboloidPoint, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · calc (x₀ + uv.1) + (x₀ - uv.1) = x₀ + x₀ := by ring
        _ = w₁ := hx₀
    · calc (y₀ + uv.2) + (y₀ - uv.2) = y₀ + y₀ := by ring
        _ = w₂ := hy₀
    · calc ((x₀ + uv.1) ^ 2 - ε * (y₀ + uv.2) ^ 2) + ((x₀ - uv.1) ^ 2 - ε * (y₀ - uv.2) ^ 2)
          = 2 * (x₀ ^ 2 - ε * y₀ ^ 2) + 2 * (uv.1 ^ 2 - ε * uv.2 ^ 2) := by ring
        _ = 2 * (x₀ ^ 2 - ε * y₀ ^ 2) + 2 * c := by rw [show uv.1 ^ 2 - ε * uv.2 ^ 2 = c from huv.2]
        _ = w₃ := by rw [h2c]; ring
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ hEq
    simp only [Prod.mk.injEq, paraboloidPoint] at hEq
    exact Prod.ext (add_left_cancel hEq.1.1) (add_left_cancel hEq.1.2.1)
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    obtain ⟨⟨x₁, y₁⟩, _, rfl⟩ := Finset.mem_image.1 hab.1.1
    obtain ⟨x₂, y₂, _, rfl⟩ := Prod.exists.1 (Finset.mem_image.1 hab.1.2)
    simp only [paraboloidPoint, Prod.mk_add_mk, Prod.mk.injEq] at hab
    rcases hab.2 with ⟨hxsum, hysum, hzsum⟩
    let u := x₁ - x₀
    let v := y₁ - y₀
    have hx₁ : x₀ + u = x₁ := by dsimp only [u]; ring
    have hy₁ : y₀ + v = y₁ := by dsimp only [v]; ring
    have hx₂ : x₀ - u = x₂ := by
      have : x₁ + x₂ = x₀ + x₀ := hxsum.trans hx₀.symm
      calc x₀ - u = (x₀ + x₀) - x₁ := by dsimp only [u]; ring
        _ = (x₁ + x₂) - x₁ := by rw [← this]
        _ = x₂ := by ring
    have hy₂ : y₀ - v = y₂ := by
      have : y₁ + y₂ = y₀ + y₀ := hysum.trans hy₀.symm
      calc y₀ - v = (y₀ + y₀) - y₁ := by dsimp only [v]; ring
        _ = (y₁ + y₂) - y₁ := by rw [← this]
        _ = y₂ := by ring
    refine ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp only [qNorm]
      have h2eq : (2 : ZMod p) * (u ^ 2 - ε * v ^ 2) = (2 : ZMod p) * c := by
        rw [h2c]
        calc (2 : ZMod p) * (u ^ 2 - ε * v ^ 2)
            = ((x₀ + u) ^ 2 - ε * (y₀ + v) ^ 2) + ((x₀ - u) ^ 2 - ε * (y₀ - v) ^ 2) -
                2 * (x₀ ^ 2 - ε * y₀ ^ 2) := by ring
          _ = (x₁ ^ 2 - ε * y₁ ^ 2) + (x₂ ^ 2 - ε * y₂ ^ 2) - 2 * (x₀ ^ 2 - ε * y₀ ^ 2) := by
                rw [hx₁, hy₁, hx₂, hy₂]
          _ = w₃ - 2 * (x₀ ^ 2 - ε * y₀ ^ 2) := by rw [hzsum]
      exact mul_left_cancel₀ h2ne h2eq
    · refine Prod.ext ?_ ?_
      · dsimp only
        rw [hx₁, hy₁]
      · dsimp only
        rw [hx₂, hy₂]

/-- Theorem 12: every `w ∉ P_p` has `r_{2 P_p - P_p}(w) = p + 1`. -/
theorem elliptic_paraboloid_twominus_multiplicity {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ε : ZMod p) (hε : ¬ IsSquare ε)
    (w : ZMod p × ZMod p × ZMod p)
    (hw : w ∉ paraboloidSet p ε) :
    ((paraboloidSet p ε ×ˢ paraboloidSet p ε).filter
      (fun ab => (ab.1 + ab.1) - ab.2 = w)).card = p + 1 := by
  haveI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  rcases w with ⟨w₁, w₂, w₃⟩
  let c : ZMod p := ((w₁ ^ 2 - ε * w₂ ^ 2) - w₃) * (2 : ZMod p)⁻¹
  have h2c : 2 * c = (w₁ ^ 2 - ε * w₂ ^ 2) - w₃ := by
    calc 2 * c = ((w₁ ^ 2 - ε * w₂ ^ 2) - w₃) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by
          dsimp only [c]; ring
      _ = ((w₁ ^ 2 - ε * w₂ ^ 2) - w₃) * 1 := by rw [mul_inv_cancel₀ h2ne]
      _ = (w₁ ^ 2 - ε * w₂ ^ 2) - w₃ := mul_one _
  have hc : c ≠ 0 := by
    intro hc0
    have hw3 : w₁ ^ 2 - ε * w₂ ^ 2 = w₃ := by
      have h0 : (w₁ ^ 2 - ε * w₂ ^ 2) - w₃ = 0 := by rw [← h2c, hc0, mul_zero]
      exact sub_eq_zero.1 h0
    apply hw
    exact Finset.mem_image.2 ⟨(w₁, w₂), Finset.mem_univ _, by simp [paraboloidPoint, hw3]⟩
  rw [← card_qNorm_fiber_eq_succ hp2 hε hc]
  symm
  refine Finset.card_bij
    (fun uv _ => (paraboloidPoint ε (w₁ + uv.1) (w₂ + uv.2),
      paraboloidPoint ε (w₁ + 2 * uv.1) (w₂ + 2 * uv.2))) ?_ ?_ ?_
  · intro uv huv
    rw [Finset.mem_filter] at huv ⊢
    refine ⟨Finset.mem_product.2
      ⟨Finset.mem_image.2 ⟨(w₁ + uv.1, w₂ + uv.2), Finset.mem_univ _, rfl⟩,
       Finset.mem_image.2 ⟨(w₁ + 2 * uv.1, w₂ + 2 * uv.2), Finset.mem_univ _, rfl⟩⟩, ?_⟩
    simp only [paraboloidPoint, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
    refine ⟨by ring, by ring, ?_⟩
    calc (((w₁ + uv.1) ^ 2 - ε * (w₂ + uv.2) ^ 2) + ((w₁ + uv.1) ^ 2 - ε * (w₂ + uv.2) ^ 2)) -
          ((w₁ + 2 * uv.1) ^ 2 - ε * (w₂ + 2 * uv.2) ^ 2)
        = (w₁ ^ 2 - ε * w₂ ^ 2) - 2 * (uv.1 ^ 2 - ε * uv.2 ^ 2) := by ring
      _ = (w₁ ^ 2 - ε * w₂ ^ 2) - 2 * c := by rw [show uv.1 ^ 2 - ε * uv.2 ^ 2 = c from huv.2]
      _ = w₃ := by rw [h2c]; ring
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ hEq
    simp only [Prod.mk.injEq, paraboloidPoint] at hEq
    exact Prod.ext (add_left_cancel hEq.1.1) (add_left_cancel hEq.1.2.1)
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    obtain ⟨x₁, y₁, _, rfl⟩ := Prod.exists.1 (Finset.mem_image.1 hab.1.1)
    obtain ⟨x₂, y₂, _, rfl⟩ := Prod.exists.1 (Finset.mem_image.1 hab.1.2)
    simp only [paraboloidPoint, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq] at hab
    rcases hab.2 with ⟨hx_eq, hy_eq, hz_eq⟩
    let u := x₁ - w₁
    let v := y₁ - w₂
    have hx₁ : w₁ + u = x₁ := by dsimp only [u]; ring
    have hy₁ : w₂ + v = y₁ := by dsimp only [v]; ring
    have hx₂ : w₁ + 2 * u = x₂ := by
      calc w₁ + 2 * u = (x₁ + x₁) - w₁ := by dsimp only [u]; ring
        _ = (x₁ + x₁) - ((x₁ + x₁) - x₂) := by rw [← hx_eq]
        _ = x₂ := by ring
    have hy₂ : w₂ + 2 * v = y₂ := by
      calc w₂ + 2 * v = (y₁ + y₁) - w₂ := by dsimp only [v]; ring
        _ = (y₁ + y₁) - ((y₁ + y₁) - y₂) := by rw [← hy_eq]
        _ = y₂ := by ring
    refine ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp only [qNorm]
      have h2eq : (2 : ZMod p) * (u ^ 2 - ε * v ^ 2) = (2 : ZMod p) * c := by
        rw [h2c]
        calc (2 : ZMod p) * (u ^ 2 - ε * v ^ 2)
            = (w₁ ^ 2 - ε * w₂ ^ 2) -
                ((((w₁ + u) ^ 2 - ε * (w₂ + v) ^ 2) + ((w₁ + u) ^ 2 - ε * (w₂ + v) ^ 2)) -
                  ((w₁ + 2 * u) ^ 2 - ε * (w₂ + 2 * v) ^ 2)) := by ring
          _ = (w₁ ^ 2 - ε * w₂ ^ 2) -
                (((x₁ ^ 2 - ε * y₁ ^ 2) + (x₁ ^ 2 - ε * y₁ ^ 2)) -
                  (x₂ ^ 2 - ε * y₂ ^ 2)) := by rw [hx₁, hy₁, hx₂, hy₂]
          _ = (w₁ ^ 2 - ε * w₂ ^ 2) - w₃ := by rw [hz_eq]
      exact mul_left_cancel₀ h2ne h2eq
    · refine Prod.ext ?_ ?_
      · dsimp only
        rw [hx₁, hy₁]
      · dsimp only
        rw [hx₂, hy₂]

end Paraboloid

end Erdos600GlobalExtremality
