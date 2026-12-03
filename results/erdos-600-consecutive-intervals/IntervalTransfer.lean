module

public import Defs
import RepairLemma
import Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval Gap Transfer and Weighted Relative Divergence

Unconditionally proves:
1. `Erdos600Intervals.consecutive_interval_gap`: for `r ≥ 2`, `ε > 0`, `η > 0`, arbitrarily large
   intervals `[x, x + c * x / (log x)^(1 + η)]` where every integer `m` satisfies
   `e(m, r+1) - e(m, r) ≥ m^2 * exp(-(4 + ε) * √(log m))`.
2. `Erdos600Intervals.weighted_relative_divergence`: for `r ≥ 2`, `η > 0`,
   `∑_{n=3}^N (log n)^(1 + η) * (e(n, r+1)/e(n, r) - 1) / n` is unbounded above.
-/

@[expose] public section

namespace Erdos600Intervals

open Filter Topology

section AnalyticHelpers

private lemma rpow_diff_bounds {a t₁ t₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) :
    a * t₂ ^ (a - 1) * (t₂ - t₁) ≤ t₂ ^ a - t₁ ^ a ∧
      t₂ ^ a - t₁ ^ a ≤ a * t₁ ^ (a - 1) * (t₂ - t₁) := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ a) (Set.Icc t₁ t₂) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₁ ht.1
    exact (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo t₁ t₂,
      HasDerivAt (fun t : ℝ => t ^ a) (a * t ^ (a - 1)) t := by
    intro t ht
    exact Real.hasDerivAt_rpow_const (Or.inl (ht₁.trans ht.1).ne')
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ a) (fun t => a * t ^ (a - 1))
      ht₁₂ hcont hderiv
  have hdiff_pos : 0 < t₂ - t₁ := sub_pos.2 ht₁₂
  have hξ_pos : 0 < ξ := ht₁.trans hξ.1
  have ha_sub_nonpos : a - 1 ≤ 0 := by linarith
  have hpow_lo : t₂ ^ (a - 1) ≤ ξ ^ (a - 1) :=
    Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le ha_sub_nonpos
  have hpow_hi : ξ ^ (a - 1) ≤ t₁ ^ (a - 1) :=
    Real.rpow_le_rpow_of_nonpos ht₁ hξ.1.le ha_sub_nonpos
  have heq : t₂ ^ a - t₁ ^ a = a * ξ ^ (a - 1) * (t₂ - t₁) := by
    rw [hslope, div_mul_cancel₀ _ hdiff_pos.ne']
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_lo ha0.le) hdiff_pos.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_hi ha0.le) hdiff_pos.le⟩

private lemma exp_sub_one_le_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp y - 1 ≤ 2 * y := by
  have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have h2 : 0 < 1 - y := by linarith
  have h3 : Real.exp y ≤ (1 - y)⁻¹ := by
    rw [← inv_inv (Real.exp y), ← Real.exp_neg]
    exact inv_anti₀ h2 h1
  have h4 : (1 - y)⁻¹ - 1 = y / (1 - y) := by
    field_simp [h2.ne']
    ring
  have h5 : y / (1 - y) ≤ 2 * y := by
    rw [div_le_iff₀ h2]
    nlinarith
  linarith

private lemma exp_neg_two_mul_le_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp (-2 * y) ≤ 1 - y := by
  have h1 : 1 + 2 * y ≤ Real.exp (2 * y) := by linarith [Real.add_one_le_exp (2 * y)]
  have h2 : 0 < 1 + 2 * y := by linarith
  have h3 : Real.exp (-2 * y) ≤ (1 + 2 * y)⁻¹ := by
    rw [show (-2 * y : ℝ) = -(2 * y) by ring, Real.exp_neg]
    exact inv_anti₀ h2 h1
  have h4 : (1 + 2 * y)⁻¹ ≤ 1 - y := by
    rw [inv_eq_one_div, div_le_iff₀ h2]
    nlinarith
  exact h3.trans h4

private lemma sqrt_add_le_sqrt_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : (Real.sqrt u + Real.sqrt v) ^ 2 =
      u + v + 2 * Real.sqrt u * Real.sqrt v := by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  rw [hsq]
  have hnn : 0 ≤ 2 * Real.sqrt u * Real.sqrt v := by positivity
  linarith

private lemma exists_nat_rpow_le {p : ℝ} (hp : p < 0) {B : ℝ} (hB : 0 < B) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ j : ℕ, N ≤ j → (j : ℝ) ^ p ≤ B := by
  obtain ⟨M, hM⟩ := exists_nat_gt (B ^ (1 / p))
  refine ⟨max M 1, le_max_right M 1, fun j hj => ?_⟩
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (le_trans (le_max_right M 1) hj)
  have hM_le : B ^ (1 / p) ≤ (j : ℝ) :=
    hM.le.trans (Nat.cast_le.2 (le_trans (le_max_left M 1) hj))
  have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hB _).le hM_le (neg_pos.2 hp).le
  calc (j : ℝ) ^ p
      = ((j : ℝ) ^ (-p))⁻¹ := by rw [Real.rpow_neg hj_pos.le, inv_inv]
    _ ≤ ((B ^ (1 / p)) ^ (-p))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hB _) _) hpow
    _ = B := by
        rw [← Real.rpow_mul hB.le, one_div, mul_neg, inv_mul_cancel₀ hp.ne,
          Real.rpow_neg_one, inv_inv]

private lemma exp_rpow_dominates_pow {α a : ℝ} (hα : 0 < α) (ha : 0 < a) (M : ℕ) (C : ℝ) :
    ∃ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ j : ℕ, J₀ ≤ j → C * (j : ℝ) ^ M < Real.exp (α * (j : ℝ) ^ a) := by
  let K : ℕ := ⌈((M + 1 : ℕ) : ℝ) / a⌉₊
  have hK_ge : ((M + 1 : ℕ) : ℝ) / a ≤ (K : ℝ) := Nat.le_ceil _
  have hKa : ((M + 1 : ℕ) : ℝ) ≤ (K : ℝ) * a := (div_le_iff₀ ha).1 hK_ge
  have hαK : 0 < α ^ K := pow_pos hα K
  let C' : ℝ := max C 0 * (Nat.factorial K : ℝ) / α ^ K
  obtain ⟨N, hN⟩ := exists_nat_gt C'
  refine ⟨max N 1, le_max_right N 1, fun j hj => ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_right N 1) hj
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hpow1 : (j : ℝ) ^ (M + 1) ≤ ((j : ℝ) ^ a) ^ K := by
    rw [← Real.rpow_natCast (j : ℝ) (M + 1), ← Real.rpow_natCast ((j : ℝ) ^ a) K,
      ← Real.rpow_mul hj_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hjR (hKa.trans_eq (mul_comm _ _))
  have hexp : (α * (j : ℝ) ^ a) ^ K / (Nat.factorial K : ℝ) ≤ Real.exp (α * (j : ℝ) ^ a) := by
    simpa using Real.pow_div_factorial_le_exp (α * (j : ℝ) ^ a)
      (mul_nonneg hα.le (Real.rpow_nonneg hj_pos.le a)) K
  have hKf : (0 : ℝ) < (Nat.factorial K : ℝ) := by positivity
  have hjN : C' < (j : ℝ) := hN.trans_le (Nat.cast_le.2 (le_trans (le_max_left N 1) hj))
  have hC : C * (Nat.factorial K : ℝ) / α ^ K < (j : ℝ) := by
    calc C * (Nat.factorial K : ℝ) / α ^ K
        ≤ max C 0 * (Nat.factorial K : ℝ) / α ^ K := by gcongr; exact le_max_left C 0
      _ = C' := rfl
      _ < (j : ℝ) := hjN
  have hC' : C * (Nat.factorial K : ℝ) < (j : ℝ) * α ^ K := (div_lt_iff₀ hαK).1 hC
  calc C * (j : ℝ) ^ M
      = (C * (Nat.factorial K : ℝ)) * (j : ℝ) ^ M / (Nat.factorial K : ℝ) := by field_simp [hKf.ne']
    _ < ((j : ℝ) * α ^ K) * (j : ℝ) ^ M / (Nat.factorial K : ℝ) := by gcongr
    _ = α ^ K * (j : ℝ) ^ (M + 1) / (Nat.factorial K : ℝ) := by ring
    _ ≤ α ^ K * ((j : ℝ) ^ a) ^ K / (Nat.factorial K : ℝ) := by gcongr
    _ = (α * (j : ℝ) ^ a) ^ K / (Nat.factorial K : ℝ) := by rw [mul_pow]
    _ ≤ Real.exp (α * (j : ℝ) ^ a) := hexp

private lemma tail_exp_rpow_bound {b c1 : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hc1 : 0 < c1) :
    ∃ (K_pow J0 : ℕ) (C_tail : ℝ), 1 ≤ K_pow ∧ 1 ≤ J0 ∧ 0 < C_tail ∧
      ∀ J T : ℕ, J0 ≤ J → J ≤ T →
        ∑ j ∈ Finset.Ioc J T, Real.exp (-c1 * (j : ℝ) ^ b) ≤
          C_tail * (J : ℝ) ^ K_pow * Real.exp (-c1 * (J : ℝ) ^ b) := by
  let K_pow : ℕ := ⌈1 / b⌉₊
  have hK1 : 1 ≤ K_pow := Nat.ceil_pos.2 (by positivity)
  have hKb : 1 / b ≤ (K_pow : ℝ) := Nat.le_ceil _
  obtain ⟨k_min, hk_min⟩ := exists_nat_gt (2 * (K_pow : ℝ) / c1)
  have hk_min_ge : ∀ k : ℕ, k_min ≤ k →
      ((k + 2 : ℝ) / (k + 1 : ℝ)) ^ K_pow ≤ Real.exp (c1 / 2) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : (k + 2 : ℝ) / (k + 1 : ℝ) = 1 + 1 / ((k : ℝ) + 1) := by
      field_simp [hk_pos.ne']; ring
    have h2 : (1 + 1 / ((k : ℝ) + 1)) ^ K_pow ≤ Real.exp ((K_pow : ℝ) / ((k : ℝ) + 1)) := by
      calc (1 + 1 / ((k : ℝ) + 1)) ^ K_pow
          ≤ (Real.exp (1 / ((k : ℝ) + 1))) ^ K_pow := by
            gcongr
            linarith [Real.add_one_le_exp (1 / ((k : ℝ) + 1))]
        _ = Real.exp ((K_pow : ℝ) * (1 / ((k : ℝ) + 1))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp ((K_pow : ℝ) / ((k : ℝ) + 1)) := by ring_nf
    have h3 : (K_pow : ℝ) / ((k : ℝ) + 1) ≤ c1 / 2 := by
      have hk_gt : 2 * (K_pow : ℝ) / c1 < (k : ℝ) + 1 :=
        hk_min.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
      rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
      have h' : 2 * (K_pow : ℝ) < ((k : ℝ) + 1) * c1 := (div_lt_iff₀ hc1).1 hk_gt
      linarith
    rw [h1]
    exact h2.trans (Real.exp_le_exp.2 h3)
  obtain ⟨J_raw, hJ_raw⟩ := exists_nat_gt ((k_min : ℝ) ^ (1 / b))
  let J0 : ℕ := max J_raw 1
  let r_geom : ℝ := Real.exp (-c1 / 2)
  have hr_lt1 : r_geom < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hr_pos : 0 < r_geom := Real.exp_pos _
  let C_tail : ℝ := 2 ^ K_pow * Real.exp c1 / (1 - r_geom)
  have h1mr_init : 0 < 1 - r_geom := sub_pos.2 hr_lt1
  refine ⟨K_pow, J0, C_tail, hK1, le_max_right _ _, by positivity, ?_⟩
  intro J T hJ hJT
  have hJ1 : 1 ≤ J := le_trans (le_max_right J_raw 1) hJ
  let k0 : ℕ := ⌊(J : ℝ) ^ b⌋₊
  let kT : ℕ := ⌊(T : ℝ) ^ b⌋₊
  have hk0_ge : k_min ≤ k0 := by
    have hJ_gt : (k_min : ℝ) ^ (1 / b) < (J : ℝ) :=
      hJ_raw.trans_le (Nat.cast_le.2 (le_trans (le_max_left J_raw 1) hJ))
    have hpow : (k_min : ℝ) ≤ (J : ℝ) ^ b := by
      calc (k_min : ℝ) = ((k_min : ℝ) ^ (1 / b)) ^ b := by
            rw [← Real.rpow_mul (Nat.cast_nonneg k_min), one_div_mul_cancel hb0.ne', Real.rpow_one]
        _ ≤ (J : ℝ) ^ b := Real.rpow_le_rpow (by positivity) hJ_gt.le hb0.le
    exact Nat.le_floor hpow
  have hk0_le_kT : k0 ≤ kT := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow (Nat.cast_nonneg J) (Nat.cast_le.2 hJT) hb0.le
  have hmaps : ∀ j ∈ Finset.Ioc J T, ⌊(j : ℝ) ^ b⌋₊ ∈ Finset.Icc k0 kT := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    rw [Finset.mem_Icc]
    refine ⟨Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg J) (by exact_mod_cast hj.1.le) hb0.le),
      Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg j) (by exact_mod_cast hj.2) hb0.le)⟩
  have hgroup : ∑ j ∈ Finset.Ioc J T, Real.exp (-c1 * (j : ℝ) ^ b) ≤
      ∑ k ∈ Finset.Icc k0 kT, ((k + 1 : ℝ) ^ K_pow * Real.exp (-c1 * (k : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun k _ => ?_
    let Fk : Finset ℕ := (Finset.Ioc J T).filter (fun j : ℕ => ⌊(j : ℝ) ^ b⌋₊ = k)
    have hterm : ∀ j ∈ Fk, Real.exp (-c1 * (j : ℝ) ^ b) ≤ Real.exp (-c1 * (k : ℝ)) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hk_le : (k : ℝ) ≤ (j : ℝ) ^ b := by
        rw [← hj.2]
        exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg j) b)
      apply Real.exp_le_exp.2
      nlinarith
    have hcard_le : Fk.card ≤ (k + 1) ^ K_pow := by
      have hsub : Fk ⊆ Finset.range ((k + 1) ^ K_pow) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_range]
        have hlt_b : (j : ℝ) ^ b < (k : ℝ) + 1 := by
          have := Nat.lt_floor_add_one ((j : ℝ) ^ b)
          rwa [hj.2] at this
        have hjR_lt : (j : ℝ) < ((k + 1 : ℝ)) ^ K_pow := by
          calc (j : ℝ) = ((j : ℝ) ^ b) ^ (1 / b) := by
                rw [← Real.rpow_mul (Nat.cast_nonneg j), mul_one_div_cancel hb0.ne', Real.rpow_one]
            _ < ((k : ℝ) + 1) ^ (1 / b) :=
                Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg j) b) hlt_b (by positivity)
            _ ≤ ((k : ℝ) + 1) ^ (K_pow : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) hKb
            _ = (k + 1 : ℝ) ^ K_pow := Real.rpow_natCast _ K_pow
        exact_mod_cast hjR_lt
      calc Fk.card ≤ (Finset.range ((k + 1) ^ K_pow)).card := Finset.card_le_card hsub
        _ = (k + 1) ^ K_pow := Finset.card_range _
    calc ∑ j ∈ Fk, Real.exp (-c1 * (j : ℝ) ^ b)
        ≤ ∑ _j ∈ Fk, Real.exp (-c1 * (k : ℝ)) := Finset.sum_le_sum hterm
      _ = (Fk.card : ℝ) * Real.exp (-c1 * (k : ℝ)) := by simp
      _ ≤ ((k + 1 : ℝ) ^ K_pow) * Real.exp (-c1 * (k : ℝ)) := by
          gcongr
          exact_mod_cast hcard_le
  have hind : ∀ d : ℕ,
      (((k0 + d : ℕ) : ℝ) + 1) ^ K_pow * Real.exp (-c1 * ((k0 + d : ℕ) : ℝ)) ≤
        ((k0 + 1 : ℝ) ^ K_pow * Real.exp (-c1 * (k0 : ℝ))) * r_geom ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hk_ge : k_min ≤ k0 + d := hk0_ge.trans (Nat.le_add_right k0 d)
      have hrat := hk_min_ge (k0 + d) hk_ge
      have hpos1 : (0 : ℝ) < ((k0 + d : ℕ) : ℝ) + 1 := by positivity
      have hstep1 : (((k0 + (d + 1) : ℕ) : ℝ) + 1) ^ K_pow ≤
          (((k0 + d : ℕ) : ℝ) + 1) ^ K_pow * Real.exp (c1 / 2) := by
        have hcast : (((k0 + (d + 1) : ℕ) : ℝ) + 1) = ((k0 + d : ℕ) : ℝ) + 2 := by
          push_cast; ring
        rw [hcast]
        have hdiv : (((k0 + d : ℕ) : ℝ) + 2) ^ K_pow =
            (((k0 + d : ℕ) : ℝ) + 1) ^ K_pow *
              ((((k0 + d : ℕ) : ℝ) + 2) / (((k0 + d : ℕ) : ℝ) + 1)) ^ K_pow := by
          rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero K_pow hpos1.ne')]
        rw [hdiv]
        gcongr
      have hstep2 : Real.exp (-c1 * ((k0 + (d + 1) : ℕ) : ℝ)) =
          Real.exp (-c1 * ((k0 + d : ℕ) : ℝ)) * Real.exp (-c1) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      have hre : Real.exp (c1 / 2) * Real.exp (-c1) = r_geom := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (((k0 + (d + 1) : ℕ) : ℝ) + 1) ^ K_pow * Real.exp (-c1 * ((k0 + (d + 1) : ℕ) : ℝ))
          ≤ ((((k0 + d : ℕ) : ℝ) + 1) ^ K_pow * Real.exp (c1 / 2)) *
              (Real.exp (-c1 * ((k0 + d : ℕ) : ℝ)) * Real.exp (-c1)) := by
            rw [hstep2]
            exact mul_le_mul_of_nonneg_right hstep1 (by positivity)
        _ = ((((k0 + d : ℕ) : ℝ) + 1) ^ K_pow * Real.exp (-c1 * ((k0 + d : ℕ) : ℝ))) * r_geom := by
            rw [← hre]; ring
        _ ≤ ((k0 + 1 : ℝ) ^ K_pow * Real.exp (-c1 * (k0 : ℝ))) * r_geom ^ d * r_geom :=
            mul_le_mul_of_nonneg_right ih hr_pos.le
        _ = ((k0 + 1 : ℝ) ^ K_pow * Real.exp (-c1 * (k0 : ℝ))) * r_geom ^ (d + 1) := by
            rw [pow_succ]; ring
  have hsum_geom : ∑ k ∈ Finset.Icc k0 kT, ((k + 1 : ℝ) ^ K_pow * Real.exp (-c1 * (k : ℝ))) ≤
      ((k0 + 1 : ℝ) ^ K_pow * Real.exp (-c1 * (k0 : ℝ))) / (1 - r_geom) := by
    have hbij : ∑ k ∈ Finset.Icc k0 kT, ((k + 1 : ℝ) ^ K_pow * Real.exp (-c1 * (k : ℝ))) =
        ∑ d ∈ Finset.range (kT - k0 + 1),
          (((k0 + d : ℕ) : ℝ) + 1) ^ K_pow * Real.exp (-c1 * ((k0 + d : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun k _ => k - k0) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        dsimp only
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_Icc] at hk₁ hk₂
        dsimp only at h
        omega
      · intro d hd
        rw [Finset.mem_range] at hd
        refine ⟨k0 + d, Finset.mem_Icc.2 ⟨Nat.le_add_right k0 d, by omega⟩, ?_⟩
        dsimp only
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hkk0 : k0 + (k - k0) = k := by omega
        dsimp only
        rw [hkk0]
    rw [hbij]
    calc ∑ d ∈ Finset.range (kT - k0 + 1),
          (((k0 + d : ℕ) : ℝ) + 1) ^ K_pow * Real.exp (-c1 * ((k0 + d : ℕ) : ℝ))
        ≤ ∑ d ∈ Finset.range (kT - k0 + 1),
            ((k0 + 1 : ℝ) ^ K_pow * Real.exp (-c1 * (k0 : ℝ))) * r_geom ^ d :=
          Finset.sum_le_sum fun d _ => hind d
      _ = ((k0 + 1 : ℝ) ^ K_pow * Real.exp (-c1 * (k0 : ℝ))) *
            ∑ d ∈ Finset.range (kT - k0 + 1), r_geom ^ d := by
          rw [← Finset.mul_sum]
      _ ≤ ((k0 + 1 : ℝ) ^ K_pow * Real.exp (-c1 * (k0 : ℝ))) * (1 / (1 - r_geom)) := by
          gcongr
          rw [geom_sum_eq hr_lt1.ne]
          have h1mr : 0 < 1 - r_geom := sub_pos.2 hr_lt1
          rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_div_iff_of_pos_right h1mr]
          have hrn : 0 ≤ r_geom ^ (kT - k0 + 1) := pow_nonneg hr_pos.le _
          linarith
      _ = ((k0 + 1 : ℝ) ^ K_pow * Real.exp (-c1 * (k0 : ℝ))) / (1 - r_geom) := by ring
  have hk0_pow : (k0 + 1 : ℝ) ^ K_pow ≤ 2 ^ K_pow * (J : ℝ) ^ K_pow := by
    have hk0_le_J : (k0 : ℝ) + 1 ≤ 2 * (J : ℝ) := by
      have hk0_le_Jb : (k0 : ℝ) ≤ (J : ℝ) ^ b := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg J) b)
      have hJb_le_J : (J : ℝ) ^ b ≤ (J : ℝ) := by
        calc (J : ℝ) ^ b ≤ (J : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hJ1) hb1
          _ = (J : ℝ) := Real.rpow_one _
      have h1_le_J : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      linarith
    calc (k0 + 1 : ℝ) ^ K_pow
        ≤ (2 * (J : ℝ)) ^ K_pow := by gcongr
      _ = 2 ^ K_pow * (J : ℝ) ^ K_pow := by rw [mul_pow]
  have hk0_exp : Real.exp (-c1 * (k0 : ℝ)) ≤ Real.exp c1 * Real.exp (-c1 * (J : ℝ) ^ b) := by
    have hJ_lt : (J : ℝ) ^ b < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  have h1mr_pos : 0 < 1 - r_geom := sub_pos.2 hr_lt1
  calc ∑ j ∈ Finset.Ioc J T, Real.exp (-c1 * (j : ℝ) ^ b)
      ≤ ∑ k ∈ Finset.Icc k0 kT, ((k + 1 : ℝ) ^ K_pow * Real.exp (-c1 * (k : ℝ))) := hgroup
    _ ≤ ((k0 + 1 : ℝ) ^ K_pow * Real.exp (-c1 * (k0 : ℝ))) / (1 - r_geom) := hsum_geom
    _ ≤ ((2 ^ K_pow * (J : ℝ) ^ K_pow) * (Real.exp c1 * Real.exp (-c1 * (J : ℝ) ^ b))) / (1 - r_geom) := by
        gcongr
    _ = C_tail * (J : ℝ) ^ K_pow * Real.exp (-c1 * (J : ℝ) ^ b) := by
        dsimp [C_tail]; ring

end AnalyticHelpers

section MeshSetup

private noncomputable def meshX (a : ℝ) (j : ℕ) : ℝ :=
  Real.exp ((j : ℝ) ^ a)

private noncomputable def meshI (a : ℝ) (j : ℕ) : Finset ℕ :=
  Finset.Ico ⌈meshX a j⌉₊ ⌈meshX a (j + 1)⌉₊

private lemma meshX_pos (a : ℝ) (j : ℕ) : 0 < meshX a j := Real.exp_pos _

private lemma meshX_mono {a : ℝ} (ha : 0 ≤ a) : Monotone (meshX a) := by
  intro i j hij
  apply Real.exp_le_exp.2
  exact Real.rpow_le_rpow (Nat.cast_nonneg i) (Nat.cast_le.2 hij) ha

private lemma mesh_interval_inclusion {η : ℝ} (hη : 0 < η) (j : ℕ) (hj : 1 ≤ j) :
    let a : ℝ := 1 / (2 + η)
    meshX a j + (a / 2) * meshX a j / (Real.log (meshX a j)) ^ (1 + η) < meshX a (j + 1) := by
  intro a
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by
    dsimp [a]
    rw [div_lt_one (by linarith)]
    linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hj
  have hdiff := (rpow_diff_bounds ha0 ha1 hj_pos (by linarith : (j : ℝ) < (j : ℝ) + 1)).1
  have hdiff_cast : ((j + 1 : ℕ) : ℝ) ^ a - (j : ℝ) ^ a ≥ a * ((j + 1 : ℝ)) ^ (a - 1) := by
    have h1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [h1]
    linarith
  have hrat : (j : ℝ) ^ (a - 1) ≤ 2 * ((j + 1 : ℝ)) ^ (a - 1) := by
    have h1ma0 : 0 ≤ 1 - a := by linarith
    have h1ma1 : 1 - a ≤ 1 := by linarith
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have hdiv_ge1 : (1 : ℝ) ≤ ((j : ℝ) + 1) / (j : ℝ) := by
      rw [one_le_div hj_pos]; linarith
    have hpow : (((j : ℝ) + 1) / (j : ℝ)) ^ (1 - a) ≤ ((j : ℝ) + 1) / (j : ℝ) := by
      calc (((j : ℝ) + 1) / (j : ℝ)) ^ (1 - a)
          ≤ (((j : ℝ) + 1) / (j : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hdiv_ge1 h1ma1
        _ = ((j : ℝ) + 1) / (j : ℝ) := Real.rpow_one _
    have hle2 : ((j : ℝ) + 1) / (j : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hj_pos]
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hpow2 : ((j + 1 : ℝ)) ^ (1 - a) ≤ 2 * (j : ℝ) ^ (1 - a) := by
      have hdiv_pow : (((j : ℝ) + 1) / (j : ℝ)) ^ (1 - a) =
          ((j + 1 : ℝ)) ^ (1 - a) / (j : ℝ) ^ (1 - a) :=
        Real.div_rpow hj1_pos.le hj_pos.le _
      rw [hdiv_pow, div_le_iff₀ (Real.rpow_pos_of_pos hj_pos _)] at hpow
      calc ((j + 1 : ℝ)) ^ (1 - a)
          ≤ ((j : ℝ) + 1) / (j : ℝ) * (j : ℝ) ^ (1 - a) := hpow
        _ ≤ 2 * (j : ℝ) ^ (1 - a) := mul_le_mul_of_nonneg_right hle2 (Real.rpow_pos_of_pos hj_pos _).le
    have hneg1 : (j : ℝ) ^ (a - 1) = ((j : ℝ) ^ (1 - a))⁻¹ := by
      rw [← Real.rpow_neg hj_pos.le]; congr 1; ring
    have hneg2 : ((j + 1 : ℝ)) ^ (a - 1) = (((j + 1 : ℝ)) ^ (1 - a))⁻¹ := by
      rw [← Real.rpow_neg hj1_pos.le]; congr 1; ring
    rw [hneg1, hneg2]
    have hp1 : 0 < (j : ℝ) ^ (1 - a) := Real.rpow_pos_of_pos hj_pos _
    have hp2 : 0 < ((j + 1 : ℝ)) ^ (1 - a) := Real.rpow_pos_of_pos hj1_pos _
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hp1 hp2]
    linarith
  have hlog : Real.log (meshX a j) = (j : ℝ) ^ a := by simp [meshX]
  have hrpow_log : (Real.log (meshX a j)) ^ (1 + η) = (j : ℝ) ^ (1 - a) := by
    rw [hlog, ← Real.rpow_mul hj_pos.le]
    congr 1
    dsimp [a]
    field_simp [show (2 + η : ℝ) ≠ 0 by linarith]
    ring
  have hinv : ((j : ℝ) ^ (1 - a))⁻¹ = (j : ℝ) ^ (a - 1) := by
    rw [← Real.rpow_neg hj_pos.le]; congr 1; ring
  have hstep_pos : 0 < (a / 2) * (j : ℝ) ^ (a - 1) := by positivity
  have hstep_lt : (a / 2) * (j : ℝ) ^ (a - 1) ≤ ((j + 1 : ℕ) : ℝ) ^ a - (j : ℝ) ^ a := by
    calc (a / 2) * (j : ℝ) ^ (a - 1)
        ≤ (a / 2) * (2 * ((j + 1 : ℝ)) ^ (a - 1)) := by gcongr
      _ = a * ((j + 1 : ℝ)) ^ (a - 1) := by ring
      _ ≤ ((j + 1 : ℕ) : ℝ) ^ a - (j : ℝ) ^ a := hdiff_cast
  have hexp_lt : 1 + (a / 2) * (j : ℝ) ^ (a - 1) <
      Real.exp (((j + 1 : ℕ) : ℝ) ^ a - (j : ℝ) ^ a) := by
    calc 1 + (a / 2) * (j : ℝ) ^ (a - 1)
        < Real.exp ((a / 2) * (j : ℝ) ^ (a - 1)) := by
          linarith [Real.add_one_lt_exp hstep_pos.ne']
      _ ≤ Real.exp (((j + 1 : ℕ) : ℝ) ^ a - (j : ℝ) ^ a) := Real.exp_le_exp.2 hstep_lt
  calc meshX a j + (a / 2) * meshX a j / (Real.log (meshX a j)) ^ (1 + η)
      = meshX a j * (1 + (a / 2) * ((j : ℝ) ^ (1 - a))⁻¹) := by
        rw [hrpow_log]; ring
    _ = meshX a j * (1 + (a / 2) * (j : ℝ) ^ (a - 1)) := by rw [hinv]
    _ < meshX a j * Real.exp (((j + 1 : ℕ) : ℝ) ^ a - (j : ℝ) ^ a) :=
        mul_lt_mul_of_pos_left hexp_lt (meshX_pos a j)
    _ = meshX a (j + 1) := by
        dsimp [meshX]
        rw [← Real.exp_add]
        congr 1
        ring

private structure MeshData (r : ℕ) (η : ℝ) where
  a : ℝ
  ha_eq : a = 1 / (2 + η)
  ha0 : 0 < a
  ha_lt : a < 1 / 2
  ha1 : a < 1
  j₀ : ℕ
  hj₀ : 2 ≤ j₀
  K : ℝ
  hK_pos : 0 < K
  w : ℕ → ℝ
  hw_nonneg : ∀ i, 0 ≤ w i
  hw_sum : Summable w
  Q : ℕ → ℝ
  Q_inf : ℝ
  hQ_inf_pos : 0 < Q_inf
  hQ_bounds : ∀ j, Q_inf ≤ Q j ∧ Q j ≤ 1
  hQ_anti : ∀ j, Q (j + 1) ≤ Q j
  hQ_step : ∀ j, j₀ ≤ j → Q j / Q (j - 1) = Real.exp (-w j)
  hx_ge3 : ∀ j, j₀ - 1 ≤ j → (3 : ℝ) < meshX a j
  hI_card_lower : ∀ j, j₀ - 1 ≤ j →
    (a / 4) * meshX a j * (j : ℝ) ^ (a - 1) ≤ ((meshI a j).card : ℝ)
  hI_nonempty : ∀ j, j₀ - 1 ≤ j → (meshI a j).Nonempty
  hx_step_double : ∀ j, j₀ - 1 ≤ j → meshX a (j + 1) ≤ 2 * meshX a j
  hx_double : ∀ j, j₀ ≤ j → meshX a (j + 1) ≤ 2 * meshX a (j - 1)
  hpair_repair : ∀ j, j₀ ≤ j → ∀ n ∈ meshI a (j - 1), ∀ m ∈ meshI a j,
    2 ≤ n ∧ n ≤ m ∧ m ≤ 2 * n ∧
    Q j / Q (j - 1) ≤ 1 - ((2 + (4 + 8 * (r - 1)) * Nat.choose (r - 1) 2 : ℕ) : ℝ) *
      (((m - n : ℕ) : ℝ) / (n : ℝ)) ^ 2

private lemma build_mesh_data (r : ℕ) (η : ℝ) (hη : 0 < η) : Nonempty (MeshData r η) := by
  let a : ℝ := 1 / (2 + η)
  have ha_eq : a = 1 / (2 + η) := rfl
  have ha0 : 0 < a := by positivity
  have ha_lt : a < 1 / 2 := by
    dsimp [a]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have ha1 : a < 1 := by linarith
  let C_r : ℕ := 2 + (4 + 8 * (r - 1)) * Nat.choose (r - 1) 2
  let K : ℝ := (C_r : ℝ) * (8 * a) ^ 2 + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨N₁, hN₁_ge1, hN₁⟩ :=
    exists_nat_rpow_le (p := a - 1) (by linarith) (B := 1 / (8 * a)) (by positivity)
  obtain ⟨N₂, hN₂_ge1, hN₂⟩ :=
    exists_nat_rpow_le (p := 2 * a - 2) (by linarith) (B := 1 / (2 * K)) (by positivity)
  obtain ⟨N₃, hN₃_ge1, hN₃⟩ := exp_rpow_dominates_pow (by norm_num : (0 : ℝ) < 1) ha0 0 3
  obtain ⟨N₄, hN₄_ge1, hN₄⟩ := exp_rpow_dominates_pow (by norm_num : (0 : ℝ) < 1) ha0 1 (4 / a)
  let j₀ : ℕ := max (max (N₁ + 1) N₂) (max (N₃ + 1) (max (N₄ + 1) 2))
  have hj₀ : 2 ≤ j₀ := by omega
  let w : ℕ → ℝ := fun i => if j₀ ≤ i then 2 * K * (i : ℝ) ^ (2 * a - 2) else 0
  have hw_nonneg : ∀ i, 0 ≤ w i := by
    intro i; dsimp [w]; split_ifs <;> positivity
  have hw_sum : Summable w := by
    have hsum : Summable (fun i : ℕ => 2 * K * (i : ℝ) ^ (2 * a - 2)) :=
      (Real.summable_nat_rpow.2 (by linarith)).mul_left (2 * K)
    refine Summable.of_nonneg_of_le hw_nonneg (fun i => ?_) hsum
    dsimp [w]; split_ifs <;> [exact le_rfl; positivity]
  let Q : ℕ → ℝ := fun j => Real.exp (- ∑ i ∈ Finset.range (j + 1), w i)
  let Q_inf : ℝ := Real.exp (- ∑' i, w i)
  have hQ_inf_pos : 0 < Q_inf := Real.exp_pos _
  have hQ_bounds : ∀ j, Q_inf ≤ Q j ∧ Q j ≤ 1 := by
    intro j
    have hsum_le : ∑ i ∈ Finset.range (j + 1), w i ≤ ∑' i, w i :=
      hw_sum.sum_le_tsum (Finset.range (j + 1)) (fun i _ => hw_nonneg i)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (j + 1), w i :=
      Finset.sum_nonneg fun i _ => hw_nonneg i
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_one_iff.2 (by linarith)⟩
  have hQ_anti : ∀ j, Q (j + 1) ≤ Q j := by
    intro j
    apply Real.exp_le_exp.2
    rw [neg_le_neg_iff, Finset.sum_range_succ w (j + 1)]
    linarith [hw_nonneg (j + 1)]
  have hQ_step : ∀ j, j₀ ≤ j → Q j / Q (j - 1) = Real.exp (-w j) := by
    intro j hj
    have hj1 : 1 ≤ j := by omega
    have hpred : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
    dsimp [Q]
    rw [hpred, ← Real.exp_sub, Finset.sum_range_succ]
    congr 1
    ring
  have hx_ge3 : ∀ j, j₀ - 1 ≤ j → (3 : ℝ) < meshX a j := by
    intro j hj
    have hN3_le : N₃ ≤ j := by
      have : N₃ + 1 ≤ j₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    simpa [meshX] using hN₃ j hN3_le
  have hsmall1 : ∀ j, j₀ - 1 ≤ j → 4 * a * (j : ℝ) ^ (a - 1) ≤ 1 / 2 := by
    intro j hj
    have hN1_le : N₁ ≤ j := by
      have : N₁ + 1 ≤ j₀ := le_trans (le_max_left _ _) (le_max_left _ _)
      omega
    have h1 := hN₁ j hN1_le
    calc 4 * a * (j : ℝ) ^ (a - 1) ≤ 4 * a * (1 / (8 * a)) := by gcongr
      _ = 1 / 2 := by field_simp [ha0.ne']; ring
  have hsmall2 : ∀ j, j₀ ≤ j → K * (j : ℝ) ^ (2 * a - 2) ≤ 1 / 2 := by
    intro j hj
    have hN2_le : N₂ ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
    have h1 := hN₂ j hN2_le
    calc K * (j : ℝ) ^ (2 * a - 2) ≤ K * (1 / (2 * K)) := by gcongr
      _ = 1 / 2 := by field_simp [hK_pos.ne']
  have hdiff_upper : ∀ j, 2 ≤ j →
      ((j + 1 : ℕ) : ℝ) ^ a - ((j - 1 : ℕ) : ℝ) ^ a ≤ 4 * a * (j : ℝ) ^ (a - 1) := by
    intro j hj2
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
      have : 0 < j - 1 := by omega
      exact Nat.cast_pos.2 this
    have hlt : ((j - 1 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j - 1 < j + 1)
    have hdiff := (rpow_diff_bounds ha0 ha1 hj1_pos hlt).2
    have hdiff_len : ((j + 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ) = 2 := by
      have h1 : 1 ≤ j := by omega
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub h1, Nat.cast_one]
      ring
    have hj_le_2jm1 : (j : ℝ) ≤ 2 * ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * (j - 1))
    have hpow_jm1 : ((j - 1 : ℕ) : ℝ) ^ (a - 1) ≤ 2 * (j : ℝ) ^ (a - 1) := by
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (by omega)
      have h1ma : 0 ≤ 1 - a := by linarith
      have h1ma1 : 1 - a ≤ 1 := by linarith
      have h2pow : (2 : ℝ) ^ (1 - a) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - a) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h1ma1
          _ = 2 := Real.rpow_one _
      have hdiv_le : ((j : ℝ) / 2) ≤ ((j - 1 : ℕ) : ℝ) := by linarith
      calc ((j - 1 : ℕ) : ℝ) ^ (a - 1)
          ≤ ((j : ℝ) / 2) ^ (a - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hdiv_le (by linarith)
        _ = (2 : ℝ) ^ (1 - a) * (j : ℝ) ^ (a - 1) := by
            rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              show -(a - 1) = 1 - a by ring, mul_comm]
        _ ≤ 2 * (j : ℝ) ^ (a - 1) := by gcongr
    rw [hdiff_len] at hdiff
    calc ((j + 1 : ℕ) : ℝ) ^ a - ((j - 1 : ℕ) : ℝ) ^ a
        ≤ a * ((j - 1 : ℕ) : ℝ) ^ (a - 1) * 2 := hdiff
      _ ≤ a * (2 * (j : ℝ) ^ (a - 1)) * 2 := by gcongr
      _ = 4 * a * (j : ℝ) ^ (a - 1) := by ring
  have hx_double : ∀ j, j₀ ≤ j → meshX a (j + 1) ≤ 2 * meshX a (j - 1) := by
    intro j hj
    have hj2 : 2 ≤ j := hj₀.trans hj
    have hdu := (hdiff_upper j hj2).trans (hsmall1 j (by omega))
    have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) ^ a - ((j - 1 : ℕ) : ℝ) ^ a := by
      have : ((j - 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j - 1 ≤ j + 1)
      linarith [Real.rpow_le_rpow (Nat.cast_nonneg _) this ha0.le]
    have hexp := exp_sub_one_le_two_mul hnn hdu
    have hexp2 : Real.exp (((j + 1 : ℕ) : ℝ) ^ a - ((j - 1 : ℕ) : ℝ) ^ a) ≤ 2 := by linarith
    calc meshX a (j + 1)
        = meshX a (j - 1) * Real.exp (((j + 1 : ℕ) : ℝ) ^ a - ((j - 1 : ℕ) : ℝ) ^ a) := by
          dsimp [meshX]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ meshX a (j - 1) * 2 := mul_le_mul_of_nonneg_left hexp2 (meshX_pos a _).le
      _ = 2 * meshX a (j - 1) := by ring
  have hx_step_double : ∀ j, j₀ - 1 ≤ j → meshX a (j + 1) ≤ 2 * meshX a j := by
    intro j hj
    have hj1 : 1 ≤ j := by omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hj1
    have hdiff := (rpow_diff_bounds ha0 ha1 hj_pos (by linarith : (j : ℝ) < (j : ℝ) + 1)).2
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    have hdu : ((j + 1 : ℕ) : ℝ) ^ a - (j : ℝ) ^ a ≤ 1 / 2 := by
      have h1 : ((j + 1 : ℕ) : ℝ) ^ a - (j : ℝ) ^ a ≤ a * (j : ℝ) ^ (a - 1) := by
        rw [hcast]; linarith
      have h2 := hsmall1 j hj
      have ha_nn : 0 ≤ a * (j : ℝ) ^ (a - 1) := by positivity
      linarith
    have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) ^ a - (j : ℝ) ^ a := by
      have hle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
      linarith [Real.rpow_le_rpow (Nat.cast_nonneg _) hle ha0.le]
    have hexp := exp_sub_one_le_two_mul hnn hdu
    have hexp2 : Real.exp (((j + 1 : ℕ) : ℝ) ^ a - (j : ℝ) ^ a) ≤ 2 := by linarith
    calc meshX a (j + 1)
        = meshX a j * Real.exp (((j + 1 : ℕ) : ℝ) ^ a - (j : ℝ) ^ a) := by
          dsimp [meshX]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ meshX a j * 2 := mul_le_mul_of_nonneg_left hexp2 (meshX_pos a j).le
      _ = 2 * meshX a j := by ring
  have hI_card_lower : ∀ j, j₀ - 1 ≤ j →
      (a / 4) * meshX a j * (j : ℝ) ^ (a - 1) ≤ ((meshI a j).card : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := by omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hj1
    have hN4_le : N₄ ≤ j := by
      have : N₄ + 1 ≤ j₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      omega
    have hexp_ge : (4 / a) * (j : ℝ) < meshX a j := by
      simpa [meshX] using hN₄ j hN4_le
    have hpow_ge : (j : ℝ) ^ (-1 : ℝ) ≤ (j : ℝ) ^ (a - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj1) (by linarith)
    have hinv_j : (j : ℝ) ^ (-1 : ℝ) = (j : ℝ)⁻¹ := Real.rpow_neg_one (j : ℝ)
    have hterm_ge1 : 1 ≤ (a / 4) * meshX a j * (j : ℝ) ^ (a - 1) := by
      have hpos1 : 0 ≤ (a / 4) * meshX a j := by have := meshX_pos a j; positivity
      have hpos2 : 0 ≤ (j : ℝ)⁻¹ := by positivity
      calc (1 : ℝ) = ((a / 4) * ((4 / a) * (j : ℝ))) * (j : ℝ)⁻¹ := by
            field_simp [ha0.ne', hj_pos.ne']
        _ ≤ ((a / 4) * meshX a j) * (j : ℝ) ^ (a - 1) := by
            refine mul_le_mul ?_ (by simpa [hinv_j] using hpow_ge) hpos2 hpos1
            exact mul_le_mul_of_nonneg_left hexp_ge.le (by positivity)
    have hlen : (a / 2) * meshX a j * (j : ℝ) ^ (a - 1) ≤ meshX a (j + 1) - meshX a j := by
      have hinc := mesh_interval_inclusion hη j hj1
      dsimp only at hinc
      have hlog : Real.log (meshX a j) = (j : ℝ) ^ a := by simp [meshX]
      have hrpow_log : (Real.log (meshX a j)) ^ (1 + η) = (j : ℝ) ^ (1 - a) := by
        rw [hlog, ← Real.rpow_mul hj_pos.le]
        congr 1; dsimp [a]; field_simp [show (2 + η : ℝ) ≠ 0 by linarith]; ring
      have hinv : ((j : ℝ) ^ (1 - a))⁻¹ = (j : ℝ) ^ (a - 1) := by
        rw [← Real.rpow_neg hj_pos.le]; congr 1; ring
      have hEq : (a / 2) * meshX a j * (j : ℝ) ^ (a - 1) =
          a / 2 * meshX a j / (Real.log (meshX a j)) ^ (1 + η) := by
        rw [hrpow_log]
        simp_rw [div_eq_mul_inv]
        rw [hinv]
      linarith
    have hceil_le : ⌈meshX a j⌉₊ ≤ ⌈meshX a (j + 1)⌉₊ :=
      Nat.ceil_mono (meshX_mono ha0.le (Nat.le_succ j))
    have hcard_sub : ((meshI a j).card : ℝ) = (⌈meshX a (j + 1)⌉₊ : ℝ) - (⌈meshX a j⌉₊ : ℝ) := by
      rw [meshI, Nat.card_Ico, Nat.cast_sub hceil_le]
    have hc1 : meshX a (j + 1) ≤ (⌈meshX a (j + 1)⌉₊ : ℝ) := Nat.le_ceil _
    have hc2 : (⌈meshX a j⌉₊ : ℝ) < meshX a j + 1 := Nat.ceil_lt_add_one (meshX_pos a j).le
    rw [hcard_sub]
    linarith
  have hI_nonempty : ∀ j, j₀ - 1 ≤ j → (meshI a j).Nonempty := by
    intro j hj
    rw [← Finset.card_pos]
    have hj1 : 1 ≤ j := by omega
    have hcardR := hI_card_lower j hj
    have hpos : (0 : ℝ) < (a / 4) * meshX a j * (j : ℝ) ^ (a - 1) := by
      have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hj1
      have : 0 < meshX a j := meshX_pos a j
      positivity
    exact_mod_cast (hpos.trans_le hcardR)
  have hpair_repair : ∀ j, j₀ ≤ j → ∀ n ∈ meshI a (j - 1), ∀ m ∈ meshI a j,
      2 ≤ n ∧ n ≤ m ∧ m ≤ 2 * n ∧
      Q j / Q (j - 1) ≤ 1 - ((2 + (4 + 8 * (r - 1)) * Nat.choose (r - 1) 2 : ℕ) : ℝ) *
        (((m - n : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
    intro j hj n hn m hm
    have hj1 : 1 ≤ j := by omega
    have hj2 : 2 ≤ j := hj₀.trans hj
    have hpred : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
    rw [meshI, Finset.mem_Ico, hpred] at hn
    rw [meshI, Finset.mem_Ico] at hm
    have hx_n : meshX a (j - 1) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn.1)
    have h3_n : (3 : ℝ) < (n : ℝ) := (hx_ge3 (j - 1) (by omega)).trans_le hx_n
    have h2n : 2 ≤ n := by
      by_contra hlt
      have : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
      linarith
    have hnm : n ≤ m := Nat.le_of_lt (hn.2.trans_le hm.1)
    have hm_lt_x : (m : ℝ) < meshX a (j + 1) := by
      have hsucc : m + 1 ≤ ⌈meshX a (j + 1)⌉₊ := hm.2
      have hceil := Nat.ceil_lt_add_one (meshX_pos a (j + 1)).le
      have hsuccR : (m : ℝ) + 1 ≤ (⌈meshX a (j + 1)⌉₊ : ℝ) := by exact_mod_cast hsucc
      linarith
    have hmn : m ≤ 2 * n := by
      have h2x : meshX a (j + 1) ≤ 2 * (n : ℝ) := (hx_double j hj).trans (by linarith [hx_n])
      have : (m : ℝ) < (2 * n : ℕ) := by push_cast; linarith
      exact Nat.le_of_lt (by exact_mod_cast this)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hΔnn : 0 ≤ ((j + 1 : ℕ) : ℝ) ^ a - ((j - 1 : ℕ) : ℝ) ^ a := by
      have : ((j - 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j - 1 ≤ j + 1)
      linarith [Real.rpow_le_rpow (Nat.cast_nonneg _) this ha0.le]
    have hΔu : ((j + 1 : ℕ) : ℝ) ^ a - ((j - 1 : ℕ) : ℝ) ^ a ≤ 4 * a * (j : ℝ) ^ (a - 1) :=
      hdiff_upper j hj2
    have hΔ_half : ((j + 1 : ℕ) : ℝ) ^ a - ((j - 1 : ℕ) : ℝ) ^ a ≤ 1 / 2 :=
      hΔu.trans (hsmall1 j (by omega))
    have hexp_sub : Real.exp (((j + 1 : ℕ) : ℝ) ^ a - ((j - 1 : ℕ) : ℝ) ^ a) - 1 ≤
        8 * a * (j : ℝ) ^ (a - 1) := by
      linarith [exp_sub_one_le_two_mul hΔnn hΔ_half]
    have hmn_diff : ((m - n : ℕ) : ℝ) ≤ (n : ℝ) * (8 * a * (j : ℝ) ^ (a - 1)) := by
      rw [Nat.cast_sub hnm]
      calc (m : ℝ) - (n : ℝ)
          ≤ meshX a (j + 1) - meshX a (j - 1) := by linarith
        _ = meshX a (j - 1) * (Real.exp (((j + 1 : ℕ) : ℝ) ^ a - ((j - 1 : ℕ) : ℝ) ^ a) - 1) := by
            dsimp [meshX]; rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
        _ ≤ (n : ℝ) * (8 * a * (j : ℝ) ^ (a - 1)) :=
            mul_le_mul hx_n hexp_sub (sub_nonneg.2 (Real.one_le_exp hΔnn)) hn_pos.le
    have hrat_le : ((m - n : ℕ) : ℝ) / (n : ℝ) ≤ 8 * a * (j : ℝ) ^ (a - 1) := by
      rw [div_le_iff₀ hn_pos]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmn_diff
    have hrat_nn : 0 ≤ ((m - n : ℕ) : ℝ) / (n : ℝ) := by positivity
    have hsq_le : (((m - n : ℕ) : ℝ) / (n : ℝ)) ^ 2 ≤ (8 * a) ^ 2 * (j : ℝ) ^ (2 * a - 2) := by
      calc (((m - n : ℕ) : ℝ) / (n : ℝ)) ^ 2
          ≤ (8 * a * (j : ℝ) ^ (a - 1)) ^ 2 := by gcongr
        _ = (8 * a) ^ 2 * ((j : ℝ) ^ (a - 1)) ^ 2 := by ring
        _ = (8 * a) ^ 2 * (j : ℝ) ^ (2 * a - 2) := by
            congr 1
            rw [← Real.rpow_natCast ((j : ℝ) ^ (a - 1)) 2, ← Real.rpow_mul (Nat.cast_nonneg j)]
            congr 1; norm_num; ring
    have hCr_le : (C_r : ℝ) * (((m - n : ℕ) : ℝ) / (n : ℝ)) ^ 2 ≤ K * (j : ℝ) ^ (2 * a - 2) := by
      have hCK : (C_r : ℝ) * (8 * a) ^ 2 ≤ K := by dsimp [K]; linarith
      calc (C_r : ℝ) * (((m - n : ℕ) : ℝ) / (n : ℝ)) ^ 2
          ≤ (C_r : ℝ) * ((8 * a) ^ 2 * (j : ℝ) ^ (2 * a - 2)) := by gcongr
        _ = ((C_r : ℝ) * (8 * a) ^ 2) * (j : ℝ) ^ (2 * a - 2) := by ring
        _ ≤ K * (j : ℝ) ^ (2 * a - 2) := by gcongr
    have hQ_ratio : Q j / Q (j - 1) = Real.exp (-2 * (K * (j : ℝ) ^ (2 * a - 2))) := by
      rw [hQ_step j hj]
      dsimp [w]
      rw [if_pos hj]
      congr 1; ring
    have hQ_le_one_sub : Q j / Q (j - 1) ≤ 1 - K * (j : ℝ) ^ (2 * a - 2) := by
      rw [hQ_ratio]
      exact exp_neg_two_mul_le_one_sub (by positivity) (hsmall2 j hj)
    refine ⟨h2n, hnm, hmn, ?_⟩
    change Q j / Q (j - 1) ≤ 1 - (C_r : ℝ) * (((m - n : ℕ) : ℝ) / (n : ℝ)) ^ 2
    linarith
  exact ⟨⟨a, ha_eq, ha0, ha_lt, ha1, j₀, hj₀, K, hK_pos, w, hw_nonneg, hw_sum,
    Q, Q_inf, hQ_inf_pos, hQ_bounds, hQ_anti, hQ_step, hx_ge3, hI_card_lower,
    hI_nonempty, hx_step_double, hx_double, hpair_repair⟩⟩

private lemma sum_Ioc_sub {f : ℕ → ℝ} {J T : ℕ} (hJT : J ≤ T) :
    ∑ j ∈ Finset.Ioc J T, (f (j - 1) - f j) = f J - f T := by
  induction T with
  | zero =>
    have : J = 0 := by omega
    subst this; simp
  | succ t ih =>
    rcases eq_or_lt_of_le hJT with rfl | hlt
    · simp
    · have hJt : J ≤ t := Nat.lt_succ_iff.1 hlt
      have hdecomp : Finset.Ioc J (t + 1) = insert (t + 1) (Finset.Ioc J t) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hdecomp, Finset.sum_insert (by simp), ih hJt, Nat.add_sub_cancel]
      ring

private lemma exists_tailMax (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : ∃ n : ℕ, x ≤ (n : ℝ) ∧ 0 < ρ n r) :
    ∃ S : ℝ, 0 < S ∧ (∃ n : ℕ, x ≤ (n : ℝ) ∧ ρ n r = S) ∧
      ∀ n : ℕ, x ≤ (n : ℝ) → ρ n r ≤ S := by
  obtain ⟨n₀, hxn₀, hpos₀⟩ := hx
  have hlim := density_tendsto_zero r hr
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨M, hM⟩ := hlim (ρ n₀ r) hpos₀
  let lo : ℕ := ⌈max x 0⌉₊
  let T : Finset ℕ := Finset.Icc lo (max n₀ M)
  have hlo_le : lo ≤ n₀ := Nat.ceil_le.2 (max_le hxn₀ (Nat.cast_nonneg n₀))
  have hn₀_mem : n₀ ∈ T := Finset.mem_Icc.2 ⟨hlo_le, le_max_left _ _⟩
  obtain ⟨n_star, hn_star_mem, hmax⟩ := T.exists_max_image (fun n => ρ n r) ⟨n₀, hn₀_mem⟩
  have hS_pos : 0 < ρ n_star r := hpos₀.trans_le (hmax n₀ hn₀_mem)
  refine ⟨ρ n_star r, hS_pos, ⟨n_star, ?_, rfl⟩, ?_⟩
  · have hlo_le_star : (lo : ℝ) ≤ (n_star : ℝ) :=
      Nat.cast_le.2 (Finset.mem_Icc.1 hn_star_mem).1
    exact (le_max_left x 0).trans ((Nat.le_ceil (max x 0)).trans hlo_le_star)
  · intro n hxn
    by_cases hn_le : n ≤ max n₀ M
    · have hlo_le_n : lo ≤ n := Nat.ceil_le.2 (max_le hxn (Nat.cast_nonneg n))
      exact hmax n (Finset.mem_Icc.2 ⟨hlo_le_n, hn_le⟩)
    · have hMn : M ≤ n := le_trans (le_max_right n₀ M) (le_of_not_ge hn_le)
      have hlt : dist (ρ n r) 0 < ρ n₀ r := hM n hMn
      have hnn : 0 ≤ ρ n r := by unfold ρ; positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
      exact hlt.le.trans (hmax n₀ hn₀_mem)

end MeshSetup

/-- Near-quadratic successive gaps on arbitrarily large consecutive intervals of length
`c * x / (log x)^(1 + η)`. -/
theorem consecutive_interval_gap (r : ℕ) (hr : 2 ≤ r) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      ∀ m : ℕ, x ≤ (m : ℝ) → (m : ℝ) ≤ x + c * x / (Real.log x) ^ (1 + η) →
        (m : ℝ) ^ 2 * Real.exp (-(4 + ε) * Real.sqrt (Real.log (m : ℝ))) ≤
          ((e m (r + 1) : ℝ) - (e m r : ℝ)) := by
  obtain ⟨md⟩ := build_mesh_data r η hη
  let a : ℝ := md.a
  refine ⟨a / 2, by have := md.ha0; positivity, ?_⟩
  obtain ⟨c_B, hc_B_pos, hBeh⟩ := density_behrend_lower_bound r hr
  rw [eventually_atTop] at hBeh
  obtain ⟨N_B, hN_B⟩ := hBeh
  obtain ⟨J_B_raw, _, hJ_B_raw⟩ :=
    exp_rpow_dominates_pow (by norm_num : (0 : ℝ) < 1) md.ha0 0 (max (N_B : ℝ) 3)
  let J_start : ℕ := max md.j₀ (J_B_raw + 1)
  have hJ_start_j0 : md.j₀ ≤ J_start := le_max_left _ _
  have hex_tail : ∀ j : ℕ, J_start - 1 ≤ j →
      ∃ S : ℝ, 0 < S ∧ (∃ n : ℕ, meshX a j ≤ (n : ℝ) ∧ ρ n r = S) ∧
        ∀ n : ℕ, meshX a j ≤ (n : ℝ) → ρ n r ≤ S := by
    intro j hj
    have hJB : J_B_raw ≤ j := by omega
    have hx_gt : max (N_B : ℝ) 3 < meshX a j := by
      simpa [meshX] using hJ_B_raw j hJB
    let n0 : ℕ := ⌈meshX a j⌉₊
    have hn0_ge : (N_B : ℝ) ≤ (n0 : ℝ) :=
      (le_max_left _ _).trans (hx_gt.le.trans (Nat.le_ceil _))
    have hn0_nat : N_B ≤ n0 := by exact_mod_cast hn0_ge
    have hpos_ρ : 0 < ρ n0 r := by
      have h1 := hN_B n0 hn0_nat
      have h2 : 0 < c_B * Real.exp (-4 * Real.sqrt (Real.log (n0 : ℝ))) := by positivity
      exact h2.trans_le h1
    exact exists_tailMax r hr (meshX a j) ⟨n0, Nat.le_ceil _, hpos_ρ⟩
  let S : ℕ → ℝ := fun j => if hj : J_start - 1 ≤ j then (hex_tail j hj).choose else 1
  have hS_pos : ∀ j, J_start - 1 ≤ j → 0 < S j := fun j hj => by
    dsimp [S]; rw [dif_pos hj]; exact (hex_tail j hj).choose_spec.1
  have hS_wit : ∀ j, J_start - 1 ≤ j →
      ∃ n : ℕ, meshX a j ≤ (n : ℝ) ∧ ρ n r = S j := fun j hj => by
    dsimp [S]; rw [dif_pos hj]; exact (hex_tail j hj).choose_spec.2.1
  have hS_max : ∀ j, J_start - 1 ≤ j →
      ∀ n : ℕ, meshX a j ≤ (n : ℝ) → ρ n r ≤ S j := fun j hj => by
    dsimp [S]; rw [dif_pos hj]; exact (hex_tail j hj).choose_spec.2.2
  let A : ℕ → ℝ := fun j => S j / md.Q j
  let c₁ : ℝ := c_B * Real.exp (-4 * Real.sqrt (Real.log 2))
  have hc₁_pos : 0 < c₁ := by positivity
  have hA_lower : ∀ j, J_start - 1 ≤ j →
      c₁ * Real.exp (-4 * (j : ℝ) ^ (a / 2)) ≤ A j := by
    intro j hj
    have hJB : J_B_raw ≤ j := by omega
    have hx_gt : max (N_B : ℝ) 3 < meshX a j := by
      simpa [meshX] using hJ_B_raw j hJB
    let n0 : ℕ := ⌈meshX a j⌉₊
    have hn0_ge_NB : N_B ≤ n0 := by
      have : (N_B : ℝ) ≤ (n0 : ℝ) := (le_max_left _ _).trans (hx_gt.le.trans (Nat.le_ceil _))
      exact_mod_cast this
    have hn0_gt3 : (3 : ℝ) < (n0 : ℝ) := (le_max_right _ _).trans_lt (hx_gt.trans_le (Nat.le_ceil _))
    have hn0_lt : (n0 : ℝ) < 2 * meshX a j := by
      have hc := Nat.ceil_lt_add_one (meshX_pos a j).le
      have h1x : 1 < meshX a j := lt_of_lt_of_le (by norm_num) (le_max_right (N_B : ℝ) 3 |>.trans hx_gt.le)
      linarith
    have hlog_le : Real.log (n0 : ℝ) ≤ (j : ℝ) ^ a + Real.log 2 := by
      calc Real.log (n0 : ℝ)
          ≤ Real.log (2 * meshX a j) := Real.log_le_log (by linarith) hn0_lt.le
        _ = Real.log 2 + Real.log (meshX a j) := Real.log_mul (by norm_num) (meshX_pos a j).ne'
        _ = (j : ℝ) ^ a + Real.log 2 := by dsimp [meshX]; rw [Real.log_exp]; ring
    have hsqrt_le : Real.sqrt (Real.log (n0 : ℝ)) ≤
        (j : ℝ) ^ (a / 2) + Real.sqrt (Real.log 2) := by
      have hj_nn : 0 ≤ (j : ℝ) ^ a := Real.rpow_nonneg (Nat.cast_nonneg j) a
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc Real.sqrt (Real.log (n0 : ℝ))
          ≤ Real.sqrt ((j : ℝ) ^ a + Real.log 2) := Real.sqrt_le_sqrt hlog_le
        _ ≤ Real.sqrt ((j : ℝ) ^ a) + Real.sqrt (Real.log 2) := sqrt_add_le_sqrt_add hj_nn hlog2_nn
        _ = (j : ℝ) ^ (a / 2) + Real.sqrt (Real.log 2) := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg j)]
            congr 1; ring
    have hS_ge_n0 : c_B * Real.exp (-4 * Real.sqrt (Real.log (n0 : ℝ))) ≤ S j :=
      (hN_B n0 hn0_ge_NB).trans (hS_max j hj n0 (Nat.le_ceil _))
    have hexp_ge : Real.exp (-4 * Real.sqrt (Real.log 2)) * Real.exp (-4 * (j : ℝ) ^ (a / 2)) ≤
        Real.exp (-4 * Real.sqrt (Real.log (n0 : ℝ))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      linarith
    have hS_lower : c₁ * Real.exp (-4 * (j : ℝ) ^ (a / 2)) ≤ S j := by
      calc c₁ * Real.exp (-4 * (j : ℝ) ^ (a / 2))
          = c_B * (Real.exp (-4 * Real.sqrt (Real.log 2)) * Real.exp (-4 * (j : ℝ) ^ (a / 2))) := by
            dsimp [c₁]; ring
        _ ≤ c_B * Real.exp (-4 * Real.sqrt (Real.log (n0 : ℝ))) := by gcongr
        _ ≤ S j := hS_ge_n0
    have hQ_le1 : md.Q j ≤ 1 := (md.hQ_bounds j).2
    have hQ_pos : 0 < md.Q j := md.hQ_inf_pos.trans_le (md.hQ_bounds j).1
    have hS_le_A : S j ≤ A j := by
      dsimp [A]
      rw [le_div_iff₀ hQ_pos]
      exact mul_le_of_le_one_right (hS_pos j hj).le hQ_le1
    exact hS_lower.trans hS_le_A
  have hgap_step : ∀ j, J_start ≤ j → ∀ m ∈ meshI a j,
      md.Q j * (A (j - 1) - A j) ≤ ρ m (r + 1) - ρ m r := by
    intro j hj m hm
    have hj0 : md.j₀ ≤ j := hJ_start_j0.trans hj
    have hQ_eq : md.Q j * (A (j - 1) - A j) = (md.Q j / md.Q (j - 1)) * S (j - 1) - S j := by
      have hQj : md.Q j ≠ 0 := (md.hQ_inf_pos.trans_le (md.hQ_bounds j).1).ne'
      have hQj1 : md.Q (j - 1) ≠ 0 := (md.hQ_inf_pos.trans_le (md.hQ_bounds (j - 1)).1).ne'
      dsimp [A]
      field_simp [hQj, hQj1]
    rw [hQ_eq]
    obtain ⟨n_star, hn_ge, hn_eq⟩ := hS_wit (j - 1) (by omega)
    by_cases hn_big : meshX a j ≤ (n_star : ℝ)
    · have hS_le : S (j - 1) ≤ S j := hn_eq ▸ hS_max j (by omega) n_star hn_big
      have hQ_le : md.Q j ≤ md.Q (j - 1) := by
        have hp : (j - 1) + 1 = j := Nat.sub_add_cancel (by omega)
        simpa [hp] using md.hQ_anti (j - 1)
      have hQ_pos : 0 < md.Q (j - 1) := md.hQ_inf_pos.trans_le (md.hQ_bounds (j - 1)).1
      have hQ_rat : md.Q j / md.Q (j - 1) ≤ 1 := (div_le_one hQ_pos).2 hQ_le
      have hlhs_le : (md.Q j / md.Q (j - 1)) * S (j - 1) - S j ≤ 0 := by
        have h1 : (md.Q j / md.Q (j - 1)) * S (j - 1) ≤ 1 * S (j - 1) :=
          mul_le_mul_of_nonneg_right hQ_rat (hS_pos (j - 1) (by omega)).le
        linarith
      have hrhs_nn : 0 ≤ ρ m (r + 1) - ρ m r := by
        have hF : (F m r : ℝ) ≤ (F m (r + 1) : ℝ) := by exact_mod_cast (F_mono_r (n := m) (Nat.le_succ r))
        have : ρ m r ≤ ρ m (r + 1) := by unfold ρ; gcongr
        linarith
      exact hlhs_le.trans hrhs_nn
    · push_neg at hn_big
      have hn_mem : n_star ∈ meshI a (j - 1) := by
        have hpred : (j - 1) + 1 = j := Nat.sub_add_cancel (by omega)
        rw [meshI, Finset.mem_Ico, hpred]
        refine ⟨Nat.ceil_le.2 hn_ge, ?_⟩
        exact Nat.lt_of_not_ge fun hge => by
          have : meshX a j ≤ (n_star : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hge)
          linarith
      obtain ⟨h2n, hnm, hmn, hpair⟩ := md.hpair_repair j hj0 n_star hn_mem m hm
      have hrep := partial_duplication_repair r n_star m hr h2n hnm hmn
      have hρ_nn : 0 ≤ ρ n_star r := by unfold ρ; positivity
      have hρ_m_le : ρ m r ≤ S j := by
        rw [meshI, Finset.mem_Ico] at hm
        exact hS_max j (by omega) m ((Nat.le_ceil _).trans (by exact_mod_cast hm.1))
      have h1 : (md.Q j / md.Q (j - 1)) * S (j - 1) ≤ ρ m (r + 1) := by
        calc (md.Q j / md.Q (j - 1)) * S (j - 1)
            = (md.Q j / md.Q (j - 1)) * ρ n_star r := by rw [hn_eq]
          _ ≤ (1 - ((2 + (4 + 8 * (r - 1)) * Nat.choose (r - 1) 2 : ℕ) : ℝ) *
                (((m - n_star : ℕ) : ℝ) / (n_star : ℝ)) ^ 2) * ρ n_star r :=
              mul_le_mul_of_nonneg_right hpair hρ_nn
          _ ≤ ρ m (r + 1) := hrep
      linarith
  have ha2_pos : 0 < a / 2 := by have := md.ha0; positivity
  have ha2_le1 : a / 2 ≤ 1 := by linarith [md.ha1]
  have hc2_pos : 0 < 4 + ε / 2 := by positivity
  obtain ⟨K_pow, J0, C_tail, _, _, hC_tail_pos, htail⟩ :=
    tail_exp_rpow_bound ha2_pos ha2_le1 hc2_pos
  obtain ⟨J_dom, _, hJ_dom⟩ :=
    exp_rpow_dominates_pow (by positivity : 0 < ε / 2) ha2_pos K_pow (2 * C_tail / c₁)
  obtain ⟨J_eps, _, hJ_eps⟩ :=
    exp_rpow_dominates_pow (by positivity : 0 < ε / 2) ha2_pos 0 md.Q_inf⁻¹
  intro X
  obtain ⟨J_X, _, hJ_X⟩ :=
    exp_rpow_dominates_pow (by norm_num : (0 : ℝ) < 1) md.ha0 0 (max X 3)
  let J : ℕ := max (max J_start J0) (max J_dom (max J_X J_eps))
  have hJ_start_le : J_start ≤ J := le_trans (le_max_left _ _) (le_max_left _ _)
  have hJ0_le : J0 ≤ J := le_trans (le_max_right _ _) (le_max_left _ _)
  have hJdom_le : J_dom ≤ J := le_trans (le_max_left _ _) (le_max_right _ _)
  have hex_good : ∃ j : ℕ, J < j ∧
      Real.exp (-(4 + ε / 2) * (j : ℝ) ^ (a / 2)) ≤ A (j - 1) - A j := by
    by_contra hnone
    push_neg at hnone
    have hA_J_pos : 0 < A J := by
      have h1 := hA_lower J (by omega)
      have h2 : 0 < c₁ * Real.exp (-4 * (J : ℝ) ^ (a / 2)) := by positivity
      exact h2.trans_le h1
    let δ : ℝ := (1 / 2) * md.Q_inf * A J
    have hδ_pos : 0 < δ := by have := md.hQ_inf_pos; positivity
    have hlim := density_tendsto_zero r hr
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨M_δ, hM_δ⟩ := hlim δ hδ_pos
    obtain ⟨J_T, _, hJ_T⟩ :=
      exp_rpow_dominates_pow (by norm_num : (0 : ℝ) < 1) md.ha0 0 (max (M_δ : ℝ) 1)
    let T : ℕ := max (J + 1) J_T
    have hJT : J ≤ T := by omega
    have hST_lt : S T < δ := by
      obtain ⟨n_T, hn_T_ge, hn_T_eq⟩ := hS_wit T (by omega)
      have hxT : (M_δ : ℝ) ≤ meshX a T := by
        have hlt := hJ_T T (le_max_right _ _)
        dsimp [meshX] at *; simp only [one_mul, pow_zero, mul_one] at hlt
        exact (le_max_left _ _).trans hlt.le
      have hn_T_nat : M_δ ≤ n_T := by exact_mod_cast (hxT.trans hn_T_ge)
      have hdist := hM_δ n_T hn_T_nat
      have hnn : 0 ≤ ρ n_T r := by unfold ρ; positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
      rwa [← hn_T_eq]
    have hAT_lt : A T < (1 / 2) * A J := by
      dsimp [A, δ] at hST_lt ⊢
      have hQT : md.Q_inf ≤ md.Q T := (md.hQ_bounds T).1
      have hQT_pos : 0 < md.Q T := md.hQ_inf_pos.trans_le hQT
      rw [div_lt_iff₀ hQT_pos]
      calc S T < (1 / 2) * md.Q_inf * A J := hST_lt
        _ = (1 / 2) * A J * md.Q_inf := by ring
        _ ≤ (1 / 2) * A J * md.Q T := by gcongr
    have hdiff_lo : (1 / 2) * A J < A J - A T := by linarith
    have hsum_le : A J - A T ≤ ∑ j ∈ Finset.Ioc J T, Real.exp (-(4 + ε / 2) * (j : ℝ) ^ (a / 2)) := by
      rw [← sum_Ioc_sub (f := A) hJT]
      exact Finset.sum_le_sum fun j hj => (hnone j (Finset.mem_Ioc.1 hj).1).le
    have htail_J := htail J T hJ0_le hJT
    have hcomb : (1 / 2) * c₁ * Real.exp (-4 * (J : ℝ) ^ (a / 2)) <
        C_tail * (J : ℝ) ^ K_pow * Real.exp (-(4 + ε / 2) * (J : ℝ) ^ (a / 2)) := by
      have hAJ := hA_lower J (by omega)
      linarith [hdiff_lo, hsum_le, htail_J]
    have hJ_dom_lt := hJ_dom J hJdom_le
    have hcontra : (C_tail * (J : ℝ) ^ K_pow) * Real.exp (-(4 + ε / 2) * (J : ℝ) ^ (a / 2)) <
        (1 / 2) * c₁ * Real.exp (-4 * (J : ℝ) ^ (a / 2)) := by
      have hmul : (2 * C_tail / c₁) * (J : ℝ) ^ K_pow * Real.exp (-(4 + ε / 2) * (J : ℝ) ^ (a / 2)) <
          Real.exp ((ε / 2) * (J : ℝ) ^ (a / 2)) * Real.exp (-(4 + ε / 2) * (J : ℝ) ^ (a / 2)) :=
        mul_lt_mul_of_pos_right hJ_dom_lt (Real.exp_pos _)
      have hexp_eq : Real.exp ((ε / 2) * (J : ℝ) ^ (a / 2)) *
          Real.exp (-(4 + ε / 2) * (J : ℝ) ^ (a / 2)) = Real.exp (-4 * (J : ℝ) ^ (a / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq] at hmul
      calc (C_tail * (J : ℝ) ^ K_pow) * Real.exp (-(4 + ε / 2) * (J : ℝ) ^ (a / 2))
          = ((1 / 2) * c₁) * ((2 * C_tail / c₁) * (J : ℝ) ^ K_pow *
              Real.exp (-(4 + ε / 2) * (J : ℝ) ^ (a / 2))) := by
            field_simp [hc₁_pos.ne']
        _ < ((1 / 2) * c₁) * Real.exp (-4 * (J : ℝ) ^ (a / 2)) :=
            mul_lt_mul_of_pos_left hmul (by positivity)
    linarith
  obtain ⟨j, hj_gt, hdec⟩ := hex_good
  have hX_le : X ≤ meshX a j := by
    have hjX : J_X ≤ j := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hj_gt.le
    have hlt := hJ_X j hjX
    simp only [one_mul, pow_zero, mul_one] at hlt
    exact (le_max_left X 3).trans hlt.le
  refine ⟨meshX a j, hX_le, fun m hm_lo hm_hi => ?_⟩
  have hm_lt_next : (m : ℝ) < meshX a (j + 1) := by
    have hj1 : 1 ≤ j := by omega
    have hinc := mesh_interval_inclusion hη j hj1
    have ha_def : a = 1 / (2 + η) := md.ha_eq
    dsimp only at hinc
    rw [← ha_def] at hinc
    calc (m : ℝ)
        ≤ meshX a j + a / 2 * meshX a j / (Real.log (meshX a j)) ^ (1 + η) := hm_hi
      _ < meshX a (j + 1) := hinc
  have hm_mem : m ∈ meshI a j := by
    rw [meshI, Finset.mem_Ico]
    refine ⟨Nat.ceil_le.2 hm_lo, ?_⟩
    exact Nat.lt_ceil.2 hm_lt_next
  have hgap_m := hgap_step j (by omega) m hm_mem
  have hdec_pos : 0 < A (j - 1) - A j := (Real.exp_pos _).trans_le hdec
  have hQ_inf_le : md.Q_inf * Real.exp (-(4 + ε / 2) * (j : ℝ) ^ (a / 2)) ≤
      ρ m (r + 1) - ρ m r := by
    calc md.Q_inf * Real.exp (-(4 + ε / 2) * (j : ℝ) ^ (a / 2))
        ≤ md.Q j * Real.exp (-(4 + ε / 2) * (j : ℝ) ^ (a / 2)) :=
          mul_le_mul_of_nonneg_right (md.hQ_bounds j).1 (Real.exp_pos _).le
      _ ≤ md.Q j * (A (j - 1) - A j) :=
          mul_le_mul_of_nonneg_left hdec (md.hQ_inf_pos.trans_le (md.hQ_bounds j).1).le
      _ ≤ ρ m (r + 1) - ρ m r := hgap_m
  have hJ_eps_le : J_eps ≤ j :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hj_gt.le
  have hQ_exp : md.Q_inf⁻¹ ≤ Real.exp ((ε / 2) * (j : ℝ) ^ (a / 2)) := by
    have := hJ_eps j hJ_eps_le
    simpa only [pow_zero, mul_one] using this.le
  have hj_le_sqrt : (j : ℝ) ^ (a / 2) ≤ Real.sqrt (Real.log (m : ℝ)) := by
    have hlog_ge : (j : ℝ) ^ a ≤ Real.log (m : ℝ) := by
      calc (j : ℝ) ^ a = Real.log (meshX a j) := by simp [meshX]
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (meshX_pos a j) hm_lo
    calc (j : ℝ) ^ (a / 2)
        = Real.sqrt ((j : ℝ) ^ a) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg j)]; congr 1; ring
      _ ≤ Real.sqrt (Real.log (m : ℝ)) := Real.sqrt_le_sqrt hlog_ge
  have hexp_bound : Real.exp (-(4 + ε) * Real.sqrt (Real.log (m : ℝ))) ≤
      md.Q_inf * Real.exp (-(4 + ε / 2) * (j : ℝ) ^ (a / 2)) := by
    have hQ1 : Real.exp (-(ε / 2) * (j : ℝ) ^ (a / 2)) ≤ md.Q_inf := by
      have hinv := inv_anti₀ (inv_pos.2 md.hQ_inf_pos) hQ_exp
      rw [inv_inv, ← Real.exp_neg] at hinv
      simpa [neg_mul] using hinv
    have h1 : Real.exp (-(4 + ε) * Real.sqrt (Real.log (m : ℝ))) ≤
        Real.exp (-(4 + ε) * (j : ℝ) ^ (a / 2)) := by
      apply Real.exp_le_exp.2
      nlinarith
    calc Real.exp (-(4 + ε) * Real.sqrt (Real.log (m : ℝ)))
        ≤ Real.exp (-(4 + ε) * (j : ℝ) ^ (a / 2)) := h1
      _ = Real.exp (-(ε / 2) * (j : ℝ) ^ (a / 2)) * Real.exp (-(4 + ε / 2) * (j : ℝ) ^ (a / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ md.Q_inf * Real.exp (-(4 + ε / 2) * (j : ℝ) ^ (a / 2)) := by gcongr
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [meshX_pos a j]
  have he_eq : ((e m (r + 1) : ℝ) - (e m r : ℝ)) = (m : ℝ) ^ 2 * (ρ m (r + 1) - ρ m r) := by
    simp only [e, ρ, Nat.cast_add, Nat.cast_one]
    have hm2 : (m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
    field_simp [hm2]
    ring
  rw [he_eq]
  exact mul_le_mul_of_nonneg_left (hexp_bound.trans hQ_inf_le) (by positivity)

/-- Weighted relative divergence: `∑ (log n)^(1 + η) * (e(n, r+1)/e(n, r) - 1) / n` diverges. -/
theorem weighted_relative_divergence (r : ℕ) (hr : 2 ≤ r) {η : ℝ} (hη : 0 < η) (M : ℝ) :
    ∃ N : ℕ, M ≤ ∑ n ∈ Finset.Icc 3 N,
      (Real.log (n : ℝ)) ^ (1 + η) * ((e n (r + 1) : ℝ) / (e n r : ℝ) - 1) / (n : ℝ) := by
  obtain ⟨md⟩ := build_mesh_data r η hη
  let a : ℝ := md.a
  let g : ℕ → ℝ := fun n =>
    (Real.log (n : ℝ)) ^ (1 + η) * ((e n (r + 1) : ℝ) / (e n r : ℝ) - 1) / (n : ℝ)
  have hg_nonneg : ∀ n, 3 ≤ n → 0 ≤ g n := by
    intro n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have he_le : (e n r : ℝ) ≤ (e n (r + 1) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (F_mono_r (n := n) (Nat.le_succ r)) 1
    have he_pos : (0 : ℝ) < (e n r : ℝ) := by simp only [e]; positivity
    have hratio : 0 ≤ (e n (r + 1) : ℝ) / (e n r : ℝ) - 1 := sub_nonneg.2 ((one_le_div he_pos).2 he_le)
    dsimp [g]
    positivity
  let B : ℕ → ℝ := fun j => (((meshI a j).card : ℝ))⁻¹ * ∑ m ∈ meshI a j, Real.log (ρ m r)
  have hF_ge3 : ∀ j, md.j₀ - 1 ≤ j → ∀ m ∈ meshI a j, 3 ≤ m ∧ 3 ≤ F m r ∧ 0 < ρ m r := by
    intro j hj m hm
    rw [meshI, Finset.mem_Ico] at hm
    have hx_gt : (3 : ℝ) < meshX a j := md.hx_ge3 j hj
    have hm_gt : (3 : ℝ) < (m : ℝ) := hx_gt.trans_le ((Nat.le_ceil _).trans (by exact_mod_cast hm.1))
    have hm3 : 3 ≤ m := by
      by_contra hlt
      have : (m : ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
      linarith
    have hF3 : 3 ≤ F m r := three_le_F hm3 hr
    have hρ_pos : 0 < ρ m r := by
      unfold ρ
      have : (0 : ℝ) < (F m r : ℝ) := Nat.cast_pos.2 (by omega)
      have : (0 : ℝ) < (m : ℝ) := by linarith
      positivity
    exact ⟨hm3, hF3, hρ_pos⟩
  have hblock_step : ∀ j, md.j₀ ≤ j →
      (a / 16) * (B (j - 1) - B j - md.w j) ≤ ∑ m ∈ meshI a j, g m := by
    intro j hj
    have hj_prev : md.j₀ - 1 ≤ j - 1 := by omega
    have hj_curr : md.j₀ - 1 ≤ j := by omega
    have hne_prev : (meshI a (j - 1)).Nonempty := md.hI_nonempty (j - 1) hj_prev
    have hne_curr : (meshI a j).Nonempty := md.hI_nonempty j hj_curr
    have hcard_prev_pos : (0 : ℝ) < ((meshI a (j - 1)).card : ℝ) :=
      Nat.cast_pos.2 (Finset.card_pos.2 hne_prev)
    have hcard_curr_pos : (0 : ℝ) < ((meshI a j).card : ℝ) :=
      Nat.cast_pos.2 (Finset.card_pos.2 hne_curr)
    have hterm_m : ∀ m ∈ meshI a j,
        (a / 16) * (((meshI a j).card : ℝ))⁻¹ * (-md.w j + B (j - 1) - Real.log (ρ m r)) ≤ g m := by
      intro m hm
      obtain ⟨_, hFm3, hρm_pos⟩ := hF_ge3 j hj_curr m hm
      have hFm_pos : (0 : ℝ) < (F m r : ℝ) := Nat.cast_pos.2 (by omega)
      have hFm1_ge : (F m r : ℝ) ≤ (F m (r + 1) : ℝ) := by
        exact_mod_cast F_mono_r (n := m) (Nat.le_succ r)
      have hlogR_le : Real.log ((F m (r + 1) : ℝ) / (F m r : ℝ)) ≤
          (F m (r + 1) : ℝ) / (F m r : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hFm_pos.trans_le hFm1_ge) hFm_pos)
      have hlogR_nn : 0 ≤ Real.log ((F m (r + 1) : ℝ) / (F m r : ℝ)) :=
        Real.log_nonneg ((one_le_div hFm_pos).2 hFm1_ge)
      have hhalf_le : (1 / 2 : ℝ) * Real.log ((F m (r + 1) : ℝ) / (F m r : ℝ)) ≤
          (e m (r + 1) : ℝ) / (e m r : ℝ) - 1 := by
        have hFm_ge1 : (1 : ℝ) ≤ (F m r : ℝ) := by exact_mod_cast (by omega : 1 ≤ F m r)
        have hfrac_ge : (1 / 2 : ℝ) ≤ (F m r : ℝ) / ((F m r : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]
          linarith
        have hstep_id : (e m (r + 1) : ℝ) / (e m r : ℝ) - 1 =
            ((F m r : ℝ) / ((F m r : ℝ) + 1)) * ((F m (r + 1) : ℝ) / (F m r : ℝ) - 1) := by
          simp only [e, Nat.cast_add, Nat.cast_one]
          field_simp [hFm_pos.ne', (show (F m r : ℝ) + 1 ≠ 0 by linarith)]
          ring
        rw [hstep_id]
        calc (1 / 2 : ℝ) * Real.log ((F m (r + 1) : ℝ) / (F m r : ℝ))
            ≤ (1 / 2 : ℝ) * ((F m (r + 1) : ℝ) / (F m r : ℝ) - 1) := by gcongr
          _ ≤ ((F m r : ℝ) / ((F m r : ℝ) + 1)) * ((F m (r + 1) : ℝ) / (F m r : ℝ) - 1) := by
              gcongr
              exact hlogR_nn.trans hlogR_le
      have hwt_m : (a / 8) * (((meshI a j).card : ℝ))⁻¹ ≤
          (Real.log (m : ℝ)) ^ (1 + η) / (m : ℝ) := by
        rw [meshI, Finset.mem_Ico] at hm
        have hm_ge : meshX a j ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm.1)
        have hm_lt : (m : ℝ) < meshX a (j + 1) := by
          have hc := Nat.ceil_lt_add_one (meshX_pos a (j + 1)).le
          have h1 : (m : ℝ) + 1 ≤ (⌈meshX a (j + 1)⌉₊ : ℝ) := by exact_mod_cast hm.2
          linarith
        have hm_le_2x : (m : ℝ) ≤ 2 * meshX a j := hm_lt.le.trans (md.hx_step_double j hj_curr)
        have hj1 : 1 ≤ j := by have := md.hj₀; omega
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hj1
        have hlog_ge : (j : ℝ) ^ a ≤ Real.log (m : ℝ) := by
          calc (j : ℝ) ^ a = Real.log (meshX a j) := by simp [meshX]
            _ ≤ Real.log (m : ℝ) := Real.log_le_log (meshX_pos a j) hm_ge
        have hrpow_log_ge : (j : ℝ) ^ (1 - a) ≤ (Real.log (m : ℝ)) ^ (1 + η) := by
          calc (j : ℝ) ^ (1 - a)
              = ((j : ℝ) ^ a) ^ (1 + η) := by
                rw [← Real.rpow_mul hj_pos.le]
                congr 1; dsimp [a]; rw [md.ha_eq]
                field_simp [show (2 + η : ℝ) ≠ 0 by linarith]; ring
            _ ≤ (Real.log (m : ℝ)) ^ (1 + η) :=
                Real.rpow_le_rpow (Real.rpow_nonneg hj_pos.le a) hlog_ge (by linarith)
        have hcard_lo := md.hI_card_lower j hj_curr
        change (a / 4) * meshX a j * (j : ℝ) ^ (a - 1) ≤ ((meshI a j).card : ℝ) at hcard_lo
        have hprod_lo : (a / 4) * meshX a j ≤
            ((meshI a j).card : ℝ) * (Real.log (m : ℝ)) ^ (1 + η) := by
          calc (a / 4) * meshX a j
              = ((a / 4) * meshX a j * (j : ℝ) ^ (a - 1)) * (j : ℝ) ^ (1 - a) := by
                rw [mul_assoc, ← Real.rpow_add hj_pos, show (a - 1) + (1 - a) = 0 by ring,
                  Real.rpow_zero, mul_one]
            _ ≤ ((meshI a j).card : ℝ) * (Real.log (m : ℝ)) ^ (1 + η) :=
                mul_le_mul hcard_lo hrpow_log_ge (Real.rpow_nonneg hj_pos.le _)
                  (Nat.cast_nonneg _)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        rw [← div_eq_mul_inv, div_le_div_iff₀ hcard_curr_pos hm_pos]
        calc a / 8 * (m : ℝ) ≤ a / 8 * (2 * meshX a j) := by have := md.ha0; gcongr
          _ = (a / 4) * meshX a j := by ring
          _ ≤ ((meshI a j).card : ℝ) * (Real.log (m : ℝ)) ^ (1 + η) := hprod_lo
          _ = (Real.log (m : ℝ)) ^ (1 + η) * ((meshI a j).card : ℝ) := by ring
      have hlog_pair : ∀ n ∈ meshI a (j - 1),
          -md.w j + Real.log (ρ n r) - Real.log (ρ m r) ≤
            Real.log ((F m (r + 1) : ℝ) / (F m r : ℝ)) := by
        intro n hn
        obtain ⟨_, _, hρn_pos⟩ := hF_ge3 (j - 1) hj_prev n hn
        obtain ⟨h2n, hnm, hmn, hpair⟩ := md.hpair_repair j hj n hn m hm
        have hrep := partial_duplication_repair r n m hr h2n hnm hmn
        have hQ_pos : 0 < md.Q j / md.Q (j - 1) :=
          div_pos (md.hQ_inf_pos.trans_le (md.hQ_bounds j).1)
            (md.hQ_inf_pos.trans_le (md.hQ_bounds (j - 1)).1)
        have hrat_ρ : (md.Q j / md.Q (j - 1)) * (ρ n r / ρ m r) ≤
            (F m (r + 1) : ℝ) / (F m r : ℝ) := by
          have hm_ne : (m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
          have hF_rat : ρ m (r + 1) / ρ m r = (F m (r + 1) : ℝ) / (F m r : ℝ) := by
            unfold ρ; field_simp [hm_ne]
          rw [← hF_rat]
          calc (md.Q j / md.Q (j - 1)) * (ρ n r / ρ m r)
              = ((md.Q j / md.Q (j - 1)) * ρ n r) / ρ m r := by ring
            _ ≤ ((1 - ((2 + (4 + 8 * (r - 1)) * Nat.choose (r - 1) 2 : ℕ) : ℝ) *
                  (((m - n : ℕ) : ℝ) / (n : ℝ)) ^ 2) * ρ n r) / ρ m r := by
                gcongr
            _ ≤ ρ m (r + 1) / ρ m r := by gcongr
        have hlog_ineq := Real.log_le_log (mul_pos hQ_pos (div_pos hρn_pos hρm_pos)) hrat_ρ
        rw [Real.log_mul hQ_pos.ne' (div_pos hρn_pos hρm_pos).ne',
          md.hQ_step j hj, Real.log_exp, Real.log_div hρn_pos.ne' hρm_pos.ne'] at hlog_ineq
        linarith
      have hlog_avg : -md.w j + B (j - 1) - Real.log (ρ m r) ≤
          Real.log ((F m (r + 1) : ℝ) / (F m r : ℝ)) := by
        have hsum_le : ∑ _n ∈ meshI a (j - 1), (-md.w j - Real.log (ρ m r)) +
            ∑ n ∈ meshI a (j - 1), Real.log (ρ n r) ≤
            ∑ _n ∈ meshI a (j - 1), Real.log ((F m (r + 1) : ℝ) / (F m r : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun n hn => ?_
          linarith [hlog_pair n hn]
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum_le
        have hdiv_le := div_le_div_of_nonneg_right hsum_le hcard_prev_pos.le
        have hcp : ((meshI a (j - 1)).card : ℝ) ≠ 0 := hcard_prev_pos.ne'
        have hdiv_simp : (-md.w j - Real.log (ρ m r)) +
            (∑ n ∈ meshI a (j - 1), Real.log (ρ n r)) / ((meshI a (j - 1)).card : ℝ) ≤
            Real.log ((F m (r + 1) : ℝ) / (F m r : ℝ)) := by
          calc (-md.w j - Real.log (ρ m r)) +
                (∑ n ∈ meshI a (j - 1), Real.log (ρ n r)) / ((meshI a (j - 1)).card : ℝ)
              = (((meshI a (j - 1)).card : ℝ) * (-md.w j - Real.log (ρ m r)) +
                  ∑ n ∈ meshI a (j - 1), Real.log (ρ n r)) / ((meshI a (j - 1)).card : ℝ) := by
                field_simp [hcp]
            _ ≤ (((meshI a (j - 1)).card : ℝ) *
                  Real.log ((F m (r + 1) : ℝ) / (F m r : ℝ))) / ((meshI a (j - 1)).card : ℝ) := hdiv_le
            _ = Real.log ((F m (r + 1) : ℝ) / (F m r : ℝ)) := by field_simp [hcp]
        dsimp [B]
        rw [← div_eq_inv_mul]
        linarith
      calc (a / 16) * (((meshI a j).card : ℝ))⁻¹ * (-md.w j + B (j - 1) - Real.log (ρ m r))
          ≤ (a / 16) * (((meshI a j).card : ℝ))⁻¹ *
              Real.log ((F m (r + 1) : ℝ) / (F m r : ℝ)) := by
            have := md.ha0; gcongr
        _ = ((a / 8) * (((meshI a j).card : ℝ))⁻¹) *
              ((1 / 2 : ℝ) * Real.log ((F m (r + 1) : ℝ) / (F m r : ℝ))) := by ring
        _ ≤ ((Real.log (m : ℝ)) ^ (1 + η) / (m : ℝ)) *
              ((e m (r + 1) : ℝ) / (e m r : ℝ) - 1) := by gcongr
        _ = g m := by dsimp [g]; ring
    calc (a / 16) * (B (j - 1) - B j - md.w j)
        = ∑ m ∈ meshI a j, (a / 16) * (((meshI a j).card : ℝ))⁻¹ *
            (-md.w j + B (j - 1) - Real.log (ρ m r)) := by
          rw [← Finset.mul_sum]
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have hcne : ((meshI a j).card : ℝ) ≠ 0 := hcard_curr_pos.ne'
          dsimp [B]
          field_simp [hcne]
          ring
      _ ≤ ∑ m ∈ meshI a j, g m := Finset.sum_le_sum hterm_m
  let W_tot : ℝ := ∑' i, md.w i
  let B_req : ℝ := B (md.j₀ - 1) - W_tot - 16 * M / a
  have hlim := density_tendsto_zero r hr
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨M_cut, hM_cut⟩ := hlim (Real.exp (B_req - 1)) (Real.exp_pos _)
  obtain ⟨K_cut, _, hK_cut⟩ :=
    exp_rpow_dominates_pow (by norm_num : (0 : ℝ) < 1) md.ha0 0 (max (M_cut : ℝ) 1)
  let K : ℕ := max md.j₀ K_cut
  have hJK : md.j₀ ≤ K := le_max_left _ _
  have hK_ge : (M_cut : ℝ) ≤ meshX a K := by
    have hlt := hK_cut K (le_max_right _ _)
    simp only [one_mul, pow_zero, mul_one] at hlt
    exact (le_max_left _ _).trans hlt.le
  have hBK_lt : B K ≤ B_req - 1 := by
    have hne_K : (meshI a K).Nonempty := md.hI_nonempty K (by omega)
    have hcard_K_pos : (0 : ℝ) < ((meshI a K).card : ℝ) :=
      Nat.cast_pos.2 (Finset.card_pos.2 hne_K)
    have hlog_lt : ∀ m ∈ meshI a K, Real.log (ρ m r) ≤ B_req - 1 := by
      intro m hm
      obtain ⟨_, _, hρ_pos⟩ := hF_ge3 K (by omega) m hm
      rw [meshI, Finset.mem_Ico] at hm
      have hm_ge : M_cut ≤ m := by
        exact_mod_cast (hK_ge.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hm.1)))
      have hdist := hM_cut m hm_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ_pos.le] at hdist
      exact ((Real.log_lt_log hρ_pos hdist).trans_eq (Real.log_exp _)).le
    have hsum_K : ∑ m ∈ meshI a K, Real.log (ρ m r) ≤ ((meshI a K).card : ℝ) * (B_req - 1) := by
      calc ∑ m ∈ meshI a K, Real.log (ρ m r)
          ≤ ∑ _m ∈ meshI a K, (B_req - 1) := Finset.sum_le_sum hlog_lt
        _ = ((meshI a K).card : ℝ) * (B_req - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    dsimp [B]
    have hkc : ((meshI a K).card : ℝ) ≠ 0 := hcard_K_pos.ne'
    calc (((meshI a K).card : ℝ))⁻¹ * ∑ m ∈ meshI a K, Real.log (ρ m r)
        ≤ (((meshI a K).card : ℝ))⁻¹ * (((meshI a K).card : ℝ) * (B_req - 1)) := by gcongr
      _ = B_req - 1 := by field_simp [hkc]
  let N : ℕ := ⌈meshX a (K + 1)⌉₊
  refine ⟨N, ?_⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc md.j₀ K : Set ℕ) (meshI a) := by
    intro j₁ _ j₂ _ hne
    change Disjoint (meshI a j₁) (meshI a j₂)
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rw [meshI, Finset.mem_Ico] at hm₁ hm₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : j₁ + 1 ≤ j₂ := hlt
      have hceil : ⌈meshX a (j₁ + 1)⌉₊ ≤ ⌈meshX a j₂⌉₊ :=
        Nat.ceil_mono (meshX_mono md.ha0.le h1)
      omega
    · have h1 : j₂ + 1 ≤ j₁ := hlt
      have hceil : ⌈meshX a (j₂ + 1)⌉₊ ≤ ⌈meshX a j₁⌉₊ :=
        Nat.ceil_mono (meshX_mono md.ha0.le h1)
      omega
  have hsub_N : (Finset.Icc md.j₀ K).biUnion (meshI a) ⊆ Finset.Icc 3 N := by
    intro m hm
    rw [Finset.mem_biUnion] at hm
    obtain ⟨j, hj, hm_j⟩ := hm
    rw [Finset.mem_Icc] at hj
    obtain ⟨hm3, _, _⟩ := hF_ge3 j (by have := md.hj₀; omega) m hm_j
    rw [meshI, Finset.mem_Ico] at hm_j
    have hceil : ⌈meshX a (j + 1)⌉₊ ≤ N :=
      Nat.ceil_mono (meshX_mono md.ha0.le (Nat.add_le_add_right hj.2 1))
    exact Finset.mem_Icc.2 ⟨hm3, by omega⟩
  have hsum_union : ∑ j ∈ Finset.Icc md.j₀ K, ∑ m ∈ meshI a j, g m ≤
      ∑ m ∈ Finset.Icc 3 N, g m := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_N
      (fun m hm _ => hg_nonneg m (Finset.mem_Icc.1 hm).1)
  have hsum_blocks : ∑ j ∈ Finset.Icc md.j₀ K, (B (j - 1) - B j) = B (md.j₀ - 1) - B K := by
    have hIcc_eq : Finset.Icc md.j₀ K = Finset.Ioc (md.j₀ - 1) K := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ioc]; have := md.hj₀; omega
    rw [hIcc_eq]
    exact sum_Ioc_sub (f := B) (by have := md.hj₀; omega)
  have hsum_w : ∑ j ∈ Finset.Icc md.j₀ K, md.w j ≤ W_tot := by
    exact md.hw_sum.sum_le_tsum (Finset.Icc md.j₀ K) (fun i _ => md.hw_nonneg i)
  have hM_le : M ≤ (a / 16) * (B (md.j₀ - 1) - B K - W_tot) := by
    have h1 : 16 * M / a ≤ B (md.j₀ - 1) - B K - W_tot := by dsimp [B_req] at hBK_lt; linarith
    have ha_pos : 0 < a := md.ha0
    calc M = (a / 16) * (16 * M / a) := by field_simp [ha_pos.ne']
      _ ≤ (a / 16) * (B (md.j₀ - 1) - B K - W_tot) := by gcongr
  calc M ≤ (a / 16) * (B (md.j₀ - 1) - B K - W_tot) := hM_le
    _ ≤ (a / 16) * (∑ j ∈ Finset.Icc md.j₀ K, (B (j - 1) - B j) -
          ∑ j ∈ Finset.Icc md.j₀ K, md.w j) := by
        rw [hsum_blocks]; have := md.ha0; gcongr
    _ = ∑ j ∈ Finset.Icc md.j₀ K, (a / 16) * (B (j - 1) - B j - md.w j) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.Icc md.j₀ K, ∑ m ∈ meshI a j, g m :=
        Finset.sum_le_sum fun j hj => hblock_step j (Finset.mem_Icc.1 hj).1
    _ ≤ ∑ m ∈ Finset.Icc 3 N, g m := hsum_union

end Erdos600Intervals
