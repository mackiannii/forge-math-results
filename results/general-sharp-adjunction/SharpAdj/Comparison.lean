module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Sharp

private theorem three_or_more {s d : ℝ} (hd : 3 ≤ d) (hds : d ≤ s) :
    d/(s+d-1) < 1-Real.exp (-(d/s)) := by
  let t := d/s
  have hs : 0 < s := by linarith
  have hD : 0 < d := by linarith
  have ht : 0 < t := div_pos hD hs
  have htdef : t*s=d := div_mul_cancel₀ _ hs.ne'
  have he := Real.sum_le_exp_of_nonneg ht.le 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have e3 : 1+t+t^2/2 < Real.exp t := by nlinarith [pow_pos ht 3]
  have hx : 2 ≤ (s-1)*t := by
    apply le_of_mul_le_mul_right (a := s) _ hs
    nlinarith [mul_nonneg (show 0 ≤ d-3 by linarith) hs.le,
      congrArg (fun x : ℝ => s*x) htdef]
  have hu : s+d-1 ≤ (s-1)*(1+t+t^2/2) := by
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hx)]
  have hem : s+d-1 < (s-1)*Real.exp t := hu.trans_lt (mul_lt_mul_of_pos_left e3 (by linarith))
  have hden : 0<s+d-1 := by linarith
  have hi : 1/Real.exp t < (s-1)/(s+d-1) := (div_lt_div_iff₀ (Real.exp_pos _) hden).mpr (by linarith)
  have hsub : (s-1)/(s+d-1)=1-d/(s+d-1) := by field_simp; ring
  rw [hsub] at hi
  change d/(s+d-1) < 1-Real.exp (-t)
  rw [Real.exp_neg]
  rw [one_div] at hi
  linarith only [hi]

private theorem two_colors {s : ℝ} (hs : 2 ≤ s) : 1-Real.exp (-(2/s)) < 2/(s+2-1) := by
  let t := 2/s
  have hs0 : 0 < s := by linarith
  have ht : 0<t := div_pos (by norm_num) hs0
  have ht1 : t ≤ 1 := (div_le_one hs0).mpr hs
  have hdef : t*s=2 := div_mul_cancel₀ _ hs0.ne'
  have he := Real.exp_bound' ht.le ht1 (n := 3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hp : (2-t)*Real.exp t < 2+t := by
    have hb := mul_le_mul_of_nonneg_left he (show 0≤2-t by linarith)
    nlinarith [pow_pos ht 3,pow_nonneg ht.le 4]
  have hmul := mul_lt_mul_of_pos_right hp hs0
  have hl : (s-1)*Real.exp t < s+1 := by nlinarith [congrArg (fun x : ℝ => x*Real.exp t) hdef]
  have hi : (s-1)/(s+1) < 1/Real.exp t := (div_lt_div_iff₀ (by linarith) (Real.exp_pos _)).mpr (by linarith)
  have hsub : (s-1)/(s+1) = 1-2/(s+2-1) := by
    have hden : s+1≠0 := by linarith
    rw [show s+2-1=s+1 by ring]; field_simp; ring
  rw [hsub] at hi
  change 1-Real.exp (-t) < _
  rw [Real.exp_neg]
  rw [one_div] at hi
  linarith only [hi]

/-- The sharp factor is strictly smaller than the proposed exponential factor exactly at d ≥ 3. -/
theorem factor_dichotomy (s d : ℕ) (hd : 0<d) (hds : d≤s) :
    ((d : ℝ) / (s+d-1) < 1-Real.exp (-(d/s : ℝ)) ↔ 3≤d) ∧
    (1-Real.exp (-(d/s : ℝ)) < (d : ℝ)/(s+d-1) ↔ d≤2) := by
  by_cases h3 : 3≤d
  · have h := three_or_more (s := (s:ℝ)) (d := (d:ℝ)) (by exact_mod_cast h3) (by exact_mod_cast hds)
    exact ⟨iff_of_true h h3,iff_of_false (not_lt.mpr h.le) (by omega)⟩
  · have h : 1-Real.exp (-(d/s : ℝ)) < (d:ℝ)/(s+d-1) := by
      rcases (show d=1 ∨ d=2 by omega) with rfl | rfl
      · have hs : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
        have h := Real.one_sub_lt_exp_neg (one_div_ne_zero hs.ne')
        norm_num at h ⊢; linarith
      · simpa using two_colors (s := (s:ℝ)) (by exact_mod_cast hds)
    exact ⟨iff_of_false (not_lt.mpr h.le) h3,iff_of_true h (by omega)⟩
end Sharp

end
