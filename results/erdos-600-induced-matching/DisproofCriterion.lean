module

public import Asymptotics
public import InducedMatching
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Disproof Criterion and Contrapositive Canonical Degree Bound for Erdős #600(ii)

Unconditionally proves:
1. `induced_matching_disproves_part_ii`: exact induced-matching disproof criterion at
   tail-density record orders.
2. `induced_matching_proportional_disproof`: proportional corollary with `k ≤ c * n` and
   `P ≥ (c + c^2 / 2 + δ) * F_2(n)`.
3. `part_ii_implies_canonical_degree_bound`: contrapositive necessary structural bound on
   vertex-subset degree sums of `F_2(n)`-extremizers at tail-record orders.
-/

@[expose] public section

namespace Erdos600InducedMatching

open Filter Topology

section DisproofCriteria

open Classical

/-- Exact induced-matching disproof criterion for Erdős #600(ii). -/
theorem induced_matching_disproves_part_ii
    (hHyp : ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ,
        ∃ G : SimpleGraph (Fin n), ∃ M : Fin k → Finset (Sym2 (Fin n)),
          TailRecord n ∧ Admissible G 2 ∧ G.edgeFinset.card = F n 2 ∧
          (∀ i : Fin k, IsInducedMatching G (M i)) ∧
          Pairwise (fun i j : Fin k => Disjoint (M i) (M j)) ∧
          let P : ℕ := ∑ i : Fin k, (M i).card
          (1 + ε) * (1 + (k : ℝ) / (n : ℝ)) ^ 2 ≤ 1 + 2 * (P : ℝ) / (F n 2 : ℝ)) :
    ¬ Filter.Tendsto (fun m : ℕ => (e m 3 : ℝ) / (e m 2 : ℝ)) Filter.atTop (nhds 1) := by
  intro hTend
  obtain ⟨ε, hε, hFam⟩ := hHyp
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hTend (ε / 2) (by linarith)
  obtain ⟨n, hnN₁, k, G, M, hTail, hAdm, hExtCard, hM, hDisj, hIneq⟩ := hFam N₁
  dsimp only at hIneq
  set P : ℕ := ∑ i : Fin k, (M i).card
  set m : ℕ := n + k
  have hn3 : 3 ≤ n := hTail.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hm3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hFn2_ge3 : 3 ≤ F n 2 := three_le_F hn3 le_rfl
  have hFn2_pos : (0 : ℝ) < (F n 2 : ℝ) := Nat.cast_pos.2 (by omega)
  have hFm2_ge3 : 3 ≤ F m 2 := three_le_F hm3 le_rfl
  have hFm2_ge1 : (1 : ℝ) ≤ (F m 2 : ℝ) := by
    have : 1 ≤ F m 2 := by omega
    exact_mod_cast this
  -- Tail-record density inequality: F(n + k, 2) ≤ (1 + k / n)^2 * F(n, 2)
  have hρ_le : ρ m 2 ≤ ρ n 2 := hTail.2 m (Nat.le_add_right n k)
  unfold ρ at hρ_le
  have hratio_sq : (m : ℝ) ^ 2 / (n : ℝ) ^ 2 = (1 + (k : ℝ) / (n : ℝ)) ^ 2 := by
    have hm_cast : (m : ℝ) = (n : ℝ) + (k : ℝ) := by
      dsimp only [m]
      push_cast
      rfl
    rw [hm_cast]
    field_simp [hn_pos.ne']
  have hFm2_le : (F m 2 : ℝ) ≤ (1 + (k : ℝ) / (n : ℝ)) ^ 2 * (F n 2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hρ_le
    have h1 : (F m 2 : ℝ) ≤ (F n 2 : ℝ) * ((m : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
    rw [hratio_sq, mul_comm] at h1
    exact h1
  -- Induced-matching extension lower bound: F(n, 2) + 2 * P ≤ F(n + k, 3)
  have hFm3_ge_nat : F n 2 + 2 * P ≤ F m 3 := by
    have h := F3_ge_of_induced_matchings G hAdm M hM hDisj
    rw [hExtCard] at h
    exact h
  have hFm3_ge : (F n 2 : ℝ) + 2 * (P : ℝ) ≤ (F m 3 : ℝ) := by
    exact_mod_cast hFm3_ge_nat
  -- Combine with the disproof inequality: (1 + ε) * F(m, 2) ≤ F(m, 3)
  have hScale : (1 + ε) * (1 + (k : ℝ) / (n : ℝ)) ^ 2 * (F n 2 : ℝ) ≤
      (F n 2 : ℝ) + 2 * (P : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hIneq hFn2_pos.le
    have hrhs : (1 + 2 * (P : ℝ) / (F n 2 : ℝ)) * (F n 2 : ℝ) = (F n 2 : ℝ) + 2 * (P : ℝ) := by
      field_simp [hFn2_pos.ne']
    linarith
  have hFm3_ratio : (1 + ε) * (F m 2 : ℝ) ≤ (F m 3 : ℝ) := by
    calc (1 + ε) * (F m 2 : ℝ)
        ≤ (1 + ε) * ((1 + (k : ℝ) / (n : ℝ)) ^ 2 * (F n 2 : ℝ)) := by
          gcongr
      _ = (1 + ε) * (1 + (k : ℝ) / (n : ℝ)) ^ 2 * (F n 2 : ℝ) := by ring
      _ ≤ (F n 2 : ℝ) + 2 * (P : ℝ) := hScale
      _ ≤ (F m 3 : ℝ) := hFm3_ge
  -- Pass from F(m, r) to e(m, r) = F(m, r) + 1 using F(m, 2) ≥ 1
  have hem2_cast : (e m 2 : ℝ) = (F m 2 : ℝ) + 1 := by unfold e; push_cast; rfl
  have hem3_cast : (e m 3 : ℝ) = (F m 3 : ℝ) + 1 := by unfold e; push_cast; rfl
  have hem2_pos : (0 : ℝ) < (e m 2 : ℝ) := by rw [hem2_cast]; linarith
  have he_ge : 1 + ε / 2 ≤ (e m 3 : ℝ) / (e m 2 : ℝ) := by
    rw [le_div_iff₀ hem2_pos, hem2_cast, hem3_cast]
    nlinarith
  -- Contradict convergence to 1 at m = n + k ≥ N₁
  have hmN₁ : N₁ ≤ m := hnN₁.trans (Nat.le_add_right n k)
  have hdist := hN₁ m hmN₁
  rw [Real.dist_eq, abs_lt] at hdist
  linarith

/-- Proportional induced-matching disproof criterion for Erdős #600(ii). -/
theorem induced_matching_proportional_disproof
    (hHyp : ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ,
        ∃ G : SimpleGraph (Fin n), ∃ M : Fin k → Finset (Sym2 (Fin n)),
          TailRecord n ∧ Admissible G 2 ∧ G.edgeFinset.card = F n 2 ∧
          (∀ i : Fin k, IsInducedMatching G (M i)) ∧
          Pairwise (fun i j : Fin k => Disjoint (M i) (M j)) ∧
          (k : ℝ) ≤ c * (n : ℝ) ∧
          let P : ℕ := ∑ i : Fin k, (M i).card
          (c + c ^ 2 / 2 + δ) * (F n 2 : ℝ) ≤ (P : ℝ)) :
    ¬ Filter.Tendsto (fun m : ℕ => (e m 3 : ℝ) / (e m 2 : ℝ)) Filter.atTop (nhds 1) := by
  obtain ⟨c, hc, δ, hδ, hFam⟩ := hHyp
  refine induced_matching_disproves_part_ii ?_
  refine ⟨2 * δ / (1 + c) ^ 2, by positivity, fun N => ?_⟩
  obtain ⟨n, hnN, k, G, M, hTail, hAdm, hExtCard, hM, hDisj, hk_le, hP_ge⟩ := hFam N
  dsimp only at hP_ge
  refine ⟨n, hnN, k, G, M, hTail, hAdm, hExtCard, hM, hDisj, ?_⟩
  dsimp only
  set P : ℕ := ∑ i : Fin k, (M i).card
  have hn3 : 3 ≤ n := hTail.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hFn2_pos : (0 : ℝ) < (F n 2 : ℝ) := Nat.cast_pos.2 (by have := three_le_F hn3 le_rfl; omega)
  have hk_div : (k : ℝ) / (n : ℝ) ≤ c := (div_le_iff₀ hn_pos).2 hk_le
  have h1kn_nonneg : 0 ≤ 1 + (k : ℝ) / (n : ℝ) := by positivity
  have hsq_le : (1 + (k : ℝ) / (n : ℝ)) ^ 2 ≤ (1 + c) ^ 2 := by
    nlinarith
  have h1c_pos : (0 : ℝ) < 1 + c := by linarith
  have hε_nonneg : 0 ≤ 1 + 2 * δ / (1 + c) ^ 2 := by positivity
  have hLHS : (1 + 2 * δ / (1 + c) ^ 2) * (1 + (k : ℝ) / (n : ℝ)) ^ 2 ≤
      1 + 2 * c + c ^ 2 + 2 * δ := by
    calc (1 + 2 * δ / (1 + c) ^ 2) * (1 + (k : ℝ) / (n : ℝ)) ^ 2
        ≤ (1 + 2 * δ / (1 + c) ^ 2) * (1 + c) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le hε_nonneg
      _ = 1 + 2 * c + c ^ 2 + 2 * δ := by
          field_simp [h1c_pos.ne']
          ring
  have hRHS : 1 + 2 * c + c ^ 2 + 2 * δ ≤ 1 + 2 * (P : ℝ) / (F n 2 : ℝ) := by
    have hdiv : 2 * c + c ^ 2 + 2 * δ ≤ 2 * (P : ℝ) / (F n 2 : ℝ) := by
      rw [le_div_iff₀ hFn2_pos]
      linarith
    linarith
  exact hLHS.trans hRHS

/-- Contrapositive canonical degree bound on `F_2(n)`-extremizers at tail-record orders. -/
theorem part_ii_implies_canonical_degree_bound
    (hTend : Filter.Tendsto (fun m : ℕ => (e m 3 : ℝ) / (e m 2 : ℝ)) Filter.atTop (nhds 1)) :
    ∀ c : ℝ, 0 < c → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
      ∀ n ≥ N, TailRecord n →
        ∀ G : SimpleGraph (Fin n), Admissible G 2 → G.edgeFinset.card = F n 2 →
          ∀ S : Finset (Fin n), (S.card : ℝ) ≤ c * (n : ℝ) →
            ((∑ v ∈ S, G.degree v : ℕ) : ℝ) < (2 * c + c ^ 2 + 2 * δ) * (F n 2 : ℝ) := by
  intro c hc δ hδ
  by_contra! hContra
  refine induced_matching_proportional_disproof ?_ hTend
  refine ⟨c, hc, δ, hδ, fun N => ?_⟩
  obtain ⟨n, hnN, hTail, G, hAdm, hExtCard, S, hScard, hDegSum⟩ := hContra N
  let k : ℕ := S.card
  let eS : Fin k ≃ {v : Fin n // v ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let M : Fin k → Finset (Sym2 (Fin n)) := fun i => canonicalMatching G (eS i).1
  have hCan := canonical_matching_is_induced_and_disjoint G hAdm
  have hM : ∀ i : Fin k, IsInducedMatching G (M i) := fun i => hCan.1 (eS i).1
  have hDisj : Pairwise (fun i j : Fin k => Disjoint (M i) (M j)) := by
    intro i j hij
    have hne : (eS i).1 ≠ (eS j).1 := fun h => hij (eS.injective (Subtype.ext h))
    exact hCan.2.1 hne
  have hSumEq : 2 * ∑ i : Fin k, (M i).card = ∑ v ∈ S, G.degree v := by
    calc 2 * ∑ i : Fin k, (M i).card
        = ∑ i : Fin k, 2 * (canonicalMatching G (eS i).1).card := by
          rw [Finset.mul_sum]
      _ = ∑ i : Fin k, G.degree (eS i).1 :=
          Finset.sum_congr rfl (fun i _ => hCan.2.2.2.2 (eS i).1)
      _ = ∑ x : {v : Fin n // v ∈ S}, G.degree x.1 :=
          Fintype.sum_equiv eS _ _ (fun _ => rfl)
      _ = ∑ v ∈ S, G.degree v :=
          Finset.sum_coe_sort S (fun v => G.degree v)
  refine ⟨n, hnN, k, G, M, hTail, hAdm, hExtCard, hM, hDisj, hScard, ?_⟩
  dsimp only
  have hSumR : 2 * ((∑ i : Fin k, (M i).card : ℕ) : ℝ) = ((∑ v ∈ S, G.degree v : ℕ) : ℝ) := by
    exact_mod_cast hSumEq
  linarith

end DisproofCriteria

end Erdos600InducedMatching
