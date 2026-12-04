module

public import Defs
public import Asymptotics
public import InducedMatching
public import PaidCompression
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Targeted Vertex Cloning, Balanced Two-Population Imbalance, Spectral Bounds, Sharp Factor-Two Inequality, and Unconditional Obstructions for Erdős #600(ii)

Unconditionally proves all 8 theorems exported to `Challenge.lean` / `Solution.lean`:
1. `targeted_cloning_quadratic_decomp`: exact quadratic decomposition of `|E(clonedGraph H U)|`
   in terms of centered indicator `x = w - p`, vertex degrees, and `quadA H x`, with `∑ v, x v = 0`.
2. `targeted_cloning_beats_uniform_ceiling_witness`: explicit bowtie witness on `Fin 5` (`6 = F 5 2`
   edges) with center clone `U = {0}` beating both the uniform expectation `42 / 5` and `(1 + p)^2 * F 5 2`.
3. `two_population_imbalance_bound`: exact balanced two-population cloning bound on `F (3 * h) 3`
   for any `s₁ + s₂ = h` (`2 ≤ h`).
4. `two_population_five_sixteenths_bound`: explicit `5/16` degree-imbalance amplification corollary
   with explicit finite-sample constant `C = 3 / 4`.
5. `centered_rayleigh_cloning_bound`: exact norm identity `∑ v, x v ^ 2 = p * (1 - p) * N` and
   symmetric Rayleigh-quotient upper and lower bounds on `|E(clonedGraph H U)|`.
6. `factor_two_upper_bound`: sharp deterministic factor-two bound `F n 3 ≤ 2 * F n 2` via
   degree-ordered greedy independent set avoiding 3-saturation of deg-3 triangles in `D(H)`.
7. `paid_compression_gluing_lower_bound`: unconditional gluing obstruction showing
   `F (s + 1) 2 ≤ 3 * B` (and `1 ≤ B` for `2 ≤ s`) whenever `s + 1 ≤ n`.
8. `lossless_compression_forces_flat_F2`: unconditional obstruction showing lossless compression
   (`B = 0`, `1 ≤ s`) forces `F n 2 ≤ F (n - s) 2 ≤ F (n - 1) 2`, and `2 ≤ s` is impossible at all `n ≥ 3`.
-/

@[expose] public section

namespace Erdos600InducedMatching

section CloningQuadraticAndSpectral

open Classical

private lemma clonedGraph_edgeFinset_card {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (U : Finset W) :
    (clonedGraph H U).edgeFinset.card = ∑ e ∈ H.edgeFinset, cloneEdgeWeight U e := by
  let HU := clonedGraph H U
  let fiber : Sym2 W → Finset (Sym2 (W ⊕ {w : W // w ∈ U})) :=
    fun e => HU.edgeFinset.filter (fun e' => Sym2.map cloneProj e' = e)
  have hEdgeBi : HU.edgeFinset = H.edgeFinset.biUnion fiber := by
    ext e'
    simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
    constructor
    · intro he'
      refine ⟨Sym2.map cloneProj e', ?_, he', rfl⟩
      induction e' using Sym2.ind with | _ x y =>
      have hxy : HU.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he'
      simpa [SimpleGraph.mem_edgeFinset] using hxy
    · rintro ⟨_, -, he', -⟩
      exact he'
  have hFiberDisj : (H.edgeFinset : Set (Sym2 W)).PairwiseDisjoint fiber := by
    intro e₁ _ e₂ _ hne
    show Disjoint (fiber e₁) (fiber e₂)
    rw [Finset.disjoint_left]
    intro e' he₁ he₂
    exact hne ((Finset.mem_filter.1 he₁).2.symm.trans (Finset.mem_filter.1 he₂).2)
  have hFiberCard : ∀ e ∈ H.edgeFinset, (fiber e).card = cloneEdgeWeight U e := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : H.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using he
    let copySet : W → Finset (W ⊕ {w : W // w ∈ U}) :=
      fun w => if h : w ∈ U then {Sum.inl w, Sum.inr ⟨w, h⟩} else {Sum.inl w}
    have hcopy_proj : ∀ {w : W} {x : W ⊕ {w' : W // w' ∈ U}},
        x ∈ copySet w ↔ cloneProj x = w := by
      intro w x
      by_cases hw : w ∈ U
      · simp only [copySet, dif_pos hw, Finset.mem_insert, Finset.mem_singleton]
        rcases x with w' | ⟨w', hw'⟩
        · simp [cloneProj]
        · simp only [cloneProj, reduceCtorEq, Sum.inr.injEq, false_or]
          exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      · simp only [copySet, dif_neg hw, Finset.mem_singleton]
        rcases x with w' | ⟨w', hw'⟩
        · simp [cloneProj]
        · simp only [cloneProj, reduceCtorEq, false_iff]
          intro h; exact hw (h ▸ hw')
    have hcopy_card : ∀ w : W, (copySet w).card = 1 + if w ∈ U then 1 else 0 := by
      intro w
      by_cases hw : w ∈ U
      · simp [copySet, hw, Finset.card_pair Sum.inl_ne_inr]
      · simp [copySet, hw]
    have hBij : (copySet u ×ˢ copySet v).card = (fiber s(u, v)).card := by
      refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
      · rintro ⟨x, y⟩ hp
        rcases Finset.mem_product.1 hp with ⟨hx, hy⟩
        rw [hcopy_proj] at hx hy
        simp only [fiber, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Sym2.map_pair_eq]
        exact ⟨by show H.Adj (cloneProj x) (cloneProj y); rw [hx, hy]; exact huv, by rw [hx, hy]⟩
      · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
        rcases Finset.mem_product.1 hp₁ with ⟨hx₁, hy₁⟩
        rcases Finset.mem_product.1 hp₂ with ⟨hx₂, hy₂⟩
        rw [hcopy_proj] at hx₁ hy₁ hx₂ hy₂
        dsimp only at hEq
        rcases Sym2.eq_iff.1 hEq with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
        · rfl
        · exact absurd (hx₁.symm.trans (congrArg cloneProj h1) |>.trans hy₂) huv.ne
      · intro e' he'
        induction e' using Sym2.ind with | _ x y =>
        simp only [fiber, Finset.mem_filter, Sym2.map_pair_eq] at he'
        rcases Sym2.eq_iff.1 he'.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨(x, y), Finset.mem_product.2 ⟨(hcopy_proj).2 hx, (hcopy_proj).2 hy⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_product.2 ⟨(hcopy_proj).2 hy, (hcopy_proj).2 hx⟩, Sym2.eq_swap⟩
    rw [← hBij, Finset.card_product, hcopy_card u, hcopy_card v]
    rfl
  rw [hEdgeBi, Finset.card_biUnion hFiberDisj]
  exact Finset.sum_congr rfl hFiberCard

private lemma sum_adj_sym2_eq_two_mul {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (g : Sym2 W → ℝ) :
    (∑ u : W, ∑ v : W, if H.Adj u v then g s(u, v) else 0) =
      2 * ∑ e ∈ H.edgeFinset, g e := by
  let adjPairs : Finset (W × W) := (Finset.univ ×ˢ Finset.univ).filter (fun p => H.Adj p.1 p.2)
  let fiber : Sym2 W → Finset (W × W) := fun e => adjPairs.filter (fun p => s(p.1, p.2) = e)
  have hL : (∑ u : W, ∑ v : W, if H.Adj u v then g s(u, v) else 0) =
      ∑ p ∈ adjPairs, g s(p.1, p.2) := by
    calc (∑ u : W, ∑ v : W, if H.Adj u v then g s(u, v) else 0)
        = ∑ p ∈ (Finset.univ : Finset W) ×ˢ (Finset.univ : Finset W),
            (if H.Adj p.1 p.2 then g s(p.1, p.2) else 0) :=
          (Finset.sum_product (Finset.univ : Finset W) (Finset.univ : Finset W)
            (fun p : W × W => if H.Adj p.1 p.2 then g s(p.1, p.2) else 0)).symm
      _ = ∑ p ∈ adjPairs, g s(p.1, p.2) := by
          rw [← Finset.sum_filter]
  have hBi : adjPairs = H.edgeFinset.biUnion fiber := by
    ext p
    simp only [adjPairs, fiber, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
    constructor
    · intro hp
      exact ⟨s(p.1, p.2), hp, hp, rfl⟩
    · rintro ⟨_, -, hp, -⟩
      exact hp
  have hDisj : (H.edgeFinset : Set (Sym2 W)).PairwiseDisjoint fiber := by
    intro e₁ _ e₂ _ hne
    show Disjoint (fiber e₁) (fiber e₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.1 hp₁).2.symm.trans (Finset.mem_filter.1 hp₂).2)
  have hFibSum : ∀ e ∈ H.edgeFinset, ∑ p ∈ fiber e, g s(p.1, p.2) = 2 * g e := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : H.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hFilt : fiber s(u, v) = {(u, v), (v, u)} := by
      ext p
      rcases p with ⟨a, b⟩
      simp only [fiber, adjPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hne : ((u, v) : W × W) ≠ (v, u) := fun h => huv.ne (congrArg Prod.fst h)
    rw [hFilt, Finset.sum_pair hne]
    dsimp only
    rw [Sym2.eq_swap]
    ring
  rw [hL, hBi, Finset.sum_biUnion hDisj, Finset.sum_congr rfl hFibSum, Finset.mul_sum]

private lemma sum_edgeFinset_add_eq_sum_deg {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (x : W → ℝ) :
    (∑ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v => x u + x v, fun _ _ => add_comm _ _⟩ e) =
      ∑ v : W, (H.degree v : ℝ) * x v := by
  let g : Sym2 W → ℝ := Sym2.lift ⟨fun u v => x u + x v, fun _ _ => add_comm _ _⟩
  have h2 := sum_adj_sym2_eq_two_mul H g
  have hg : ∀ u v : W, g s(u, v) = x u + x v := fun u v => rfl
  have hOneSide : (∑ u : W, ∑ v : W, if H.Adj u v then x u else 0) =
      ∑ u : W, (H.degree u : ℝ) * x u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdeg : (Finset.univ.filter (fun v : W => H.Adj u v)).card = H.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext v
      simp [SimpleGraph.mem_neighborFinset]
    calc (∑ v : W, if H.Adj u v then x u else 0)
        = ∑ _v ∈ Finset.univ.filter (fun v : W => H.Adj u v), x u := by
          rw [← Finset.sum_filter]
      _ = ((Finset.univ.filter (fun v : W => H.Adj u v)).card : ℝ) * x u := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (H.degree u : ℝ) * x u := by rw [hdeg]
  have hOtherSide : (∑ u : W, ∑ v : W, if H.Adj u v then x v else 0) =
      ∑ v : W, (H.degree v : ℝ) * x v := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_).trans hOneSide
    simp [H.adj_comm]
  have hSplit : (∑ u : W, ∑ v : W, if H.Adj u v then g s(u, v) else 0) =
      2 * ∑ v : W, (H.degree v : ℝ) * x v := by
    calc (∑ u : W, ∑ v : W, if H.Adj u v then g s(u, v) else 0)
        = ∑ u : W, ∑ v : W, ((if H.Adj u v then x u else 0) + (if H.Adj u v then x v else 0)) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [hg]
          by_cases huv : H.Adj u v <;> simp [huv]
      _ = (∑ u : W, ∑ v : W, if H.Adj u v then x u else 0) +
          (∑ u : W, ∑ v : W, if H.Adj u v then x v else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = 2 * ∑ v : W, (H.degree v : ℝ) * x v := by
          rw [hOneSide, hOtherSide]
          ring
  linarith

private lemma sum_edgeFinset_mul_eq_half_quadA {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (x : W → ℝ) :
    (∑ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v => x u * x v, fun _ _ => mul_comm _ _⟩ e) =
      (1 / 2 : ℝ) * quadA H x := by
  let g : Sym2 W → ℝ := Sym2.lift ⟨fun u v => x u * x v, fun _ _ => mul_comm _ _⟩
  have h2 := sum_adj_sym2_eq_two_mul H g
  have hQ : (∑ u : W, ∑ v : W, if H.Adj u v then g s(u, v) else 0) = quadA H x := rfl
  linarith

/-- Track A: exact quadratic decomposition of `|E(clonedGraph H U)|` in terms of centered
indicator `x = w - p`, vertex degrees, and `quadA H x`. -/
theorem targeted_cloning_quadratic_decomp {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (U : Finset W) (hN : 0 < Fintype.card W) :
    let N := Fintype.card W
    let m := H.edgeFinset.card
    let p : ℝ := (U.card : ℝ) / (N : ℝ)
    let w : W → ℝ := fun v => if v ∈ U then 1 else 0
    let x : W → ℝ := fun v => w v - p
    let d : W → ℝ := fun v => (H.degree v : ℝ)
    (∑ v : W, x v = 0) ∧
    ((clonedGraph H U).edgeFinset.card : ℝ) =
      (1 + p) ^ 2 * (m : ℝ) + (1 + p) * (∑ v : W, d v * x v) + (1 / 2 : ℝ) * quadA H x := by
  set N := Fintype.card W
  set m := H.edgeFinset.card
  set p : ℝ := (U.card : ℝ) / (N : ℝ)
  set w : W → ℝ := fun v => if v ∈ U then 1 else 0
  set x : W → ℝ := fun v => w v - p
  set d : W → ℝ := fun v => (H.degree v : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hSumW : (∑ v : W, w v) = (U.card : ℝ) := by
    calc (∑ v : W, w v)
        = ∑ v ∈ Finset.univ, (if v ∈ U then (1 : ℝ) else 0) := rfl
      _ = ∑ _v ∈ Finset.univ.filter (fun v : W => v ∈ U), (1 : ℝ) := by
          rw [← Finset.sum_filter]
      _ = ((Finset.univ.filter (fun v : W => v ∈ U)).card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (U.card : ℝ) := by
          congr 2
          ext v
          simp
  have hSumX : ∑ v : W, x v = 0 := by
    calc ∑ v : W, x v
        = (∑ v : W, w v) - ∑ _v : W, p := by simp [x, Finset.sum_sub_distrib]
      _ = (U.card : ℝ) - (N : ℝ) * p := by
          rw [hSumW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 0 := by
          dsimp only [p]
          field_simp [hN_pos.ne']
          ring
  let gAdd : Sym2 W → ℝ := Sym2.lift ⟨fun u v => x u + x v, fun _ _ => add_comm _ _⟩
  let gMul : Sym2 W → ℝ := Sym2.lift ⟨fun u v => x u * x v, fun _ _ => mul_comm _ _⟩
  have hPoint : ∀ e ∈ H.edgeFinset,
      (cloneEdgeWeight U e : ℝ) = (1 + p) ^ 2 + (1 + p) * gAdd e + gMul e := by
    intro e _
    induction e using Sym2.ind with | _ u v =>
    change ((1 + if u ∈ U then 1 else 0) * (1 + if v ∈ U then 1 else 0) : ℕ) =
      (1 + p) ^ 2 + (1 + p) * (x u + x v) + x u * x v
    have hwu : ((1 + if u ∈ U then 1 else 0 : ℕ) : ℝ) = 1 + p + x u := by
      dsimp only [x, w]
      by_cases hu : u ∈ U
      · simp [hu]; ring
      · simp [hu]
    have hwv : ((1 + if v ∈ U then 1 else 0 : ℕ) : ℝ) = 1 + p + x v := by
      dsimp only [x, w]
      by_cases hv : v ∈ U
      · simp [hv]; ring
      · simp [hv]
    rw [Nat.cast_mul, hwu, hwv]
    ring
  have hCard : ((clonedGraph H U).edgeFinset.card : ℝ) =
      (1 + p) ^ 2 * (m : ℝ) + (1 + p) * (∑ v : W, d v * x v) + (1 / 2 : ℝ) * quadA H x := by
    rw [clonedGraph_edgeFinset_card]
    push_cast
    calc ∑ e ∈ H.edgeFinset, (cloneEdgeWeight U e : ℝ)
        = ∑ e ∈ H.edgeFinset, ((1 + p) ^ 2 + (1 + p) * gAdd e + gMul e) :=
          Finset.sum_congr rfl hPoint
      _ = (∑ _e ∈ H.edgeFinset, (1 + p) ^ 2) +
            (∑ e ∈ H.edgeFinset, (1 + p) * gAdd e) + (∑ e ∈ H.edgeFinset, gMul e) := by
          simp only [Finset.sum_add_distrib]
      _ = (1 + p) ^ 2 * (m : ℝ) + (1 + p) * (∑ e ∈ H.edgeFinset, gAdd e) +
            (∑ e ∈ H.edgeFinset, gMul e) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm (m : ℝ), ← Finset.mul_sum]
      _ = (1 + p) ^ 2 * (m : ℝ) + (1 + p) * (∑ v : W, d v * x v) + (1 / 2 : ℝ) * quadA H x := by
          rw [sum_edgeFinset_add_eq_sum_deg, sum_edgeFinset_mul_eq_half_quadA]
  exact ⟨hSumX, hCard⟩

/-- Track C: centered Rayleigh-quotient upper and lower bounds for `|E(clonedGraph H U)|`,
together with the exact norm identity `∑ v, x v ^ 2 = p * (1 - p) * N`. -/
theorem centered_rayleigh_cloning_bound {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (U : Finset W) (hN : 0 < Fintype.card W) :
    let N := Fintype.card W
    let m := H.edgeFinset.card
    let p : ℝ := (U.card : ℝ) / (N : ℝ)
    let w : W → ℝ := fun v => if v ∈ U then 1 else 0
    let x : W → ℝ := fun v => w v - p
    let d : W → ℝ := fun v => (H.degree v : ℝ)
    (∑ v : W, x v ^ 2 = p * (1 - p) * (N : ℝ)) ∧
    (∀ Λ : ℝ, (∀ y : W → ℝ, ∑ v : W, y v = 0 → quadA H y ≤ Λ * ∑ v : W, y v ^ 2) →
      ((clonedGraph H U).edgeFinset.card : ℝ) ≤
        (1 + p) ^ 2 * (m : ℝ) + (1 + p) * (∑ v : W, d v * x v) +
          (1 / 2 : ℝ) * Λ * (p * (1 - p) * (N : ℝ))) ∧
    (∀ lamMin : ℝ, (∀ y : W → ℝ, ∑ v : W, y v = 0 → lamMin * ∑ v : W, y v ^ 2 ≤ quadA H y) →
      (1 + p) ^ 2 * (m : ℝ) + (1 + p) * (∑ v : W, d v * x v) +
          (1 / 2 : ℝ) * lamMin * (p * (1 - p) * (N : ℝ)) ≤
        ((clonedGraph H U).edgeFinset.card : ℝ)) := by
  set N := Fintype.card W
  set m := H.edgeFinset.card
  set p : ℝ := (U.card : ℝ) / (N : ℝ)
  set w : W → ℝ := fun v => if v ∈ U then 1 else 0
  set x : W → ℝ := fun v => w v - p
  set d : W → ℝ := fun v => (H.degree v : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hSumW : (∑ v : W, w v) = p * (N : ℝ) := by
    have hU : (∑ v : W, w v) = (U.card : ℝ) := by
      calc (∑ v : W, w v)
          = ∑ _v ∈ Finset.univ.filter (fun v : W => v ∈ U), (1 : ℝ) := by
            rw [← Finset.sum_filter]
        _ = ((Finset.univ.filter (fun v : W => v ∈ U)).card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (U.card : ℝ) := by
            congr 2; ext v; simp
    rw [hU]
    dsimp only [p]
    field_simp [hN_pos.ne']
  have hWsq : ∀ v : W, x v ^ 2 = (1 - 2 * p) * w v + p ^ 2 := by
    intro v
    dsimp only [x, w]
    by_cases hv : v ∈ U
    · simp [hv]; ring
    · simp [hv]
  have hNormSq : ∑ v : W, x v ^ 2 = p * (1 - p) * (N : ℝ) := by
    calc ∑ v : W, x v ^ 2
        = ∑ v : W, ((1 - 2 * p) * w v + p ^ 2) := Finset.sum_congr rfl (fun v _ => hWsq v)
      _ = (1 - 2 * p) * (∑ v : W, w v) + ∑ _v : W, p ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (1 - 2 * p) * (p * (N : ℝ)) + (N : ℝ) * p ^ 2 := by
          rw [hSumW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = p * (1 - p) * (N : ℝ) := by ring
  have hDecomp := targeted_cloning_quadratic_decomp H U hN
  have hUpper : ∀ Λ : ℝ,
      (∀ y : W → ℝ, ∑ v : W, y v = 0 → quadA H y ≤ Λ * ∑ v : W, y v ^ 2) →
      ((clonedGraph H U).edgeFinset.card : ℝ) ≤
        (1 + p) ^ 2 * (m : ℝ) + (1 + p) * (∑ v : W, d v * x v) +
          (1 / 2 : ℝ) * Λ * (p * (1 - p) * (N : ℝ)) := by
    intro Λ hΛ
    have hq := hΛ x hDecomp.1
    rw [hNormSq] at hq
    nlinarith [hDecomp.2]
  have hLower : ∀ lamMin : ℝ,
      (∀ y : W → ℝ, ∑ v : W, y v = 0 → lamMin * ∑ v : W, y v ^ 2 ≤ quadA H y) →
      (1 + p) ^ 2 * (m : ℝ) + (1 + p) * (∑ v : W, d v * x v) +
          (1 / 2 : ℝ) * lamMin * (p * (1 - p) * (N : ℝ)) ≤
        ((clonedGraph H U).edgeFinset.card : ℝ) := by
    intro lamMin hlam
    have hq := hlam x hDecomp.1
    rw [hNormSq] at hq
    nlinarith [hDecomp.2]
  exact ⟨hNormSq, hUpper, hLower⟩

end CloningQuadraticAndSpectral

section WitnessCounterexample

private def bowtieAdjBool (a b : Fin 5) : Bool :=
  a != b && (a == 0 || b == 0 || (a == 1 && b == 2) || (a == 2 && b == 1) ||
    (a == 3 && b == 4) || (a == 4 && b == 3))

private abbrev bowtieAdj (a b : Fin 5) : Prop := bowtieAdjBool a b = true

private lemma bowtieAdj_symm : ∀ a b : Fin 5, bowtieAdj a b → bowtieAdj b a := by decide

private lemma bowtieAdj_loopless : ∀ a : Fin 5, ¬ bowtieAdj a a := by decide

private lemma bowtieAdj_unique_common :
    ∀ u v : Fin 5, bowtieAdj u v →
      ∃ z₀ : Fin 5, ∀ z : Fin 5, (bowtieAdj u z ∧ bowtieAdj v z) ↔ z = z₀ := by decide

private def bowtieGraph : SimpleGraph (Fin 5) where
  Adj := bowtieAdj
  symm a b h := bowtieAdj_symm a b h
  loopless := ⟨bowtieAdj_loopless⟩

private lemma bowtieAdj_mem_iff :
    ∀ a b : Fin 5,
      bowtieAdj a b ↔
        s(a, b) ∈ ({s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(0, 4), s(3, 4)} : Finset (Sym2 (Fin 5))) := by
  decide

private lemma bowtieGraph_adj_iff :
    ∀ a b : Fin 5,
      bowtieGraph.Adj a b ↔
        s(a, b) ∈ ({s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(0, 4), s(3, 4)} : Finset (Sym2 (Fin 5))) :=
  bowtieAdj_mem_iff

open Classical

private lemma bowtieGraph_edgeFinset :
    bowtieGraph.edgeFinset =
      ({s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(0, 4), s(3, 4)} : Finset (Sym2 (Fin 5))) := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simpa [SimpleGraph.mem_edgeFinset] using bowtieGraph_adj_iff a b

private lemma bowtieGraph_card : bowtieGraph.edgeFinset.card = 6 := by
  rw [bowtieGraph_edgeFinset]
  rw [Finset.card_insert_of_notMem (by simp)]
  rw [Finset.card_insert_of_notMem (by simp)]
  rw [Finset.card_insert_of_notMem (by simp)]
  rw [Finset.card_insert_of_notMem (by simp)]
  rw [Finset.card_insert_of_notMem (by simp)]
  simp

private lemma bowtieGraph_common_card_one {u v : Fin 5} (hab : bowtieGraph.Adj u v) :
    (Finset.univ.filter (fun z : Fin 5 => bowtieGraph.Adj u z ∧ bowtieGraph.Adj v z)).card = 1 := by
  obtain ⟨z₀, hz₀⟩ := bowtieAdj_unique_common u v hab
  rw [Finset.card_eq_one]
  refine ⟨z₀, ?_⟩
  ext z
  simpa [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, bowtieGraph] using hz₀ z

private lemma bowtieGraph_admissible : Admissible bowtieGraph 2 := by
  have hTriOne : ∀ e ∈ bowtieGraph.edgeFinset, (trianglesContaining bowtieGraph e).card = 1 := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hab : bowtieGraph.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
    rw [card_trianglesContaining_eq_card_commonNeighbors bowtieGraph hab]
    exact bowtieGraph_common_card_one hab
  exact ⟨fun e he => Finset.card_pos.1 (by rw [hTriOne e he]; omega),
    fun e he => by rw [hTriOne e he]⟩

private lemma F_five_two_eq_six : F 5 2 = 6 := by
  have hGe : 6 ≤ F 5 2 := bowtieGraph_card ▸ card_le_F bowtieGraph_admissible
  have hLe : F 5 2 ≤ 6 := by
    obtain ⟨G, hG, hcard⟩ := F_spec 5 2
    rw [← hcard]
    by_cases hDeg4 : ∃ v : Fin 5, 4 ≤ G.degree v
    · obtain ⟨v, hv4⟩ := hDeg4
      have hv_lt : G.degree v < 5 := by
        simpa [Fintype.card_fin] using G.degree_lt_card_verts v
      have hv_eq : G.degree v = 4 := by omega
      have hCM := canonical_matching_is_induced_and_disjoint G hG
      let M := canonicalMatching G v
      have hM_ind := hCM.1 v
      have hM_deg : 2 * M.card = G.degree v := hCM.2.2.2.2 v
      have hM_card : M.card = 2 := by omega
      have hSupp_card : (edgeSupport M).card = 4 := by
        rw [card_edgeSupport_of_matching hM_ind.1 hM_ind.2.1, hM_card]
      have hSupp_sub : edgeSupport M ⊆ Finset.univ.erase v := by
        intro u hu
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ u⟩
        obtain ⟨e, heM, hu_e⟩ := mem_edgeSupport_iff.1 hu
        have he_filt := Finset.mem_filter.1 heM
        exact (he_filt.2 u hu_e).ne.symm
      have hSupp_eq : edgeSupport M = Finset.univ.erase v :=
        Finset.eq_of_subset_of_card_le hSupp_sub
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
            Fintype.card_fin, hSupp_card])
      have hPart : G.edgeFinset.card =
          (G.edgeFinset.filter (fun e => v ∈ e)).card +
          (G.edgeFinset.filter (fun e => v ∉ e)).card := by
        rw [Finset.card_filter_add_card_filter_not]
      have hIncCard : (G.edgeFinset.filter (fun e => v ∈ e)).card = G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        symm
        refine Finset.card_bij (fun x _ => s(v, x)) ?_ ?_ ?_
        · intro x hx
          have hvx : G.Adj v x := (SimpleGraph.mem_neighborFinset G v x).1 hx
          exact Finset.mem_filter.2 ⟨by simpa [SimpleGraph.mem_edgeFinset] using hvx,
            Sym2.mem_iff.2 (Or.inl rfl)⟩
        · intro x₁ hx₁ x₂ _ hEq
          have hvx₁ : G.Adj v x₁ := (SimpleGraph.mem_neighborFinset G v x₁).1 hx₁
          rcases Sym2.eq_iff.1 hEq with ⟨_, h⟩ | ⟨_, h2⟩
          · exact h
          · exact absurd h2.symm hvx₁.ne
        · intro e he
          rcases Finset.mem_filter.1 he with ⟨heG, hve⟩
          obtain ⟨x, rfl, hvx⟩ := exists_adj_of_mem_edge heG hve
          exact ⟨x, (SimpleGraph.mem_neighborFinset G v x).2 hvx, rfl⟩
      have hNonIncSub : G.edgeFinset.filter (fun e => v ∉ e) ⊆ M := by
        intro e he
        rcases Finset.mem_filter.1 he with ⟨heG, hnv⟩
        induction e using Sym2.ind with | _ x y =>
        have hxy : G.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using heG
        have hx_ne : x ≠ v := fun h => hnv (by rw [h]; exact Sym2.mem_iff.2 (Or.inl rfl))
        have hy_ne : y ≠ v := fun h => hnv (by rw [h]; exact Sym2.mem_iff.2 (Or.inr rfl))
        have hxU : x ∈ edgeSupport M := hSupp_eq ▸ Finset.mem_erase.2 ⟨hx_ne, Finset.mem_univ x⟩
        have hyU : y ∈ edgeSupport M := hSupp_eq ▸ Finset.mem_erase.2 ⟨hy_ne, Finset.mem_univ y⟩
        exact hM_ind.2.2 x hxU y hyU hxy
      have hNonIncCard : (G.edgeFinset.filter (fun e => v ∉ e)).card ≤ 2 :=
        (Finset.card_le_card hNonIncSub).trans (le_of_eq hM_card)
      omega
    · have hDegLe2 : ∀ v : Fin 5, G.degree v ≤ 2 := by
        intro v
        have hlt : G.degree v < 4 := Nat.lt_of_not_ge fun h => hDeg4 ⟨v, h⟩
        have hEven := (canonical_matching_is_induced_and_disjoint G hG).2.2.2.2 v
        omega
      have hCM := canonical_matching_is_induced_and_disjoint G hG
      have hSum : ∑ v : Fin 5, G.degree v = 2 * G.edgeFinset.card := by
        calc ∑ v : Fin 5, G.degree v
            = ∑ v : Fin 5, 2 * (canonicalMatching G v).card :=
              Finset.sum_congr rfl fun v _ => (hCM.2.2.2.2 v).symm
          _ = 2 * ∑ v : Fin 5, (canonicalMatching G v).card := (Finset.mul_sum _ _ _).symm
          _ = 2 * G.edgeFinset.card := by rw [hCM.2.2.2.1]
      have hSumLe : ∑ v : Fin 5, G.degree v ≤ 10 := by
        calc ∑ v : Fin 5, G.degree v
            ≤ ∑ _v : Fin 5, 2 := Finset.sum_le_sum (fun v _ => hDegLe2 v)
          _ = 10 := by simp
      omega
  omega

/-- Track A counterexample: an explicit cap-1 extremizer `H` on `N` vertices (`m_H = F N 2`) and
clone set `U` of size `s` strictly beat both the uniform subset-cloning expectation and
`(1 + p)^2 * F N 2`. -/
theorem targeted_cloning_beats_uniform_ceiling_witness :
    ∃ (N s : ℕ) (H : SimpleGraph (Fin N)) (U : Finset (Fin N)),
      2 ≤ N ∧ 1 ≤ s ∧ s ≤ N ∧
      Admissible H 2 ∧
      H.edgeFinset.card = F N 2 ∧
      U.card = s ∧
      let m : ℕ := H.edgeFinset.card
      let p : ℝ := (s : ℝ) / (N : ℝ)
      (m : ℝ) * (1 + 2 * (s : ℝ) / (N : ℝ) +
          (s : ℝ) * ((s : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))) <
        ((clonedGraph H U).edgeFinset.card : ℝ) ∧
      (1 + p) ^ 2 * (F N 2 : ℝ) < ((clonedGraph H U).edgeFinset.card : ℝ) := by
  let U : Finset (Fin 5) := {0}
  have hClone : (clonedGraph bowtieGraph U).edgeFinset.card = 10 := by
    rw [clonedGraph_edgeFinset_card, bowtieGraph_edgeFinset]
    rw [Finset.sum_insert (by simp)]
    rw [Finset.sum_insert (by simp)]
    rw [Finset.sum_insert (by simp)]
    rw [Finset.sum_insert (by simp)]
    rw [Finset.sum_insert (by simp)]
    rw [Finset.sum_singleton]
    have hw01 : cloneEdgeWeight U s((0 : Fin 5), (1 : Fin 5)) = 2 := by
      change (1 + if (0 : Fin 5) ∈ U then 1 else 0) * (1 + if (1 : Fin 5) ∈ U then 1 else 0) = 2
      simp [U]
    have hw02 : cloneEdgeWeight U s((0 : Fin 5), (2 : Fin 5)) = 2 := by
      change (1 + if (0 : Fin 5) ∈ U then 1 else 0) * (1 + if (2 : Fin 5) ∈ U then 1 else 0) = 2
      simp [U]
    have hw12 : cloneEdgeWeight U s((1 : Fin 5), (2 : Fin 5)) = 1 := by
      change (1 + if (1 : Fin 5) ∈ U then 1 else 0) * (1 + if (2 : Fin 5) ∈ U then 1 else 0) = 1
      simp [U]
    have hw03 : cloneEdgeWeight U s((0 : Fin 5), (3 : Fin 5)) = 2 := by
      change (1 + if (0 : Fin 5) ∈ U then 1 else 0) * (1 + if (3 : Fin 5) ∈ U then 1 else 0) = 2
      simp [U]
    have hw04 : cloneEdgeWeight U s((0 : Fin 5), (4 : Fin 5)) = 2 := by
      change (1 + if (0 : Fin 5) ∈ U then 1 else 0) * (1 + if (4 : Fin 5) ∈ U then 1 else 0) = 2
      simp [U]
    have hw34 : cloneEdgeWeight U s((3 : Fin 5), (4 : Fin 5)) = 1 := by
      change (1 + if (3 : Fin 5) ∈ U then 1 else 0) * (1 + if (4 : Fin 5) ∈ U then 1 else 0) = 1
      simp [U]
    rw [hw01, hw02, hw12, hw03, hw04, hw34]
    rfl
  refine ⟨5, 1, bowtieGraph, U, by decide, by decide, by decide, bowtieGraph_admissible,
    by rw [bowtieGraph_card, F_five_two_eq_six], Finset.card_singleton 0, ?_, ?_⟩
  · dsimp only; rw [bowtieGraph_card, hClone]; norm_num
  · dsimp only; rw [F_five_two_eq_six, hClone]; norm_num

end WitnessCounterexample

section TwoPopulationImbalance

open Classical

private lemma card_powersetCard_mem_one_on {W : Type} [DecidableEq W]
    (A : Finset W) {u : W} (hu : u ∈ A) (s : ℕ) :
    A.card * ((A.powersetCard s).filter (fun U => u ∈ U)).card =
      s * Nat.choose A.card s := by
  cases s with
  | zero =>
    have hEmpty : (A.powersetCard 0).filter (fun U => u ∈ U) = ∅ := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, rfl⟩
      simp
    rw [hEmpty, Finset.card_empty]
    simp
  | succ s' =>
    have hBij : ((A.powersetCard (s' + 1)).filter (fun U => u ∈ U)).card =
        ((A.erase u).powersetCard s').card := by
      refine Finset.card_bij (fun U _ => U.erase u) ?_ ?_ ?_
      · intro U hU
        rcases Finset.mem_filter.1 hU with ⟨hUp, huU⟩
        rcases Finset.mem_powersetCard.1 hUp with ⟨hUA, hUcard⟩
        refine Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
        · exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, hUA (Finset.mem_erase.1 hx).2⟩
        · rw [Finset.card_erase_of_mem huU, hUcard]
          omega
      · intro U₁ hU₁ U₂ hU₂ hEq
        have hu₁ := (Finset.mem_filter.1 hU₁).2
        have hu₂ := (Finset.mem_filter.1 hU₂).2
        dsimp only at hEq
        rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, hEq]
      · intro B hB
        rcases Finset.mem_powersetCard.1 hB with ⟨hBsub, hBcard⟩
        have huB : u ∉ B := fun hu' => (Finset.mem_erase.1 (hBsub hu')).1 rfl
        have hSub : insert u B ⊆ A := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hxB
          · exact hu
          · exact (Finset.mem_erase.1 (hBsub hxB)).2
        refine ⟨insert u B, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hSub, ?_⟩,
          Finset.mem_insert_self u B⟩, Finset.erase_insert huB⟩
        rw [Finset.card_insert_of_notMem huB, hBcard]
    rw [hBij, Finset.card_powersetCard, Finset.card_erase_of_mem hu]
    have hMul := Nat.choose_mul (n := A.card) (k := s' + 1) (s := 1) (by omega : 1 ≤ s' + 1)
    simp only [Nat.choose_one_right, Nat.add_sub_cancel] at hMul
    linarith

private lemma card_powersetCard_mem_two_on {W : Type} [DecidableEq W]
    (A : Finset W) {u v : W} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) (s : ℕ) :
    (A.card * (A.card - 1)) * ((A.powersetCard s).filter (fun U => u ∈ U ∧ v ∈ U)).card =
      s * (s - 1) * Nat.choose A.card s := by
  rcases Nat.lt_or_ge s 2 with hs2 | hs2
  · have hEmpty : (A.powersetCard s).filter (fun U => u ∈ U ∧ v ∈ U) = ∅ := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, hUcard⟩ huU hvU
      have hsub : ({u, v} : Finset W) ⊆ U := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair huv, hUcard] at hle
      omega
    rw [hEmpty, Finset.card_empty, mul_zero]
    have hss : s * (s - 1) = 0 := by
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp
    rw [hss, zero_mul]
  · have hpair_sub : ({u, v} : Finset W) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hBij : ((A.powersetCard s).filter (fun U => u ∈ U ∧ v ∈ U)).card =
        ((A \ {u, v}).powersetCard (s - 2)).card := by
      refine Finset.card_bij (fun U _ => U \ {u, v}) ?_ ?_ ?_
      · intro U hU
        rcases Finset.mem_filter.1 hU with ⟨hUp, huU, hvU⟩
        rcases Finset.mem_powersetCard.1 hUp with ⟨hUA, hUcard⟩
        have hsub : ({u, v} : Finset W) ⊆ U := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        refine Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
        · exact Finset.mem_sdiff.2 ⟨hUA (Finset.mem_sdiff.1 hx).1, (Finset.mem_sdiff.1 hx).2⟩
        · rw [Finset.card_sdiff_of_subset hsub, hUcard, Finset.card_pair huv]
      · intro U₁ hU₁ U₂ hU₂ hEq
        rcases Finset.mem_filter.1 hU₁ with ⟨_, hu₁, hv₁⟩
        rcases Finset.mem_filter.1 hU₂ with ⟨_, hu₂, hv₂⟩
        have hsub₁ : ({u, v} : Finset W) ⊆ U₁ := by
          intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hu₁
          · rw [Finset.mem_singleton.1 hx]; exact hv₁
        have hsub₂ : ({u, v} : Finset W) ⊆ U₂ := by
          intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hu₂
          · rw [Finset.mem_singleton.1 hx]; exact hv₂
        dsimp only at hEq
        rw [← Finset.union_sdiff_of_subset hsub₁, ← Finset.union_sdiff_of_subset hsub₂, hEq]
      · intro B hB
        rcases Finset.mem_powersetCard.1 hB with ⟨hBsub, hBcard⟩
        have hDisj : Disjoint ({u, v} : Finset W) B := by
          rw [Finset.disjoint_left]
          intro x hx hxb
          exact (Finset.mem_sdiff.1 (hBsub hxb)).2 hx
        have hSub : {u, v} ∪ B ⊆ A := by
          intro x hx
          rcases Finset.mem_union.1 hx with hx1 | hx2
          · exact hpair_sub hx1
          · exact (Finset.mem_sdiff.1 (hBsub hx2)).1
        refine ⟨{u, v} ∪ B, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hSub, ?_⟩,
          by simp, by simp⟩, Finset.union_sdiff_cancel_left hDisj⟩
        rw [Finset.card_union_of_disjoint hDisj, Finset.card_pair huv, hBcard]
        omega
    rw [hBij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair huv]
    have hMul := Nat.choose_mul (n := A.card) (k := s) (s := 2) hs2
    have h2A : 2 * Nat.choose A.card 2 = A.card * (A.card - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self A.card).two_dvd]
    have h2s : 2 * Nat.choose s 2 = s * (s - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd]
    have h2Eq : 2 * (A.card * (A.card - 1) * Nat.choose (A.card - 2) (s - 2)) =
        2 * (s * (s - 1) * Nat.choose A.card s) := by
      calc 2 * (A.card * (A.card - 1) * Nat.choose (A.card - 2) (s - 2))
          = (2 * Nat.choose A.card 2) * Nat.choose (A.card - 2) (s - 2) * 2 := by rw [h2A]; ring
        _ = 2 * (Nat.choose A.card 2 * Nat.choose (A.card - 2) (s - 2)) * 2 := by ring
        _ = 2 * (Nat.choose A.card s * Nat.choose s 2) * 2 := by rw [hMul]
        _ = 2 * ((2 * Nat.choose s 2) * Nat.choose A.card s) := by ring
        _ = 2 * (s * (s - 1) * Nat.choose A.card s) := by rw [h2s]
    omega

private lemma sum_powersetCard_one_plus_real {W : Type} [DecidableEq W]
    (A : Finset W) {h s : ℕ} (hA : A.card = h) (hh : 1 ≤ h) {u : W} (hu : u ∈ A) :
    ∑ U ∈ A.powersetCard s, (1 + if u ∈ U then (1 : ℝ) else 0) =
      (Nat.choose h s : ℝ) * (1 + (s : ℝ) / (h : ℝ)) := by
  let P := A.powersetCard s
  have h1 := card_powersetCard_mem_one_on A hu s
  rw [hA] at h1
  have h1R : (h : ℝ) * ((P.filter (fun U => u ∈ U)).card : ℝ) = (s : ℝ) * (Nat.choose h s : ℝ) := by
    exact_mod_cast h1
  have hSum : ∑ U ∈ P, (1 + if u ∈ U then (1 : ℝ) else 0) =
      (P.card : ℝ) + ((P.filter (fun U => u ∈ U)).card : ℝ) := by
    calc ∑ U ∈ P, (1 + if u ∈ U then (1 : ℝ) else 0)
        = (∑ _U ∈ P, (1 : ℝ)) + ∑ U ∈ P, (if u ∈ U then (1 : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ = (P.card : ℝ) + ((P.filter (fun U => u ∈ U)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const,
            nsmul_eq_mul, mul_one]
  have hP : P.card = Nat.choose h s := by simp [P, Finset.card_powersetCard, hA]
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 hh
  rw [hSum, hP]
  apply mul_left_cancel₀ hh_pos.ne'
  calc (h : ℝ) * ((Nat.choose h s : ℝ) + ((P.filter (fun U => u ∈ U)).card : ℝ))
      = (h : ℝ) * (Nat.choose h s : ℝ) + (h : ℝ) * ((P.filter (fun U => u ∈ U)).card : ℝ) := by
        ring
    _ = (h : ℝ) * (Nat.choose h s : ℝ) + (s : ℝ) * (Nat.choose h s : ℝ) := by rw [h1R]
    _ = (h : ℝ) * ((Nat.choose h s : ℝ) * (1 + (s : ℝ) / (h : ℝ))) := by
        field_simp [hh_pos.ne']

private lemma sum_powersetCard_cloneWeight_within_real {W : Type} [DecidableEq W]
    (A : Finset W) {h s : ℕ} (hA : A.card = h) (hh : 2 ≤ h)
    {u v : W} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) :
    ∑ U ∈ A.powersetCard s, (cloneEdgeWeight U s(u, v) : ℝ) =
      (Nat.choose h s : ℝ) *
        ((1 + (s : ℝ) / (h : ℝ)) ^ 2 -
          ((s : ℝ) / (h : ℝ)) * (1 - (s : ℝ) / (h : ℝ)) / ((h : ℝ) - 1)) := by
  let P := A.powersetCard s
  have h1u := card_powersetCard_mem_one_on A hu s
  have h1v := card_powersetCard_mem_one_on A hv s
  have h2uv := card_powersetCard_mem_two_on A hu hv huv s
  rw [hA] at h1u h1v h2uv
  have hW : ∀ U : Finset W, (cloneEdgeWeight U s(u, v) : ℝ) =
      1 + (if u ∈ U then (1 : ℝ) else 0) + (if v ∈ U then (1 : ℝ) else 0) +
        (if u ∈ U ∧ v ∈ U then (1 : ℝ) else 0) := by
    intro U
    change (((1 + if u ∈ U then 1 else 0) * (1 + if v ∈ U then 1 else 0) : ℕ) : ℝ) = _
    by_cases h1 : u ∈ U <;> by_cases h2 : v ∈ U <;> simp [h1, h2] <;> norm_num
  have hSumNat :
      ∑ U ∈ P, (cloneEdgeWeight U s(u, v) : ℝ) =
        (P.card : ℝ) + ((P.filter (fun U => u ∈ U)).card : ℝ) +
          ((P.filter (fun U => v ∈ U)).card : ℝ) +
          ((P.filter (fun U => u ∈ U ∧ v ∈ U)).card : ℝ) := by
    calc ∑ U ∈ P, (cloneEdgeWeight U s(u, v) : ℝ)
        = ∑ U ∈ P, (1 + (if u ∈ U then (1 : ℝ) else 0) + (if v ∈ U then (1 : ℝ) else 0) +
            (if u ∈ U ∧ v ∈ U then (1 : ℝ) else 0)) := Finset.sum_congr rfl (fun U _ => hW U)
      _ = (∑ _U ∈ P, (1 : ℝ)) + (∑ U ∈ P, if u ∈ U then (1 : ℝ) else 0) +
            (∑ U ∈ P, if v ∈ U then (1 : ℝ) else 0) +
            (∑ U ∈ P, if u ∈ U ∧ v ∈ U then (1 : ℝ) else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = (P.card : ℝ) + ((P.filter (fun U => u ∈ U)).card : ℝ) +
            ((P.filter (fun U => v ∈ U)).card : ℝ) +
            ((P.filter (fun U => u ∈ U ∧ v ∈ U)).card : ℝ) := by
          simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hP : P.card = Nat.choose h s := by simp [P, Finset.card_powersetCard, hA]
  have hNatMul :
      h * (h - 1) * (P.card + (P.filter (fun U => u ∈ U)).card +
        (P.filter (fun U => v ∈ U)).card + (P.filter (fun U => u ∈ U ∧ v ∈ U)).card) =
      Nat.choose h s * (h * (h - 1) + 2 * s * (h - 1) + s * (s - 1)) := by
    calc h * (h - 1) * (P.card + (P.filter (fun U => u ∈ U)).card +
          (P.filter (fun U => v ∈ U)).card + (P.filter (fun U => u ∈ U ∧ v ∈ U)).card)
        = h * (h - 1) * P.card + (h - 1) * (h * (P.filter (fun U => u ∈ U)).card) +
          (h - 1) * (h * (P.filter (fun U => v ∈ U)).card) +
          (h * (h - 1)) * (P.filter (fun U => u ∈ U ∧ v ∈ U)).card := by ring
      _ = h * (h - 1) * Nat.choose h s + (h - 1) * (s * Nat.choose h s) +
          (h - 1) * (s * Nat.choose h s) + s * (s - 1) * Nat.choose h s := by
          rw [hP, h1u, h1v, h2uv]
      _ = Nat.choose h s * (h * (h - 1) + 2 * s * (h - 1) + s * (s - 1)) := by ring
  have hRealMul :
      (h : ℝ) * ((h : ℝ) - 1) *
          ((P.card : ℝ) + ((P.filter (fun U => u ∈ U)).card : ℝ) +
            ((P.filter (fun U => v ∈ U)).card : ℝ) +
            ((P.filter (fun U => u ∈ U ∧ v ∈ U)).card : ℝ)) =
        (Nat.choose h s : ℝ) *
          ((h : ℝ) * ((h : ℝ) - 1) + 2 * (s : ℝ) * ((h : ℝ) - 1) + (s : ℝ) * ((s : ℝ) - 1)) := by
    have hCast :
        ((h * (h - 1) * (P.card + (P.filter (fun U => u ∈ U)).card +
          (P.filter (fun U => v ∈ U)).card + (P.filter (fun U => u ∈ U ∧ v ∈ U)).card) : ℕ) : ℝ) =
        ((Nat.choose h s * (h * (h - 1) + 2 * s * (h - 1) + s * (s - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hNatMul
    have hss : (s : ℝ) * ((s - 1 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
      cases s with
      | zero => simp
      | succ s' => rw [Nat.add_sub_cancel]; push_cast; ring
    push_cast at hCast
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one, hss] at hCast
    exact hCast
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
  have hh1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have hden_ne : (h : ℝ) * ((h : ℝ) - 1) ≠ 0 := (mul_pos hh_pos hh1_pos).ne'
  rw [hSumNat]
  apply mul_left_cancel₀ hden_ne
  rw [hRealMul]
  field_simp [hh_pos.ne', hh1_pos.ne']
  ring

private lemma union_eq_univ_of_disjoint_cards {W : Type} [Fintype W] [DecidableEq W]
    {h : ℕ} (hN : Fintype.card W = 2 * h)
    {A₁ A₂ : Finset W} (hA₁ : A₁.card = h) (hA₂ : A₂.card = h) (hDisj : Disjoint A₁ A₂) :
    A₁ ∪ A₂ = Finset.univ := by
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  rw [Finset.card_union_of_disjoint hDisj, hA₁, hA₂, Finset.card_univ, hN]
  omega

private lemma edge_partition_of_two_pops {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {A₁ A₂ : Finset W}
    (hUnion : A₁ ∪ A₂ = Finset.univ) (hDisj : Disjoint A₁ A₂) :
    H.edgeFinset = edgesWithin H A₁ ∪ edgesWithin H A₂ ∪ edgesBetween H A₁ A₂ ∧
    Disjoint (edgesWithin H A₁) (edgesWithin H A₂) ∧
    Disjoint (edgesWithin H A₁ ∪ edgesWithin H A₂) (edgesBetween H A₁ A₂) := by
  have hUnionEq : H.edgeFinset = edgesWithin H A₁ ∪ edgesWithin H A₂ ∪ edgesBetween H A₁ A₂ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, edgesWithin, edgesBetween, Finset.mem_filter, Sym2.mem_iff]
    constructor
    · intro he
      have hu : u ∈ A₁ ∪ A₂ := hUnion ▸ Finset.mem_univ u
      have hv : v ∈ A₁ ∪ A₂ := hUnion ▸ Finset.mem_univ v
      rcases Finset.mem_union.1 hu with hu1 | hu2 <;> rcases Finset.mem_union.1 hv with hv1 | hv2
      · left; left; refine ⟨he, fun x hx => by rcases hx with rfl | rfl <;> assumption⟩
      · right; exact ⟨he, ⟨u, Or.inl rfl, hu1⟩, ⟨v, Or.inr rfl, hv2⟩⟩
      · right; exact ⟨he, ⟨v, Or.inr rfl, hv1⟩, ⟨u, Or.inl rfl, hu2⟩⟩
      · left; right; refine ⟨he, fun x hx => by rcases hx with rfl | rfl <;> assumption⟩
    · rintro ((⟨he, -⟩ | ⟨he, -⟩) | ⟨he, -⟩) <;> exact he
  have hD12 : Disjoint (edgesWithin H A₁) (edgesWithin H A₂) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ u v =>
    have hu1 := (Finset.mem_filter.1 he1).2 u (Sym2.mem_iff.2 (Or.inl rfl))
    have hu2 := (Finset.mem_filter.1 he2).2 u (Sym2.mem_iff.2 (Or.inl rfl))
    exact Finset.disjoint_left.1 hDisj hu1 hu2
  have hD12B : Disjoint (edgesWithin H A₁ ∪ edgesWithin H A₂) (edgesBetween H A₁ A₂) := by
    rw [Finset.disjoint_left]
    intro e he12 heB
    rcases (Finset.mem_filter.1 heB).2 with ⟨⟨u, hu_e, hu1⟩, ⟨v, hv_e, hv2⟩⟩
    rcases Finset.mem_union.1 he12 with he1 | he2
    · exact Finset.disjoint_left.1 hDisj ((Finset.mem_filter.1 he1).2 v hv_e) hv2
    · exact Finset.disjoint_left.1 hDisj hu1 ((Finset.mem_filter.1 he2).2 u hu_e)
  exact ⟨hUnionEq, hD12, hD12B⟩

private lemma edgesBetween_comm {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (A₁ A₂ : Finset W) :
    edgesBetween H A₁ A₂ = edgesBetween H A₂ A₁ := by
  ext e
  simp only [edgesBetween, Finset.mem_filter]
  tauto

private lemma sum_deg_subset_eq {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {A₁ A₂ : Finset W}
    (hUnion : A₁ ∪ A₂ = Finset.univ) (hDisj : Disjoint A₁ A₂) :
    ∑ v ∈ A₁, H.degree v = 2 * (edgesWithin H A₁).card + (edgesBetween H A₁ A₂).card := by
  have hDegSplit : ∀ v ∈ A₁,
      H.degree v = (A₁.filter (fun u => H.Adj v u)).card +
        (A₂.filter (fun u => H.Adj v u)).card := by
    intro v _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hD : Disjoint (A₁.filter (fun u => H.Adj v u)) (A₂.filter (fun u => H.Adj v u)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hDisj
    rw [← Finset.card_union_of_disjoint hD]
    congr 1
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter]
    have hu : u ∈ A₁ ∪ A₂ := hUnion ▸ Finset.mem_univ u
    rcases Finset.mem_union.1 hu with hu1 | hu2
    · constructor
      · intro h; exact Or.inl ⟨hu1, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · constructor
      · intro h; exact Or.inr ⟨hu2, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hSumSplit : ∑ v ∈ A₁, H.degree v =
      (∑ v ∈ A₁, (A₁.filter (fun u => H.Adj v u)).card) +
      (∑ v ∈ A₁, (A₂.filter (fun u => H.Adj v u)).card) := by
    calc ∑ v ∈ A₁, H.degree v
        = ∑ v ∈ A₁, ((A₁.filter (fun u => H.Adj v u)).card +
            (A₂.filter (fun u => H.Adj v u)).card) := Finset.sum_congr rfl hDegSplit
      _ = _ := Finset.sum_add_distrib
  let pairs11 := (A₁ ×ˢ A₁).filter (fun p => H.Adj p.1 p.2)
  have hPairs11 : ∑ v ∈ A₁, (A₁.filter (fun u => H.Adj v u)).card = pairs11.card := by
    calc ∑ v ∈ A₁, (A₁.filter (fun u => H.Adj v u)).card
        = ∑ v ∈ A₁, ∑ u ∈ A₁, (if H.Adj v u then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter]
      _ = ∑ p ∈ A₁ ×ˢ A₁, (if H.Adj p.1 p.2 then 1 else 0) :=
          (Finset.sum_product A₁ A₁ (fun p : W × W => if H.Adj p.1 p.2 then 1 else 0)).symm
      _ = pairs11.card := by dsimp only [pairs11]; rw [Finset.card_filter]
  have hFib11 : pairs11.card = 2 * (edgesWithin H A₁).card := by
    have hMaps : ∀ p ∈ pairs11, s(p.1, p.2) ∈ edgesWithin H A₁ := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpMem, hadj⟩
      rcases Finset.mem_product.1 hpMem with ⟨hp1, hp2⟩
      refine Finset.mem_filter.2 ⟨by simpa [SimpleGraph.mem_edgeFinset] using hadj, fun x hx => ?_⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
    have hSumFib := Finset.sum_fiberwise_of_maps_to (s := pairs11) (t := edgesWithin H A₁)
      (g := fun p : W × W => s(p.1, p.2)) (f := fun _ : W × W => 1) hMaps
    have hL : (∑ p ∈ pairs11, (1 : ℕ)) = pairs11.card := by simp
    rw [← hL, ← hSumFib]
    calc ∑ e ∈ edgesWithin H A₁, ∑ _p ∈ pairs11.filter (fun p => s(p.1, p.2) = e), 1
        = ∑ _e ∈ edgesWithin H A₁, 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          induction e using Sym2.ind with | _ u v =>
          rcases Finset.mem_filter.1 he with ⟨heG, huvA⟩
          have huv : H.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using heG
          have huA : u ∈ A₁ := huvA u (Sym2.mem_iff.2 (Or.inl rfl))
          have hvA : v ∈ A₁ := huvA v (Sym2.mem_iff.2 (Or.inr rfl))
          have hFilt : pairs11.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
            ext p
            rcases p with ⟨a, b⟩
            simp only [pairs11, Finset.mem_filter, Finset.mem_product,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
            constructor
            · rintro ⟨⟨_, -⟩, h⟩; exact h
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨⟨huA, hvA⟩, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨⟨⟨hvA, huA⟩, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
          have hne : ((u, v) : W × W) ≠ (v, u) := fun h => huv.ne (congrArg Prod.fst h)
          rw [hFilt]
          simp [Finset.card_pair hne]
      _ = 2 * (edgesWithin H A₁).card := by simp [mul_comm]
  let pairs12 := (A₁ ×ˢ A₂).filter (fun p => H.Adj p.1 p.2)
  have hPairs12 : ∑ v ∈ A₁, (A₂.filter (fun u => H.Adj v u)).card = pairs12.card := by
    calc ∑ v ∈ A₁, (A₂.filter (fun u => H.Adj v u)).card
        = ∑ v ∈ A₁, ∑ u ∈ A₂, (if H.Adj v u then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter]
      _ = ∑ p ∈ A₁ ×ˢ A₂, (if H.Adj p.1 p.2 then 1 else 0) :=
          (Finset.sum_product A₁ A₂ (fun p : W × W => if H.Adj p.1 p.2 then 1 else 0)).symm
      _ = pairs12.card := by dsimp only [pairs12]; rw [Finset.card_filter]
  have hBij12 : pairs12.card = (edgesBetween H A₁ A₂).card := by
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpMem, hadj⟩
      rcases Finset.mem_product.1 hpMem with ⟨hp1, hp2⟩
      exact Finset.mem_filter.2 ⟨by simpa [SimpleGraph.mem_edgeFinset] using hadj,
        ⟨p.1, Sym2.mem_iff.2 (Or.inl rfl), hp1⟩, ⟨p.2, Sym2.mem_iff.2 (Or.inr rfl), hp2⟩⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hEq
      have ha₁ : a₁ ∈ A₁ := (Finset.mem_product.1 (Finset.mem_filter.1 hp₁).1).1
      have hb₁ : b₁ ∈ A₂ := (Finset.mem_product.1 (Finset.mem_filter.1 hp₁).1).2
      have ha₂ : a₂ ∈ A₁ := (Finset.mem_product.1 (Finset.mem_filter.1 hp₂).1).1
      have hb₂ : b₂ ∈ A₂ := (Finset.mem_product.1 (Finset.mem_filter.1 hp₂).1).2
      dsimp only at hEq
      rcases Sym2.eq_iff.1 hEq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
      · rfl
      · exact absurd (h1 ▸ ha₁) (Finset.disjoint_left.1 hDisj.symm hb₂)
    · intro e he
      rcases Finset.mem_filter.1 he with ⟨heG, ⟨u, hu_e, hu1⟩, ⟨v, hv_e, hv2⟩⟩
      induction e using Sym2.ind with | _ x y =>
      have hxy : H.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using heG
      rcases Sym2.mem_iff.1 hu_e with rfl | rfl <;> rcases Sym2.mem_iff.1 hv_e with rfl | rfl
      · exact absurd hv2 (Finset.disjoint_left.1 hDisj hu1)
      · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu1, hv2⟩, hxy⟩, rfl⟩
      · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu1, hv2⟩, hxy.symm⟩,
          Sym2.eq_swap⟩
      · exact absurd hv2 (Finset.disjoint_left.1 hDisj hu1)
  rw [hSumSplit, hPairs11, hFib11, hPairs12, hBij12]

/-- Track B: balanced two-population cloning bound on `F (3 * h) 3` with exact finite-sample
within-population variance term. -/
theorem two_population_imbalance_bound {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hAdm : IsAdmissibleOn 2 H)
    {h s₁ s₂ : ℕ} (hh : 2 ≤ h) (hN : Fintype.card W = 2 * h)
    (A₁ A₂ : Finset W) (hA₁ : A₁.card = h) (hA₂ : A₂.card = h) (hDisj : Disjoint A₁ A₂)
    (hs_sum : s₁ + s₂ = h) :
    let m : ℕ := H.edgeFinset.card
    let p₁ : ℝ := (s₁ : ℝ) / (h : ℝ)
    let p₂ : ℝ := (s₂ : ℝ) / (h : ℝ)
    let D : ℝ := (∑ v ∈ A₁, (H.degree v : ℝ)) - (∑ v ∈ A₂, (H.degree v : ℝ))
    let eA₁ : ℕ := (edgesWithin H A₁).card
    let eA₂ : ℕ := (edgesWithin H A₂).card
    let eCross : ℕ := (edgesBetween H A₁ A₂).card
    (9 / 4 : ℝ) * (m : ℝ) + (3 / 2 : ℝ) * (p₁ - 1 / 2) * D +
        (p₁ - 1 / 2) ^ 2 * ((eA₁ : ℝ) + (eA₂ : ℝ) - (eCross : ℝ)) -
        (p₁ * (1 - p₁) * (eA₁ : ℝ) + p₂ * (1 - p₂) * (eA₂ : ℝ)) / ((h : ℝ) - 1) ≤
      (F (3 * h) 3 : ℝ) := by
  set m : ℕ := H.edgeFinset.card
  set p₁ : ℝ := (s₁ : ℝ) / (h : ℝ)
  set p₂ : ℝ := (s₂ : ℝ) / (h : ℝ)
  set D : ℝ := (∑ v ∈ A₁, (H.degree v : ℝ)) - (∑ v ∈ A₂, (H.degree v : ℝ))
  set eA₁ : ℕ := (edgesWithin H A₁).card
  set eA₂ : ℕ := (edgesWithin H A₂).card
  set eCross : ℕ := (edgesBetween H A₁ A₂).card
  have hs₁_le : s₁ ≤ h := by omega
  have hs₂_le : s₂ ≤ h := by omega
  have hUnion : A₁ ∪ A₂ = Finset.univ := union_eq_univ_of_disjoint_cards hN hA₁ hA₂ hDisj
  have hPart := edge_partition_of_two_pops H hUnion hDisj
  have hm_eq : m = eA₁ + eA₂ + eCross := by
    dsimp only [m, eA₁, eA₂, eCross]
    rw [hPart.1, Finset.card_union_of_disjoint hPart.2.2, Finset.card_union_of_disjoint hPart.2.1]
  have hDeg₁ : ∑ v ∈ A₁, H.degree v = 2 * eA₁ + eCross := sum_deg_subset_eq H hUnion hDisj
  have hDeg₂ : ∑ v ∈ A₂, H.degree v = 2 * eA₂ + eCross := by
    have h' := sum_deg_subset_eq H (by rw [Finset.union_comm, hUnion]) hDisj.symm
    rwa [edgesBetween_comm H A₂ A₁] at h'
  have hD_eq : D = 2 * ((eA₁ : ℝ) - (eA₂ : ℝ)) := by
    have h₁R : (∑ v ∈ A₁, (H.degree v : ℝ)) = 2 * (eA₁ : ℝ) + (eCross : ℝ) := by
      exact_mod_cast hDeg₁
    have h₂R : (∑ v ∈ A₂, (H.degree v : ℝ)) = 2 * (eA₂ : ℝ) + (eCross : ℝ) := by
      exact_mod_cast hDeg₂
    dsimp only [D]
    linarith
  let P₁ := A₁.powersetCard s₁
  let P₂ := A₂.powersetCard s₂
  have hP₁_card : P₁.card = Nat.choose h s₁ := by simp [P₁, Finset.card_powersetCard, hA₁]
  have hP₂_card : P₂.card = Nat.choose h s₂ := by simp [P₂, Finset.card_powersetCard, hA₂]
  have hClonePer := (uniform_subset_cloning_admissible_and_avg H hAdm
    (by omega : h ≤ Fintype.card W) (by omega : 2 ≤ Fintype.card W)).1
  have hUpper :
      ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, ((clonedGraph H (W₁ ∪ W₂)).edgeFinset.card : ℝ) ≤
        (Nat.choose h s₁ : ℝ) * (Nat.choose h s₂ : ℝ) * (F (3 * h) 3 : ℝ) := by
    calc ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, ((clonedGraph H (W₁ ∪ W₂)).edgeFinset.card : ℝ)
        ≤ ∑ _W₁ ∈ P₁, ∑ _W₂ ∈ P₂, (F (3 * h) 3 : ℝ) := by
          refine Finset.sum_le_sum fun W₁ hW₁ => Finset.sum_le_sum fun W₂ hW₂ => ?_
          rcases Finset.mem_powersetCard.1 hW₁ with ⟨hW₁_sub, hW₁_card⟩
          rcases Finset.mem_powersetCard.1 hW₂ with ⟨hW₂_sub, hW₂_card⟩
          have hDisjW : Disjoint W₁ W₂ := Disjoint.mono hW₁_sub hW₂_sub hDisj
          have hCardW : (W₁ ∪ W₂).card = h := by
            rw [Finset.card_union_of_disjoint hDisjW, hW₁_card, hW₂_card, hs_sum]
          have hPer := hClonePer (W₁ ∪ W₂) hCardW
          have hEquiv : W ⊕ {w : W // w ∈ W₁ ∪ W₂} ≃ Fin (3 * h) :=
            Fintype.equivFinOfCardEq (by rw [hPer.2.2.1, hN]; omega)
          exact_mod_cast card_le_F_of_emb hPer.2.1 hEquiv.toEmbedding
      _ = (Nat.choose h s₁ : ℝ) * (Nat.choose h s₂ : ℝ) * (F (3 * h) 3 : ℝ) := by
          simp [hP₁_card, hP₂_card, nsmul_eq_mul, mul_assoc]
  have hSwap :
      ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, ((clonedGraph H (W₁ ∪ W₂)).edgeFinset.card : ℝ) =
        ∑ e ∈ H.edgeFinset, ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, (cloneEdgeWeight (W₁ ∪ W₂) e : ℝ) := by
    calc ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, ((clonedGraph H (W₁ ∪ W₂)).edgeFinset.card : ℝ)
        = ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, ∑ e ∈ H.edgeFinset, (cloneEdgeWeight (W₁ ∪ W₂) e : ℝ) := by
          refine Finset.sum_congr rfl fun W₁ hW₁ => Finset.sum_congr rfl fun W₂ hW₂ => ?_
          rcases Finset.mem_powersetCard.1 hW₁ with ⟨hW₁_sub, hW₁_card⟩
          rcases Finset.mem_powersetCard.1 hW₂ with ⟨hW₂_sub, hW₂_card⟩
          have hCardW : (W₁ ∪ W₂).card = h := by
            rw [Finset.card_union_of_disjoint (Disjoint.mono hW₁_sub hW₂_sub hDisj),
              hW₁_card, hW₂_card, hs_sum]
          exact_mod_cast (hClonePer (W₁ ∪ W₂) hCardW).2.2.2
      _ = ∑ W₁ ∈ P₁, ∑ e ∈ H.edgeFinset, ∑ W₂ ∈ P₂, (cloneEdgeWeight (W₁ ∪ W₂) e : ℝ) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e ∈ H.edgeFinset, ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, (cloneEdgeWeight (W₁ ∪ W₂) e : ℝ) :=
          Finset.sum_comm
  let c₁₂ : ℝ := (Nat.choose h s₁ : ℝ) * (Nat.choose h s₂ : ℝ)
  have hEdge₁ : ∀ e ∈ edgesWithin H A₁,
      ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, (cloneEdgeWeight (W₁ ∪ W₂) e : ℝ) =
        c₁₂ * ((1 + p₁) ^ 2 - p₁ * (1 - p₁) / ((h : ℝ) - 1)) := by
    intro e he
    rcases Finset.mem_filter.1 he with ⟨heG, heA⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := (by simpa [SimpleGraph.mem_edgeFinset] using heG : H.Adj u v).ne
    have hu : u ∈ A₁ := heA u (Sym2.mem_iff.2 (Or.inl rfl))
    have hv : v ∈ A₁ := heA v (Sym2.mem_iff.2 (Or.inr rfl))
    have hIn : ∀ W₁ ∈ P₁, ∀ W₂ ∈ P₂,
        (cloneEdgeWeight (W₁ ∪ W₂) s(u, v) : ℝ) = (cloneEdgeWeight W₁ s(u, v) : ℝ) := by
      intro W₁ _ W₂ hW₂
      have hW₂_sub := (Finset.mem_powersetCard.1 hW₂).1
      have hu2 : u ∉ W₂ := fun h' => Finset.disjoint_left.1 hDisj hu (hW₂_sub h')
      have hv2 : v ∉ W₂ := fun h' => Finset.disjoint_left.1 hDisj hv (hW₂_sub h')
      change (((1 + if u ∈ W₁ ∪ W₂ then 1 else 0) * (1 + if v ∈ W₁ ∪ W₂ then 1 else 0) : ℕ) : ℝ) =
        (((1 + if u ∈ W₁ then 1 else 0) * (1 + if v ∈ W₁ then 1 else 0) : ℕ) : ℝ)
      simp [hu2, hv2]
    calc ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, (cloneEdgeWeight (W₁ ∪ W₂) s(u, v) : ℝ)
        = ∑ W₁ ∈ P₁, ∑ _W₂ ∈ P₂, (cloneEdgeWeight W₁ s(u, v) : ℝ) :=
          Finset.sum_congr rfl fun W₁ hW₁ => Finset.sum_congr rfl fun W₂ hW₂ => hIn W₁ hW₁ W₂ hW₂
      _ = (Nat.choose h s₂ : ℝ) * ∑ W₁ ∈ P₁, (cloneEdgeWeight W₁ s(u, v) : ℝ) := by
          simp [hP₂_card, Finset.mul_sum]
      _ = c₁₂ * ((1 + p₁) ^ 2 - p₁ * (1 - p₁) / ((h : ℝ) - 1)) := by
          rw [sum_powersetCard_cloneWeight_within_real A₁ hA₁ hh hu hv huv]
          dsimp only [c₁₂, p₁]
          ring
  have hEdge₂ : ∀ e ∈ edgesWithin H A₂,
      ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, (cloneEdgeWeight (W₁ ∪ W₂) e : ℝ) =
        c₁₂ * ((1 + p₂) ^ 2 - p₂ * (1 - p₂) / ((h : ℝ) - 1)) := by
    intro e he
    rcases Finset.mem_filter.1 he with ⟨heG, heA⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := (by simpa [SimpleGraph.mem_edgeFinset] using heG : H.Adj u v).ne
    have hu : u ∈ A₂ := heA u (Sym2.mem_iff.2 (Or.inl rfl))
    have hv : v ∈ A₂ := heA v (Sym2.mem_iff.2 (Or.inr rfl))
    have hIn : ∀ W₁ ∈ P₁, ∀ W₂ ∈ P₂,
        (cloneEdgeWeight (W₁ ∪ W₂) s(u, v) : ℝ) = (cloneEdgeWeight W₂ s(u, v) : ℝ) := by
      intro W₁ hW₁ W₂ _
      have hW₁_sub := (Finset.mem_powersetCard.1 hW₁).1
      have hu1 : u ∉ W₁ := fun h' => Finset.disjoint_left.1 hDisj.symm hu (hW₁_sub h')
      have hv1 : v ∉ W₁ := fun h' => Finset.disjoint_left.1 hDisj.symm hv (hW₁_sub h')
      change (((1 + if u ∈ W₁ ∪ W₂ then 1 else 0) * (1 + if v ∈ W₁ ∪ W₂ then 1 else 0) : ℕ) : ℝ) =
        (((1 + if u ∈ W₂ then 1 else 0) * (1 + if v ∈ W₂ then 1 else 0) : ℕ) : ℝ)
      simp [hu1, hv1]
    calc ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, (cloneEdgeWeight (W₁ ∪ W₂) s(u, v) : ℝ)
        = ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, (cloneEdgeWeight W₂ s(u, v) : ℝ) :=
          Finset.sum_congr rfl fun W₁ hW₁ => Finset.sum_congr rfl fun W₂ hW₂ => hIn W₁ hW₁ W₂ hW₂
      _ = (Nat.choose h s₁ : ℝ) * ∑ W₂ ∈ P₂, (cloneEdgeWeight W₂ s(u, v) : ℝ) := by
          simp [hP₁_card, nsmul_eq_mul]
      _ = c₁₂ * ((1 + p₂) ^ 2 - p₂ * (1 - p₂) / ((h : ℝ) - 1)) := by
          rw [sum_powersetCard_cloneWeight_within_real A₂ hA₂ hh hu hv huv]
          dsimp only [c₁₂, p₂]
          ring
  have hEdgeCross : ∀ e ∈ edgesBetween H A₁ A₂,
      ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, (cloneEdgeWeight (W₁ ∪ W₂) e : ℝ) =
        c₁₂ * ((1 + p₁) * (1 + p₂)) := by
    intro e he
    rcases Finset.mem_filter.1 he with ⟨-, ⟨u, hu_e, hu1⟩, ⟨v, hv_e, hv2⟩⟩
    induction e using Sym2.ind with | _ x y =>
    have hAux : ∀ {a b : W}, a ∈ A₁ → b ∈ A₂ → s(x, y) = s(a, b) →
        ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, (cloneEdgeWeight (W₁ ∪ W₂) s(x, y) : ℝ) =
          c₁₂ * ((1 + p₁) * (1 + p₂)) := by
      intro a b ha1 hb2 hab
      rw [hab]
      have hProd : ∀ W₁ ∈ P₁, ∀ W₂ ∈ P₂,
          (cloneEdgeWeight (W₁ ∪ W₂) s(a, b) : ℝ) =
            (1 + if a ∈ W₁ then (1 : ℝ) else 0) * (1 + if b ∈ W₂ then (1 : ℝ) else 0) := by
        intro W₁ hW₁ W₂ hW₂
        have ha2 : a ∉ W₂ := fun h' => Finset.disjoint_left.1 hDisj ha1 ((Finset.mem_powersetCard.1 hW₂).1 h')
        have hb1 : b ∉ W₁ := fun h' => Finset.disjoint_left.1 hDisj.symm hb2 ((Finset.mem_powersetCard.1 hW₁).1 h')
        change (((1 + if a ∈ W₁ ∪ W₂ then 1 else 0) * (1 + if b ∈ W₁ ∪ W₂ then 1 else 0) : ℕ) : ℝ) = _
        simp only [Finset.mem_union, ha2, hb1, or_false, false_or]
        push_cast
        rfl
      calc ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, (cloneEdgeWeight (W₁ ∪ W₂) s(a, b) : ℝ)
          = ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂,
              (1 + if a ∈ W₁ then (1 : ℝ) else 0) * (1 + if b ∈ W₂ then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun W₁ hW₁ => Finset.sum_congr rfl fun W₂ hW₂ => hProd W₁ hW₁ W₂ hW₂
        _ = (∑ W₁ ∈ P₁, (1 + if a ∈ W₁ then (1 : ℝ) else 0)) *
              (∑ W₂ ∈ P₂, (1 + if b ∈ W₂ then (1 : ℝ) else 0)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun W₁ _ => ?_
            rw [Finset.mul_sum]
        _ = c₁₂ * ((1 + p₁) * (1 + p₂)) := by
            rw [sum_powersetCard_one_plus_real A₁ hA₁ (by omega) ha1,
              sum_powersetCard_one_plus_real A₂ hA₂ (by omega) hb2]
            dsimp only [c₁₂, p₁, p₂]
            ring
    rcases Sym2.mem_iff.1 hu_e with rfl | rfl <;> rcases Sym2.mem_iff.1 hv_e with rfl | rfl
    · exact absurd hv2 (Finset.disjoint_left.1 hDisj hu1)
    · exact hAux hu1 hv2 rfl
    · exact hAux hu1 hv2 Sym2.eq_swap
    · exact absurd hv2 (Finset.disjoint_left.1 hDisj hu1)
  have hRHS_eq :
      ∑ e ∈ H.edgeFinset, ∑ W₁ ∈ P₁, ∑ W₂ ∈ P₂, (cloneEdgeWeight (W₁ ∪ W₂) e : ℝ) =
        c₁₂ * ((9 / 4 : ℝ) * (m : ℝ) + (3 / 2 : ℝ) * (p₁ - 1 / 2) * D +
          (p₁ - 1 / 2) ^ 2 * ((eA₁ : ℝ) + (eA₂ : ℝ) - (eCross : ℝ)) -
          (p₁ * (1 - p₁) * (eA₁ : ℝ) + p₂ * (1 - p₂) * (eA₂ : ℝ)) / ((h : ℝ) - 1)) := by
    rw [hPart.1, Finset.sum_union hPart.2.2, Finset.sum_union hPart.2.1]
    rw [Finset.sum_congr rfl hEdge₁, Finset.sum_congr rfl hEdge₂, Finset.sum_congr rfl hEdgeCross]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hp_sum : p₁ + p₂ = 1 := by
      have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
      have hs_cast : (s₁ : ℝ) + (s₂ : ℝ) = (h : ℝ) := by exact_mod_cast hs_sum
      dsimp only [p₁, p₂]
      field_simp [hh_pos.ne']
      exact hs_cast
    have hm_cast : (m : ℝ) = (eA₁ : ℝ) + (eA₂ : ℝ) + (eCross : ℝ) := by exact_mod_cast hm_eq
    have hp₂ : p₂ = 1 - p₁ := by linarith
    rw [hp₂, hD_eq, hm_cast]
    ring
  have hc₁₂_pos : (0 : ℝ) < c₁₂ := by
    have h₁ : 0 < Nat.choose h s₁ := Nat.choose_pos hs₁_le
    have h₂ : 0 < Nat.choose h s₂ := Nat.choose_pos hs₂_le
    exact mul_pos (Nat.cast_pos.2 h₁) (Nat.cast_pos.2 h₂)
  rw [hSwap, hRHS_eq] at hUpper
  exact le_of_mul_le_mul_left hUpper hc₁₂_pos

private lemma five_sixteenths_algebra {h m eA₁ eA₂ eCross D p₁ p₂ η : ℝ}
    (hh : 2 ≤ h) (hm_pos : 0 < m)
    (he₁ : 0 ≤ eA₁) (he₂ : 0 ≤ eA₂) (heCross : 0 ≤ eCross)
    (hm_eq : m = eA₁ + eA₂ + eCross) (hp₂_eq : p₂ = 1 - p₁)
    (hEta_eq : p₁ - 1 / 2 = D / (4 * m) + η)
    (hEtaD : 0 ≤ η * D)
    (hEta_sq : η ^ 2 ≤ 1 / h ^ 2) :
    (9 / 4 : ℝ) * m + (5 / 16 : ℝ) * D ^ 2 / m - (3 / 4 : ℝ) * m / (h - 1) ≤
      (9 / 4 : ℝ) * m + (3 / 2 : ℝ) * (p₁ - 1 / 2) * D +
        (p₁ - 1 / 2) ^ 2 * (eA₁ + eA₂ - eCross) -
        (p₁ * (1 - p₁) * eA₁ + p₂ * (1 - p₂) * eA₂) / (h - 1) := by
  have hh_pos : 0 < h := by linarith
  have hh1_pos : 0 < h - 1 := by linarith
  have hDiff_ge : -m ≤ eA₁ + eA₂ - eCross := by linarith
  have hQuad1 : -((p₁ - 1 / 2) ^ 2 * m) ≤ (p₁ - 1 / 2) ^ 2 * (eA₁ + eA₂ - eCross) := by
    nlinarith [sq_nonneg (p₁ - 1 / 2)]
  have hQuadId : (3 / 2 : ℝ) * (p₁ - 1 / 2) * D - (p₁ - 1 / 2) ^ 2 * m =
      (5 / 16 : ℝ) * D ^ 2 / m + η * D - η ^ 2 * m := by
    rw [hEta_eq]
    field_simp [hm_pos.ne']
    ring
  have hEta_inv : 1 / h ^ 2 ≤ 1 / (2 * (h - 1)) := by
    rw [div_le_div_iff₀ (pow_pos hh_pos 2) (by linarith)]
    nlinarith [sq_nonneg (h - 1)]
  have hEta_sq_m : η ^ 2 * m ≤ (1 / 2 : ℝ) * m / (h - 1) := by
    calc η ^ 2 * m
        ≤ (1 / h ^ 2) * m := mul_le_mul_of_nonneg_right hEta_sq hm_pos.le
      _ ≤ (1 / (2 * (h - 1))) * m := mul_le_mul_of_nonneg_right hEta_inv hm_pos.le
      _ = (1 / 2 : ℝ) * m / (h - 1) := by field_simp [hh1_pos.ne']
  have hp₁_var : p₁ * (1 - p₁) ≤ 1 / 4 := by nlinarith [sq_nonneg (p₁ - 1 / 2)]
  have hp₂_var : p₂ * (1 - p₂) ≤ 1 / 4 := by rw [hp₂_eq]; linarith
  have hVar : (p₁ * (1 - p₁) * eA₁ + p₂ * (1 - p₂) * eA₂) / (h - 1) ≤ (1 / 4 : ℝ) * m / (h - 1) := by
    have hNum : p₁ * (1 - p₁) * eA₁ + p₂ * (1 - p₂) * eA₂ ≤ (1 / 4 : ℝ) * m := by
      calc p₁ * (1 - p₁) * eA₁ + p₂ * (1 - p₂) * eA₂
          ≤ (1 / 4 : ℝ) * eA₁ + (1 / 4 : ℝ) * eA₂ := by nlinarith
        _ = (1 / 4 : ℝ) * (eA₁ + eA₂) := by ring
        _ ≤ (1 / 4 : ℝ) * m := by linarith
    calc (p₁ * (1 - p₁) * eA₁ + p₂ * (1 - p₂) * eA₂) / (h - 1)
        ≤ ((1 / 4 : ℝ) * m) / (h - 1) := div_le_div_of_nonneg_right hNum hh1_pos.le
      _ = (1 / 4 : ℝ) * m / (h - 1) := by ring
  have hErrSum : (1 / 2 : ℝ) * m / (h - 1) + (1 / 4 : ℝ) * m / (h - 1) = (3 / 4 : ℝ) * m / (h - 1) := by
    ring
  linarith

/-- Track B explicit `5/16` degree-imbalance amplification bound with explicit finite-sample
constant `C = 3 / 4`. -/
theorem two_population_five_sixteenths_bound {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hAdm : IsAdmissibleOn 2 H)
    {h : ℕ} (hh : 2 ≤ h) (hN : Fintype.card W = 2 * h)
    (hm_pos : 0 < H.edgeFinset.card)
    (A₁ A₂ : Finset W) (hA₁ : A₁.card = h) (hA₂ : A₂.card = h) (hDisj : Disjoint A₁ A₂) :
    let m : ℕ := H.edgeFinset.card
    let D : ℝ := (∑ v ∈ A₁, (H.degree v : ℝ)) - (∑ v ∈ A₂, (H.degree v : ℝ))
    (9 / 4 : ℝ) * (m : ℝ) + (5 / 16 : ℝ) * D ^ 2 / (m : ℝ) -
        (3 / 4 : ℝ) * (m : ℝ) / ((h : ℝ) - 1) ≤
      (F (3 * h) 3 : ℝ) := by
  set m : ℕ := H.edgeFinset.card
  set D : ℝ := (∑ v ∈ A₁, (H.degree v : ℝ)) - (∑ v ∈ A₂, (H.degree v : ℝ))
  set eA₁ : ℕ := (edgesWithin H A₁).card
  set eA₂ : ℕ := (edgesWithin H A₂).card
  set eCross : ℕ := (edgesBetween H A₁ A₂).card
  have hUnion : A₁ ∪ A₂ = Finset.univ := union_eq_univ_of_disjoint_cards hN hA₁ hA₂ hDisj
  have hPart := edge_partition_of_two_pops H hUnion hDisj
  have hm_eq : m = eA₁ + eA₂ + eCross := by
    dsimp only [m, eA₁, eA₂, eCross]
    rw [hPart.1, Finset.card_union_of_disjoint hPart.2.2, Finset.card_union_of_disjoint hPart.2.1]
  have hDeg₁ : ∑ v ∈ A₁, H.degree v = 2 * eA₁ + eCross := sum_deg_subset_eq H hUnion hDisj
  have hDeg₂ : ∑ v ∈ A₂, H.degree v = 2 * eA₂ + eCross := by
    have h' := sum_deg_subset_eq H (by rw [Finset.union_comm, hUnion]) hDisj.symm
    rwa [edgesBetween_comm H A₂ A₁] at h'
  have hD_eq : D = 2 * ((eA₁ : ℝ) - (eA₂ : ℝ)) := by
    have h₁R : (∑ v ∈ A₁, (H.degree v : ℝ)) = 2 * (eA₁ : ℝ) + (eCross : ℝ) := by
      exact_mod_cast hDeg₁
    have h₂R : (∑ v ∈ A₂, (H.degree v : ℝ)) = 2 * (eA₂ : ℝ) + (eCross : ℝ) := by
      exact_mod_cast hDeg₂
    dsimp only [D]
    linarith
  have hm_pos_R : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have hm_cast : (m : ℝ) = (eA₁ : ℝ) + (eA₂ : ℝ) + (eCross : ℝ) := by exact_mod_cast hm_eq
  have hD_abs : -2 * (m : ℝ) ≤ D ∧ D ≤ 2 * (m : ℝ) := by
    have h1 : (0 : ℝ) ≤ (eA₁ : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (eA₂ : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (eCross : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  have hh_pos_R : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
  let t : ℝ := (h : ℝ) * (1 / 2 + D / (4 * (m : ℝ)))
  have ht_bounds : 0 ≤ t ∧ t ≤ (h : ℝ) := by
    have hq_bounds : -(1 / 2 : ℝ) ≤ D / (4 * (m : ℝ)) ∧ D / (4 * (m : ℝ)) ≤ 1 / 2 := by
      constructor
      · rw [le_div_iff₀ (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; linarith
    constructor
    · exact mul_nonneg hh_pos_R.le (by linarith)
    · calc t = (h : ℝ) * (1 / 2 + D / (4 * (m : ℝ))) := rfl
        _ ≤ (h : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) hh_pos_R.le
        _ = (h : ℝ) := mul_one _
  let s₁ : ℕ := if 0 ≤ D then Nat.ceil t else Nat.floor t
  let s₂ : ℕ := h - s₁
  have hs₁_le_h : s₁ ≤ h := by
    by_cases hD : 0 ≤ D
    · simp only [s₁, if_pos hD]
      exact Nat.ceil_le.2 (by exact_mod_cast ht_bounds.2)
    · simp only [s₁, if_neg hD]
      have hfl : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht_bounds.1
      exact_mod_cast (hfl.trans ht_bounds.2)
  have hs_sum : s₁ + s₂ = h := by omega
  have hImb := two_population_imbalance_bound H hAdm hh hN A₁ A₂ hA₁ hA₂ hDisj hs_sum
  dsimp only at hImb
  set p₁ : ℝ := (s₁ : ℝ) / (h : ℝ)
  set p₂ : ℝ := (s₂ : ℝ) / (h : ℝ)
  let η : ℝ := ((s₁ : ℝ) - t) / (h : ℝ)
  have hEta_eq : p₁ - 1 / 2 = D / (4 * (m : ℝ)) + η := by
    dsimp only [p₁, η, t]
    field_simp [hh_pos_R.ne', hm_pos_R.ne']
    ring
  have hEta_props : 0 ≤ η * D ∧ η ^ 2 ≤ 1 / (h : ℝ) ^ 2 := by
    by_cases hD : 0 ≤ D
    · have hs₁_eq : s₁ = Nat.ceil t := if_pos hD
      have hL : t ≤ (s₁ : ℝ) := hs₁_eq ▸ Nat.le_ceil t
      have hU : (s₁ : ℝ) < t + 1 := hs₁_eq ▸ Nat.ceil_lt_add_one ht_bounds.1
      have hEta_nonneg : 0 ≤ η := div_nonneg (by linarith) hh_pos_R.le
      have hEta_le : η ≤ 1 / (h : ℝ) := div_le_div_of_nonneg_right (by linarith) hh_pos_R.le
      refine ⟨mul_nonneg hEta_nonneg hD, ?_⟩
      calc η ^ 2 ≤ (1 / (h : ℝ)) ^ 2 := sq_le_sq' (by linarith [div_pos one_pos hh_pos_R]) hEta_le
        _ = 1 / (h : ℝ) ^ 2 := by ring
    · have hs₁_eq : s₁ = Nat.floor t := if_neg hD
      have hU : (s₁ : ℝ) ≤ t := hs₁_eq ▸ Nat.floor_le ht_bounds.1
      have hL : t < (s₁ : ℝ) + 1 := hs₁_eq ▸ Nat.lt_floor_add_one t
      have hD_neg : D ≤ 0 := le_of_not_ge hD
      have hEta_nonpos : η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh_pos_R.le
      have hEta_ge : -(1 / (h : ℝ)) ≤ η := by
        dsimp only [η]
        rw [show -(1 / (h : ℝ)) = (-1 : ℝ) / (h : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hh_pos_R.le
      refine ⟨mul_nonneg_of_nonpos_of_nonpos hEta_nonpos hD_neg, ?_⟩
      calc η ^ 2 ≤ (1 / (h : ℝ)) ^ 2 := sq_le_sq' hEta_ge (by linarith [div_pos one_pos hh_pos_R])
        _ = 1 / (h : ℝ) ^ 2 := by ring
  have hp₂_eq : p₂ = 1 - p₁ := by
    have hs_cast : (s₁ : ℝ) + (s₂ : ℝ) = (h : ℝ) := by exact_mod_cast hs_sum
    dsimp only [p₁, p₂]
    field_simp [hh_pos_R.ne']
    linarith
  have hAlg := five_sixteenths_algebra (by exact_mod_cast hh : (2 : ℝ) ≤ (h : ℝ)) hm_pos_R
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hm_cast
    hp₂_eq hEta_eq hEta_props.1 hEta_props.2
  exact hAlg.trans hImb

end TwoPopulationImbalance

section FactorTwoUpperBound

open Classical

private lemma card_triangle_edges_fin {n : ℕ} (H : SimpleGraph (Fin n))
    {t : Finset (Fin n)} (ht : t ∈ H.cliqueFinset 3) :
    (H.edgeFinset.filter (fun e => e ∈ t.sym2)).card = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
    SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
  have hset : H.edgeFinset.filter (fun e => e ∈ ({a, b, c} : Finset (Fin n)).sym2) =
      {s(a, b), s(a, c), s(b, c)} := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Finset.mem_sym2_iff, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxy, hsub⟩
      have hne : x ≠ y := hxy.ne
      rcases hsub x (Or.inl rfl) with rfl | rfl | rfl <;>
        rcases hsub y (Or.inr rfl) with rfl | rfl | rfl
      all_goals try exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr Sym2.eq_swap)
    · rintro (h | h | h) <;> rw [Sym2.eq_iff] at h <;>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hab, fun z hz => by rcases hz with rfl | rfl <;> simp⟩
      · exact ⟨hab.symm, fun z hz => by rcases hz with rfl | rfl <;> simp⟩
      · exact ⟨hac, fun z hz => by rcases hz with rfl | rfl <;> simp⟩
      · exact ⟨hac.symm, fun z hz => by rcases hz with rfl | rfl <;> simp⟩
      · exact ⟨hbc, fun z hz => by rcases hz with rfl | rfl <;> simp⟩
      · exact ⟨hbc.symm, fun z hz => by rcases hz with rfl | rfl <;> simp⟩
  rw [hset]
  refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
    simp [hab.ne, hac.ne, hbc.ne]

private def triConflict {n : ℕ} (H : SimpleGraph (Fin n)) (t₁ t₂ : Finset (Fin n)) : Prop :=
  t₁ ≠ t₂ ∧ ∃ e ∈ H.edgeFinset, e ∈ t₁.sym2 ∧ e ∈ t₂.sym2

private lemma triConflict_comm {n : ℕ} {H : SimpleGraph (Fin n)} {t₁ t₂ : Finset (Fin n)} :
    triConflict H t₁ t₂ ↔ triConflict H t₂ t₁ := by
  constructor <;> rintro ⟨hne, e, he, h1, h2⟩ <;> exact ⟨hne.symm, e, he, h2, h1⟩

private lemma eq_of_two_edges_mem_sym2 {n : ℕ} {H : SimpleGraph (Fin n)}
    {t₁ t₂ : Finset (Fin n)} (ht₁ : t₁.card = 3) (ht₂ : t₂.card = 3)
    {e₁ e₂ : Sym2 (Fin n)} (hne : e₁ ≠ e₂)
    (he₁H : e₁ ∈ H.edgeFinset) (he₂H : e₂ ∈ H.edgeFinset)
    (he₁₁ : e₁ ∈ t₁.sym2) (he₁₂ : e₂ ∈ t₁.sym2)
    (he₂₁ : e₁ ∈ t₂.sym2) (he₂₂ : e₂ ∈ t₂.sym2) : t₁ = t₂ := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  have hab : a ≠ b := (by simpa [SimpleGraph.mem_edgeFinset] using he₁H : H.Adj a b).ne
  have hcd : c ≠ d := (by simpa [SimpleGraph.mem_edgeFinset] using he₂H : H.Adj c d).ne
  have ha₁ : a ∈ t₁ := (Finset.mem_sym2_iff.1 he₁₁) a (by simp)
  have hb₁ : b ∈ t₁ := (Finset.mem_sym2_iff.1 he₁₁) b (by simp)
  have hc₁ : c ∈ t₁ := (Finset.mem_sym2_iff.1 he₁₂) c (by simp)
  have hd₁ : d ∈ t₁ := (Finset.mem_sym2_iff.1 he₁₂) d (by simp)
  have ha₂ : a ∈ t₂ := (Finset.mem_sym2_iff.1 he₂₁) a (by simp)
  have hb₂ : b ∈ t₂ := (Finset.mem_sym2_iff.1 he₂₁) b (by simp)
  have hc₂ : c ∈ t₂ := (Finset.mem_sym2_iff.1 he₂₂) c (by simp)
  have hd₂ : d ∈ t₂ := (Finset.mem_sym2_iff.1 he₂₂) d (by simp)
  have hNotEq : ({a, b} : Finset (Fin n)) ≠ {c, d} := by
    intro heq
    apply hne
    have hc_ab : c ∈ ({a, b} : Finset (Fin n)) := by rw [heq]; simp
    have hd_ab : d ∈ ({a, b} : Finset (Fin n)) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc_ab hd_ab
    rcases hc_ab with rfl | rfl <;> rcases hd_ab with rfl | rfl
    · exact absurd rfl hcd
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hcd
  have hUnionCard : ({a, b, c, d} : Finset (Fin n)).card = 3 := by
    have hsub : ({a, b, c, d} : Finset (Fin n)) ⊆ t₁ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [ht₁] at hle
    have h2_lt : 2 < ({a, b, c, d} : Finset (Fin n)).card := by
      by_contra hnot
      have hc2 : ({a, b, c, d} : Finset (Fin n)).card ≤ 2 := by omega
      have heq1 : ({a, b} : Finset (Fin n)) = {a, b, c, d} :=
        Finset.eq_of_subset_of_card_le
          (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
          (by rw [Finset.card_pair hab]; omega)
      have heq2 : ({c, d} : Finset (Fin n)) = {a, b, c, d} :=
        Finset.eq_of_subset_of_card_le
          (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
          (by rw [Finset.card_pair hcd]; omega)
      exact hNotEq (heq1.trans heq2.symm)
    omega
  have ht_eq1 : ({a, b, c, d} : Finset (Fin n)) = t₁ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hUnionCard, ht₁])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have ht_eq2 : ({a, b, c, d} : Finset (Fin n)) = t₂ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hUnionCard, ht₂])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  exact ht_eq1.symm.trans ht_eq2

private noncomputable def confDeg {n : ℕ} (H : SimpleGraph (Fin n)) (t : Finset (Fin n)) : ℕ :=
  ((H.cliqueFinset 3).filter (triConflict H t)).card

private lemma confDeg_eq_sum_and_le_three {n : ℕ} (H : SimpleGraph (Fin n)) (hAdm : Admissible H 3)
    {t : Finset (Fin n)} (ht : t ∈ H.cliqueFinset 3) :
    confDeg H t =
      ∑ e ∈ H.edgeFinset.filter (fun e => e ∈ t.sym2), ((trianglesContaining H e).card - 1) ∧
    confDeg H t ≤ 3 := by
  let T := H.cliqueFinset 3
  let E_t := H.edgeFinset.filter (fun e => e ∈ t.sym2)
  let other : Sym2 (Fin n) → Finset (Finset (Fin n)) := fun e => (trianglesContaining H e).erase t
  have hBi : T.filter (triConflict H t) = E_t.biUnion other := by
    ext t'
    simp only [T, E_t, other, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase,
      trianglesContaining, triConflict]
    constructor
    · rintro ⟨ht', hne, e, he, het, het'⟩
      exact ⟨e, ⟨he, het⟩, hne.symm, ht', het'⟩
    · rintro ⟨e, ⟨he, het⟩, hne, ht', het'⟩
      exact ⟨ht', hne.symm, e, he, het, het'⟩
  have hDisj : (E_t : Set (Sym2 (Fin n))).PairwiseDisjoint other := by
    intro e₁ he₁ e₂ he₂ hne
    show Disjoint (other e₁) (other e₂)
    rw [Finset.disjoint_left]
    intro t' ht'1 ht'2
    have he₁' := Finset.mem_filter.1 (Finset.mem_coe.1 he₁)
    have he₂' := Finset.mem_filter.1 (Finset.mem_coe.1 he₂)
    have ht'_sub₁ := (Finset.mem_filter.1 (Finset.mem_erase.1 ht'1).2).2
    have ht'_sub₂ := (Finset.mem_filter.1 (Finset.mem_erase.1 ht'2).2).2
    have ht'_clq := SimpleGraph.mem_cliqueFinset_iff.1 (Finset.mem_filter.1 (Finset.mem_erase.1 ht'1).2).1
    have ht_clq := SimpleGraph.mem_cliqueFinset_iff.1 ht
    have heq := eq_of_two_edges_mem_sym2 ht_clq.2 ht'_clq.2 hne
      he₁'.1 he₂'.1 he₁'.2 he₂'.2 ht'_sub₁ ht'_sub₂
    exact (Finset.mem_erase.1 ht'1).1 heq.symm
  have hOtherCard : ∀ e ∈ E_t, (other e).card = (trianglesContaining H e).card - 1 := by
    intro e he
    have ht_mem : t ∈ trianglesContaining H e :=
      Finset.mem_filter.2 ⟨ht, (Finset.mem_filter.1 he).2⟩
    exact Finset.card_erase_of_mem ht_mem
  have hEq : confDeg H t = ∑ e ∈ E_t, ((trianglesContaining H e).card - 1) := by
    dsimp only [confDeg]
    rw [hBi, Finset.card_biUnion hDisj]
    exact Finset.sum_congr rfl hOtherCard
  have hLe : confDeg H t ≤ 3 := by
    rw [hEq]
    calc ∑ e ∈ E_t, ((trianglesContaining H e).card - 1)
        ≤ ∑ _e ∈ E_t, 1 := by
          refine Finset.sum_le_sum fun e he => ?_
          have hle := hAdm.2 e (Finset.mem_filter.1 he).1
          omega
      _ = E_t.card := by simp
      _ = 3 := card_triangle_edges_fin H ht
  exact ⟨hEq, hLe⟩

private lemma sum_six_sub_confDeg {n : ℕ} (H : SimpleGraph (Fin n)) (hAdm : Admissible H 3) :
    ∑ t ∈ H.cliqueFinset 3, (6 - confDeg H t) = 2 * H.edgeFinset.card := by
  let T := H.cliqueFinset 3
  have hPoint : ∀ t ∈ T,
      6 - confDeg H t =
        ∑ e ∈ H.edgeFinset.filter (fun e => e ∈ t.sym2), (3 - (trianglesContaining H e).card) := by
    intro t ht
    obtain ⟨hD1, hD2⟩ := confDeg_eq_sum_and_le_three H hAdm ht
    have hEcard := card_triangle_edges_fin H ht
    let E_t := H.edgeFinset.filter (fun e => e ∈ t.sym2)
    have h2 : ∑ _e ∈ E_t, (2 : ℕ) = 6 := by
      rw [Finset.sum_const, smul_eq_mul, hEcard]
    have hSplit :
        (∑ e ∈ E_t, (3 - (trianglesContaining H e).card)) +
          (∑ e ∈ E_t, ((trianglesContaining H e).card - 1)) = ∑ _e ∈ E_t, 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      have hge : 1 ≤ (trianglesContaining H e).card :=
        Finset.card_pos.2 (hAdm.1 e (Finset.mem_filter.1 he).1)
      have hle : (trianglesContaining H e).card ≤ 2 := hAdm.2 e (Finset.mem_filter.1 he).1
      omega
    have hD1' : ∑ e ∈ E_t, ((trianglesContaining H e).card - 1) = confDeg H t := hD1.symm
    rw [hD1', h2] at hSplit
    change 6 - confDeg H t = ∑ e ∈ E_t, (3 - (trianglesContaining H e).card)
    omega
  calc ∑ t ∈ T, (6 - confDeg H t)
      = ∑ t ∈ T, ∑ e ∈ H.edgeFinset.filter (fun e => e ∈ t.sym2),
          (3 - (trianglesContaining H e).card) := Finset.sum_congr rfl hPoint
    _ = ∑ t ∈ T, ∑ e ∈ H.edgeFinset,
          (if e ∈ t.sym2 then 3 - (trianglesContaining H e).card else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_filter]
    _ = ∑ e ∈ H.edgeFinset, ∑ t ∈ T,
          (if e ∈ t.sym2 then 3 - (trianglesContaining H e).card else 0) :=
        Finset.sum_comm
    _ = ∑ e ∈ H.edgeFinset,
          (trianglesContaining H e).card * (3 - (trianglesContaining H e).card) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl
    _ = ∑ _e ∈ H.edgeFinset, 2 := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hge : 1 ≤ (trianglesContaining H e).card := Finset.card_pos.2 (hAdm.1 e he)
        have hle : (trianglesContaining H e).card ≤ 2 := hAdm.2 e he
        rcases (by omega : (trianglesContaining H e).card = 1 ∨
            (trianglesContaining H e).card = 2) with h | h <;> simp [h]
    _ = 2 * H.edgeFinset.card := by simp [mul_comm]

private noncomputable def greedyStep {n : ℕ} (H : SimpleGraph (Fin n))
    (S : Finset (Finset (Fin n))) (t : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  if (∀ s ∈ S, ¬ triConflict H t s) ∧
      (∀ w ∈ H.cliqueFinset 3, triConflict H t w → confDeg H w = 3 →
        (S.filter (triConflict H w)).card < 2)
  then insert t S else S

private lemma exists_greedy_indep_set {n : ℕ} (H : SimpleGraph (Fin n)) (hAdm : Admissible H 3) :
    let T := H.cliqueFinset 3
    ∃ S : Finset (Finset (Fin n)),
      S ⊆ T ∧
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, ¬ triConflict H s₁ s₂) ∧
      (∀ w ∈ T, confDeg H w = 3 → (S.filter (triConflict H w)).card ≤ 2) ∧
      (∀ v ∈ T \ S,
        (∃ s ∈ S, triConflict H v s ∧ confDeg H s ≤ confDeg H v) ∨
        (∃ w ∈ T, triConflict H v w ∧ confDeg H w = 3 ∧
          (S.filter (triConflict H w)).card = 2 ∧
          ∀ s ∈ S.filter (triConflict H w), confDeg H s ≤ confDeg H v)) := by
  let T := H.cliqueFinset 3
  let B0 := (T.filter (fun t => confDeg H t = 0)).toList
  let B1 := (T.filter (fun t => confDeg H t = 1)).toList
  let B2 := (T.filter (fun t => confDeg H t = 2)).toList
  let B3 := (T.filter (fun t => confDeg H t = 3)).toList
  let L : List (Finset (Fin n)) := B0 ++ B1 ++ B2 ++ B3
  have hMemL : ∀ t, t ∈ L ↔ t ∈ T := by
    intro t
    simp only [L, B0, B1, B2, B3, List.mem_append, Finset.mem_toList, Finset.mem_filter]
    constructor
    · rintro (((⟨ht, -⟩ | ⟨ht, -⟩) | ⟨ht, -⟩) | ⟨ht, -⟩) <;> exact ht
    · intro ht
      have hle := (confDeg_eq_sum_and_le_three H hAdm ht).2
      rcases (by omega : confDeg H t = 0 ∨ confDeg H t = 1 ∨
          confDeg H t = 2 ∨ confDeg H t = 3) with h0 | h1 | h2 | h3
      · exact Or.inl (Or.inl (Or.inl ⟨ht, h0⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨ht, h1⟩))
      · exact Or.inl (Or.inr ⟨ht, h2⟩)
      · exact Or.inr ⟨ht, h3⟩
  have hPair_bucket : ∀ (k : ℕ) (l : List (Finset (Fin n))),
      (∀ x ∈ l, confDeg H x = k) → l.Pairwise (fun a b => confDeg H a ≤ confDeg H b) := by
    intro k l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih fun y hy => hl y (by simp [hy])⟩
      rw [hl x (by simp), hl y (by simp [hy])]
  have hPair : L.Pairwise (fun a b => confDeg H a ≤ confDeg H b) := by
    have h01 : (B0 ++ B1).Pairwise (fun a b => confDeg H a ≤ confDeg H b) := by
      rw [List.pairwise_append]
      refine ⟨hPair_bucket 0 B0 fun x hx => (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2,
        hPair_bucket 1 B1 fun x hx => (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2, ?_⟩
      intro a ha b hb
      have hda := (Finset.mem_filter.1 (Finset.mem_toList.1 ha)).2
      have hdb := (Finset.mem_filter.1 (Finset.mem_toList.1 hb)).2
      omega
    have h012 : (B0 ++ B1 ++ B2).Pairwise (fun a b => confDeg H a ≤ confDeg H b) := by
      rw [List.pairwise_append]
      refine ⟨h01, hPair_bucket 2 B2 fun x hx => (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2, ?_⟩
      intro a ha b hb
      simp only [B0, B1, List.mem_append, Finset.mem_toList, Finset.mem_filter] at ha
      have hdb := (Finset.mem_filter.1 (Finset.mem_toList.1 hb)).2
      rcases ha with ⟨_, ha0⟩ | ⟨_, ha1⟩ <;> omega
    dsimp only [L]
    rw [List.pairwise_append]
    refine ⟨h012, hPair_bucket 3 B3 fun x hx => (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2, ?_⟩
    intro a ha b hb
    simp only [B0, B1, B2, List.mem_append, Finset.mem_toList, Finset.mem_filter] at ha
    have hdb := (Finset.mem_filter.1 (Finset.mem_toList.1 hb)).2
    rcases ha with (⟨_, ha0⟩ | ⟨_, ha1⟩) | ⟨_, ha2⟩ <;> omega
  let step : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) → Finset (Fin n) →
      Finset (Finset (Fin n)) × Finset (Finset (Fin n)) :=
    fun acc t => (greedyStep H acc.1 t, insert t acc.2)
  let OK : Finset (Finset (Fin n)) → Prop := fun S =>
    S ⊆ T ∧ (∀ s₁ ∈ S, ∀ s₂ ∈ S, ¬ triConflict H s₁ s₂) ∧
    (∀ w ∈ T, confDeg H w = 3 → (S.filter (triConflict H w)).card ≤ 2)
  let Skipped : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop := fun S seen =>
    ∀ v ∈ seen \ S,
      (∃ s ∈ S, triConflict H v s ∧ confDeg H s ≤ confDeg H v) ∨
      (∃ w ∈ T, triConflict H v w ∧ confDeg H w = 3 ∧
        (S.filter (triConflict H w)).card = 2 ∧
        ∀ s ∈ S.filter (triConflict H w), confDeg H s ≤ confDeg H v)
  have hStepInv : ∀ (l : List (Finset (Fin n))),
      (∀ t ∈ l, t ∈ T) →
      l.Pairwise (fun a b => confDeg H a ≤ confDeg H b) →
      ∀ (S seen : Finset (Finset (Fin n))),
        OK S → S ⊆ seen → (∀ x ∈ seen, ∀ y ∈ l, confDeg H x ≤ confDeg H y) → Skipped S seen →
        let res := l.foldl step (S, seen)
        OK res.1 ∧ res.1 ⊆ res.2 ∧ (∀ x, x ∈ res.2 ↔ x ∈ seen ∨ x ∈ l) ∧ Skipped res.1 res.2 := by
    intro l
    induction l with
    | nil =>
      intro _ _ S seen hOK hSsub _ hSkip
      exact ⟨hOK, hSsub, fun x => by simp, hSkip⟩
    | cons v ls ih =>
      intro hlT hlPair S seen hOK hSsub hSeenLe hSkip
      have hvT : v ∈ T := hlT v (by simp)
      have hlsT : ∀ t ∈ ls, t ∈ T := fun t ht => hlT t (by simp [ht])
      have hv_le_ls : ∀ y ∈ ls, confDeg H v ≤ confDeg H y :=
        (List.pairwise_cons.1 hlPair).1
      have hlsPair : ls.Pairwise (fun a b => confDeg H a ≤ confDeg H b) :=
        (List.pairwise_cons.1 hlPair).2
      let S' := greedyStep H S v
      let seen' := insert v seen
      have hSubS : S ⊆ S' := by
        dsimp only [S', greedyStep]
        split_ifs <;> [exact Finset.subset_insert v S; exact Finset.Subset.rfl]
      have hOK' : OK S' := by
        dsimp only [S', greedyStep]
        split_ifs with hCond
        · refine ⟨Finset.insert_subset_iff.2 ⟨hvT, hOK.1⟩, ?_, ?_⟩
          · intro s₁ hs₁ s₂ hs₂
            rcases Finset.mem_insert.1 hs₁ with rfl | hs₁' <;>
              rcases Finset.mem_insert.1 hs₂ with rfl | hs₂'
            · intro hc; exact hc.1 rfl
            · exact hCond.1 s₂ hs₂'
            · intro hc; exact hCond.1 s₁ hs₁' (triConflict_comm.1 hc)
            · exact hOK.2.1 s₁ hs₁' s₂ hs₂'
          · intro w hwT hw3
            by_cases hvw : triConflict H w v
            · have hLt : (S.filter (triConflict H w)).card < 2 :=
                hCond.2 w hwT (triConflict_comm.1 hvw) hw3
              have hFiltSub : (insert v S).filter (triConflict H w) ⊆
                  insert v (S.filter (triConflict H w)) := by
                intro s hs
                rcases Finset.mem_filter.1 hs with ⟨hsI, hws⟩
                rcases Finset.mem_insert.1 hsI with rfl | hsS
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hsS, hws⟩)
              have hLe := (Finset.card_le_card hFiltSub).trans (Finset.card_insert_le v _)
              omega
            · have hFiltEq : (insert v S).filter (triConflict H w) = S.filter (triConflict H w) := by
                ext s
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hsS, hws⟩
                  · exact absurd hws hvw
                  · exact ⟨hsS, hws⟩
                · rintro ⟨hsS, hws⟩
                  exact ⟨Or.inr hsS, hws⟩
              rw [hFiltEq]
              exact hOK.2.2 w hwT hw3
        · exact hOK
      have hSsub' : S' ⊆ seen' := by
        intro s hs
        dsimp only [S', greedyStep] at hs
        split_ifs at hs
        · rcases Finset.mem_insert.1 hs with rfl | hsS
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hSsub hsS)
        · exact Finset.mem_insert_of_mem (hSsub hs)
      have hSeenLe' : ∀ x ∈ seen', ∀ y ∈ ls, confDeg H x ≤ confDeg H y := by
        intro x hx y hy
        rcases Finset.mem_insert.1 hx with rfl | hxS
        · exact hv_le_ls y hy
        · exact hSeenLe x hxS y (by simp [hy])
      have hSkip' : Skipped S' seen' := by
        intro u hu
        rcases Finset.mem_sdiff.1 hu with ⟨hu_seen', hu_not_S'⟩
        rcases Finset.mem_insert.1 hu_seen' with rfl | hu_seen
        · have hNotAdd : ¬ ((∀ s ∈ S, ¬ triConflict H u s) ∧
              (∀ w ∈ T, triConflict H u w → confDeg H w = 3 →
                (S.filter (triConflict H w)).card < 2)) := by
            intro hCond
            apply hu_not_S'
            dsimp only [S', greedyStep]
            rw [if_pos hCond]
            exact Finset.mem_insert_self u S
          have hS'_eq : S' = S := by
            dsimp only [S', greedyStep]
            rw [if_neg hNotAdd]
          rw [hS'_eq]
          by_cases hDir : ∃ s ∈ S, triConflict H u s
          · obtain ⟨s, hs, hcs⟩ := hDir
            left
            exact ⟨s, hs, hcs, hSeenLe s (hSsub hs) u (by simp)⟩
          · right
            push_neg at hDir
            have hEx : ∃ w ∈ T, triConflict H u w ∧ confDeg H w = 3 ∧
                ¬ (S.filter (triConflict H w)).card < 2 := by
              by_contra hAll
              push_neg at hAll
              exact hNotAdd ⟨hDir, hAll⟩
            obtain ⟨w, hwT, huw, hw3, hNotLt⟩ := hEx
            have hw_le2 := hOK.2.2 w hwT hw3
            refine ⟨w, hwT, huw, hw3, by omega, fun s hs => ?_⟩
            exact hSeenLe s (hSsub (Finset.mem_filter.1 hs).1) u (by simp)
        · have hu_not_S : u ∉ S := fun h => hu_not_S' (hSubS h)
          rcases hSkip u (Finset.mem_sdiff.2 ⟨hu_seen, hu_not_S⟩) with
            ⟨s, hs, hcs, hds⟩ | ⟨w, hwT, huw, hw3, hw2, hds⟩
          · left
            exact ⟨s, hSubS hs, hcs, hds⟩
          · right
            by_cases hAdd : (∀ s ∈ S, ¬ triConflict H v s) ∧
                (∀ w' ∈ T, triConflict H v w' → confDeg H w' = 3 →
                  (S.filter (triConflict H w')).card < 2)
            · have hS'_eq : S' = insert v S := by
                dsimp only [S', greedyStep]; rw [if_pos hAdd]
              have hNotvw : ¬ triConflict H w v := by
                intro hvw
                have hlt := hAdd.2 w hwT (triConflict_comm.1 hvw) hw3
                omega
              have hFiltEq : S'.filter (triConflict H w) = S.filter (triConflict H w) := by
                rw [hS'_eq]
                ext s
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hsS, hws⟩
                  · exact absurd hws hNotvw
                  · exact ⟨hsS, hws⟩
                · rintro ⟨hsS, hws⟩
                  exact ⟨Or.inr hsS, hws⟩
              refine ⟨w, hwT, huw, hw3, by rw [hFiltEq]; exact hw2, fun s hs => ?_⟩
              rw [hFiltEq] at hs
              exact hds s hs
            · have hS'_eq : S' = S := by
                dsimp only [S', greedyStep]; rw [if_neg hAdd]
              rw [hS'_eq]
              exact ⟨w, hwT, huw, hw3, hw2, hds⟩
      have ihRes := ih hlsT hlsPair S' seen' hOK' hSsub' hSeenLe' hSkip'
      refine ⟨ihRes.1, ihRes.2.1, fun x => ?_, ihRes.2.2.2⟩
      change x ∈ (List.foldl step (S', seen') ls).2 ↔ x ∈ seen ∨ x ∈ v :: ls
      rw [ihRes.2.2.1]
      simp only [seen', Finset.mem_insert, List.mem_cons]
      tauto
  have hInitOK : OK ∅ := ⟨Finset.empty_subset _, fun _ h => by simp at h, fun _ _ _ => by simp⟩
  have hRes := hStepInv L (fun t ht => (hMemL t).1 ht) hPair ∅ ∅ hInitOK (Finset.Subset.rfl)
    (fun _ h => by simp at h) (fun _ h => by simp at h)
  let res := L.foldl step (∅, ∅)
  have hSeenEqT : res.2 = T := by
    ext x
    rw [hRes.2.2.1 x]
    simp [hMemL]
  refine ⟨res.1, hRes.1.1, hRes.1.2.1, hRes.1.2.2, fun v hv => ?_⟩
  have hv' : v ∈ res.2 \ res.1 := hSeenEqT ▸ hv
  exact hRes.2.2.2 v hv'

private def conflictBudget (d : ℕ) : ℕ :=
  if d ≤ 1 then 7 else if d = 2 then 4 else 3

private lemma sum_six_sub_confDeg_le_twelve_card {n : ℕ} (H : SimpleGraph (Fin n))
    (hAdm : Admissible H 3)
    {S : Finset (Finset (Fin n))}
    (hSsub : S ⊆ H.cliqueFinset 3)
    (hInd : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ¬ triConflict H s₁ s₂)
    (hSkip : ∀ v ∈ H.cliqueFinset 3 \ S,
      (∃ s ∈ S, triConflict H v s ∧ confDeg H s ≤ confDeg H v) ∨
      (∃ w ∈ H.cliqueFinset 3, triConflict H v w ∧ confDeg H w = 3 ∧
        (S.filter (triConflict H w)).card = 2 ∧
        ∀ s ∈ S.filter (triConflict H w), confDeg H s ≤ confDeg H v)) :
    ∑ t ∈ H.cliqueFinset 3, (6 - confDeg H t) ≤ 12 * S.card := by
  let T := H.cliqueFinset 3
  let B := T \ S
  let Bdir := B.filter (fun u => ∃ s ∈ S, triConflict H u s ∧ confDeg H s ≤ confDeg H u)
  let Bblk := B \ Bdir
  let U₂ := Bdir.filter (fun w => confDeg H w = 3 ∧ (S.filter (triConflict H w)).card = 2)
  have hBlkSpec : ∀ v ∈ Bblk, ∃ w ∈ U₂, triConflict H v w ∧
      ∀ s ∈ S.filter (triConflict H w), confDeg H s ≤ confDeg H v := by
    intro v hv
    rcases Finset.mem_sdiff.1 hv with ⟨hvB, hvNotDir⟩
    rcases hSkip v hvB with ⟨s, hs, hvs, hds⟩ | ⟨w, hwT, hvw, hw3, hw2, hds⟩
    · exact absurd (Finset.mem_filter.2 ⟨hvB, s, hs, hvs, hds⟩) hvNotDir
    · have hwNotS : w ∉ S := by
        intro hwS
        have hZero : (S.filter (triConflict H w)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro s hs hc
          exact hInd w hwS s hs hc
        omega
      have hwB : w ∈ B := Finset.mem_sdiff.2 ⟨hwT, hwNotS⟩
      have hwDir : w ∈ Bdir := by
        have hPos : 0 < (S.filter (triConflict H w)).card := by omega
        obtain ⟨s₀, hs₀⟩ := Finset.card_pos.1 hPos
        rcases Finset.mem_filter.1 hs₀ with ⟨hs₀S, hc₀⟩
        have hs₀_le : confDeg H s₀ ≤ confDeg H w := by
          rw [hw3]
          exact (confDeg_eq_sum_and_le_three H hAdm (hSsub hs₀S)).2
        exact Finset.mem_filter.2 ⟨hwB, s₀, hs₀S, hc₀, hs₀_le⟩
      exact ⟨w, Finset.mem_filter.2 ⟨hwDir, hw3, hw2⟩, hvw, hds⟩
  let blocker : Finset (Fin n) → Finset (Fin n) := fun v =>
    if h : v ∈ Bblk then (hBlkSpec v h).choose else ∅
  have hBlocker_spec : ∀ {v : Finset (Fin n)} (h : v ∈ Bblk),
      blocker v ∈ U₂ ∧ triConflict H v (blocker v) ∧
        ∀ s ∈ S.filter (triConflict H (blocker v)), confDeg H s ≤ confDeg H v := by
    intro v h
    simpa [blocker, dif_pos h] using (hBlkSpec v h).choose_spec
  have hBlocker_inj : ∀ v₁ ∈ Bblk, ∀ v₂ ∈ Bblk, blocker v₁ = blocker v₂ → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ heq
    set w := blocker v₁
    obtain ⟨hwU, hvw₁, -⟩ := hBlocker_spec hv₁
    have hvw₂ : triConflict H v₂ w := heq ▸ (hBlocker_spec hv₂).2.1
    have hwDir := (Finset.mem_filter.1 hwU).1
    have hw3 : confDeg H w = 3 := (Finset.mem_filter.1 hwU).2.1
    have hw2 : (S.filter (triConflict H w)).card = 2 := (Finset.mem_filter.1 hwU).2.2
    have hNbrSub : S.filter (triConflict H w) ⊆ T.filter (triConflict H w) := by
      intro s hs
      rcases Finset.mem_filter.1 hs with ⟨hsS, hws⟩
      exact Finset.mem_filter.2 ⟨hSsub hsS, hws⟩
    have hRemCard : (T.filter (triConflict H w) \ S.filter (triConflict H w)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hNbrSub]
      change confDeg H w - (S.filter (triConflict H w)).card = 1
      omega
    obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.1 hRemCard
    have hv₁_mem : v₁ ∈ T.filter (triConflict H w) \ S.filter (triConflict H w) := by
      have hv₁T : v₁ ∈ T := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hv₁).1).1
      have hv₁NotS : v₁ ∉ S := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hv₁).1).2
      exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hv₁T, triConflict_comm.1 hvw₁⟩,
        fun h => hv₁NotS (Finset.mem_filter.1 h).1⟩
    have hv₂_mem : v₂ ∈ T.filter (triConflict H w) \ S.filter (triConflict H w) := by
      have hv₂T : v₂ ∈ T := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hv₂).1).1
      have hv₂NotS : v₂ ∉ S := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hv₂).1).2
      exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hv₂T, triConflict_comm.1 hvw₂⟩,
        fun h => hv₂NotS (Finset.mem_filter.1 h).1⟩
    rw [hu₀_eq, Finset.mem_singleton] at hv₁_mem hv₂_mem
    exact hv₁_mem.trans hv₂_mem.symm
  let U₂hit := Bblk.image blocker
  have hU₂hit_sub : U₂hit ⊆ U₂ := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact (hBlocker_spec hv).1
  let attachW : Finset (Fin n) → ℕ := fun w =>
    ∑ v ∈ Bblk.filter (fun v => blocker v = w), (6 - confDeg H v)
  have hSumBlk : ∑ v ∈ Bblk, (6 - confDeg H v) = ∑ w ∈ Bdir, attachW w := by
    have hFib := Finset.sum_fiberwise_of_maps_to (s := Bblk) (t := Bdir)
      (g := blocker) (f := fun v => 6 - confDeg H v)
      (fun v hv => (Finset.mem_filter.1 (hBlocker_spec hv).1).1)
    exact hFib.symm
  have hEffBound : ∀ w ∈ Bdir,
      (6 - confDeg H w) + attachW w ≤ ∑ s ∈ S.filter (triConflict H w), conflictBudget (confDeg H s) := by
    intro w hwDir
    have hwT : w ∈ T := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hwDir).1).1
    have hw3_le := (confDeg_eq_sum_and_le_three H hAdm hwT).2
    by_cases hHit : (Bblk.filter (fun v => blocker v = w)).Nonempty
    · obtain ⟨v, hv_filt⟩ := hHit
      rcases Finset.mem_filter.1 hv_filt with ⟨hvBblk, rfl⟩
      have hFiltEq : Bblk.filter (fun v' => blocker v' = blocker v) = {v} := by
        ext v'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hv', heq⟩
          exact hBlocker_inj v' hv' v hvBblk heq
        · rintro rfl
          exact ⟨hvBblk, rfl⟩
      have hAttEq : attachW (blocker v) = 6 - confDeg H v := by
        dsimp only [attachW]
        rw [hFiltEq, Finset.sum_singleton]
      obtain ⟨hwU₂, hvw, hds⟩ := hBlocker_spec hvBblk
      have hw3 : confDeg H (blocker v) = 3 := (Finset.mem_filter.1 hwU₂).2.1
      have hw2 : (S.filter (triConflict H (blocker v))).card = 2 := (Finset.mem_filter.1 hwU₂).2.2
      have hvT : v ∈ T := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hvBblk).1).1
      have hv_ge1 : 1 ≤ confDeg H v := by
        have hv_mem : blocker v ∈ T.filter (triConflict H v) :=
          Finset.mem_filter.2 ⟨hwT, hvw⟩
        exact Finset.card_pos.2 ⟨blocker v, hv_mem⟩
      have hv_le3 : confDeg H v ≤ 3 := (confDeg_eq_sum_and_le_three H hAdm hvT).2
      rw [hAttEq, hw3]
      rcases (by omega : confDeg H v = 1 ∨ confDeg H v = 2 ∨ confDeg H v = 3) with
        hv1 | hv2 | hv3
      · have hEach : ∀ s ∈ S.filter (triConflict H (blocker v)),
            4 ≤ conflictBudget (confDeg H s) := by
          intro s hs
          have := hds s hs
          dsimp only [conflictBudget]
          split_ifs <;> omega
        have hSumGe : 4 * 2 ≤
            ∑ s ∈ S.filter (triConflict H (blocker v)), conflictBudget (confDeg H s) := by
          calc 4 * 2
              = ∑ _s ∈ S.filter (triConflict H (blocker v)), 4 := by simp [hw2]
            _ ≤ _ := Finset.sum_le_sum hEach
        omega
      · have hEach : ∀ s ∈ S.filter (triConflict H (blocker v)),
            4 ≤ conflictBudget (confDeg H s) := by
          intro s hs
          have := hds s hs
          dsimp only [conflictBudget]
          split_ifs <;> omega
        have hSumGe : 4 * 2 ≤
            ∑ s ∈ S.filter (triConflict H (blocker v)), conflictBudget (confDeg H s) := by
          calc 4 * 2
              = ∑ _s ∈ S.filter (triConflict H (blocker v)), 4 := by simp [hw2]
            _ ≤ _ := Finset.sum_le_sum hEach
        omega
      · have hEach : ∀ s ∈ S.filter (triConflict H (blocker v)),
            3 ≤ conflictBudget (confDeg H s) := by
          intro s _
          dsimp only [conflictBudget]
          split_ifs <;> omega
        have hSumGe : 3 * 2 ≤
            ∑ s ∈ S.filter (triConflict H (blocker v)), conflictBudget (confDeg H s) := by
          calc 3 * 2
              = ∑ _s ∈ S.filter (triConflict H (blocker v)), 3 := by simp [hw2]
            _ ≤ _ := Finset.sum_le_sum hEach
        omega
    · have hEmpty : Bblk.filter (fun v => blocker v = w) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.1 hHit
      have hAtt0 : attachW w = 0 := by simp [attachW, hEmpty]
      rw [hAtt0, add_zero]
      obtain ⟨_, s₀, hs₀S, hws₀, hds₀⟩ := Finset.mem_filter.1 hwDir
      have hk_pos : 1 ≤ (S.filter (triConflict H w)).card :=
        Finset.card_pos.2 ⟨s₀, Finset.mem_filter.2 ⟨hs₀S, hws₀⟩⟩
      by_cases hk2 : 2 ≤ (S.filter (triConflict H w)).card
      · have hEach : ∀ s ∈ S.filter (triConflict H w), 3 ≤ conflictBudget (confDeg H s) := by
          intro s _
          dsimp only [conflictBudget]
          split_ifs <;> omega
        have hSumGe : 3 * 2 ≤ ∑ s ∈ S.filter (triConflict H w), conflictBudget (confDeg H s) := by
          calc 3 * 2
              ≤ 3 * (S.filter (triConflict H w)).card := by omega
            _ = ∑ _s ∈ S.filter (triConflict H w), 3 := by simp [mul_comm]
            _ ≤ _ := Finset.sum_le_sum hEach
        omega
      · have hk1 : (S.filter (triConflict H w)).card = 1 := by omega
        obtain ⟨s₁, hs₁_eq⟩ := Finset.card_eq_one.1 hk1
        have hs₀_mem : s₀ ∈ S.filter (triConflict H w) := Finset.mem_filter.2 ⟨hs₀S, hws₀⟩
        rw [hs₁_eq, Finset.mem_singleton] at hs₀_mem
        rw [hs₁_eq, Finset.sum_singleton, ← hs₀_mem]
        dsimp only [conflictBudget]
        split_ifs <;> omega
  have hDoubleSwap :
      ∑ w ∈ Bdir, ∑ s ∈ S.filter (triConflict H w), conflictBudget (confDeg H s) ≤
        ∑ s ∈ S, confDeg H s * conflictBudget (confDeg H s) := by
    calc ∑ w ∈ Bdir, ∑ s ∈ S.filter (triConflict H w), conflictBudget (confDeg H s)
        = ∑ w ∈ Bdir, ∑ s ∈ S, (if triConflict H w s then conflictBudget (confDeg H s) else 0) := by
          refine Finset.sum_congr rfl fun w _ => ?_; rw [Finset.sum_filter]
      _ = ∑ s ∈ S, ∑ w ∈ Bdir, (if triConflict H w s then conflictBudget (confDeg H s) else 0) :=
          Finset.sum_comm
      _ ≤ ∑ s ∈ S, ∑ w ∈ T, (if triConflict H w s then conflictBudget (confDeg H s) else 0) := by
          refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro w hw
          exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hw).1).1
      _ = ∑ s ∈ S, (T.filter (triConflict H s)).card * conflictBudget (confDeg H s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hEqFilt : T.filter (fun w => triConflict H w s) = T.filter (triConflict H s) := by
            ext w; simp [triConflict_comm]
          rw [← Finset.sum_filter, hEqFilt, Finset.sum_const, smul_eq_mul]
      _ = ∑ s ∈ S, confDeg H s * conflictBudget (confDeg H s) := rfl
  have hBudgetS : ∀ s ∈ S, (6 - confDeg H s) + confDeg H s * conflictBudget (confDeg H s) ≤ 12 := by
    intro s hs
    have hle := (confDeg_eq_sum_and_le_three H hAdm (hSsub hs)).2
    dsimp only [conflictBudget]
    rcases (by omega : confDeg H s = 0 ∨ confDeg H s = 1 ∨
        confDeg H s = 2 ∨ confDeg H s = 3) with h | h | h | h <;> simp [h]
  have hPartTS : T = S ∪ (Bdir ∪ Bblk) := by
    ext t
    simp only [B, Bdir, Bblk, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hDisjSB : Disjoint S (Bdir ∪ Bblk) := by
    rw [Finset.disjoint_left]
    intro t htS htB
    rcases Finset.mem_union.1 htB with htD | htBl
    · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 htD).1).2 htS
    · exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 htBl).1).2 htS
  have hDisjDB : Disjoint Bdir Bblk := disjoint_sdiff_self_right
  calc ∑ t ∈ T, (6 - confDeg H t)
      = ∑ s ∈ S, (6 - confDeg H s) + (∑ w ∈ Bdir, (6 - confDeg H w) + ∑ v ∈ Bblk, (6 - confDeg H v)) := by
        rw [hPartTS, Finset.sum_union hDisjSB, Finset.sum_union hDisjDB]
    _ = ∑ s ∈ S, (6 - confDeg H s) + ∑ w ∈ Bdir, ((6 - confDeg H w) + attachW w) := by
        rw [hSumBlk, ← Finset.sum_add_distrib]
    _ ≤ ∑ s ∈ S, (6 - confDeg H s) +
          ∑ w ∈ Bdir, ∑ s ∈ S.filter (triConflict H w), conflictBudget (confDeg H s) := by
        exact Nat.add_le_add_left (Finset.sum_le_sum hEffBound) _
    _ ≤ ∑ s ∈ S, (6 - confDeg H s) + ∑ s ∈ S, confDeg H s * conflictBudget (confDeg H s) :=
        Nat.add_le_add_left hDoubleSwap _
    _ = ∑ s ∈ S, ((6 - confDeg H s) + confDeg H s * conflictBudget (confDeg H s)) :=
        (Finset.sum_add_distrib).symm
    _ ≤ ∑ _s ∈ S, 12 := Finset.sum_le_sum hBudgetS
    _ = 12 * S.card := by simp [mul_comm]

/-- Track E foundation: sharp deterministic factor-two upper bound `F n 3 ≤ 2 * F n 2`. -/
theorem factor_two_upper_bound (n : ℕ) : F n 3 ≤ 2 * F n 2 := by
  obtain ⟨H, hAdm, hHcard⟩ := F_spec n 3
  obtain ⟨S, hSsub, hInd, hDeg3, hSkip⟩ := exists_greedy_indep_set H hAdm
  let T := H.cliqueFinset 3
  have hCharge := sum_six_sub_confDeg_le_twelve_card H hAdm hSsub hInd hSkip
  rw [sum_six_sub_confDeg H hAdm] at hCharge
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ ∃ t ∈ S, u ∈ t ∧ v ∈ t
      symm := fun _ _ ⟨hne, t, ht, hu, hv⟩ => ⟨hne.symm, t, ht, hv, hu⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  have hGleH : ∀ {u v : Fin n}, G.Adj u v → H.Adj u v := by
    intro u v ⟨hne, t, ht, hu, hv⟩
    exact (SimpleGraph.mem_cliqueFinset_iff.1 (hSsub ht)).1 hu hv hne
  have hGEdgeSet : ∀ e : Sym2 (Fin n),
      e ∈ G.edgeSet ↔ e ∈ S.biUnion (fun t => H.edgeFinset.filter (fun e => e ∈ t.sym2)) := by
    intro e
    induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_sym2_iff]
    constructor
    · rintro ⟨hne, t, ht, hu, hv⟩
      refine ⟨t, ht, by simpa [SimpleGraph.mem_edgeFinset] using hGleH ⟨hne, t, ht, hu, hv⟩,
        fun x hx => ?_⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
    · rintro ⟨t, ht, heH, het⟩
      have huv : H.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using heH
      exact ⟨huv.ne, t, ht, het u (Sym2.mem_iff.2 (Or.inl rfl)),
        het v (Sym2.mem_iff.2 (Or.inr rfl))⟩
  have hGEdgeEq : G.edgeFinset = S.biUnion (fun t => H.edgeFinset.filter (fun e => e ∈ t.sym2)) := by
    ext e
    simpa [SimpleGraph.mem_edgeFinset] using hGEdgeSet e
  have hGEdgeDisj :
      (S : Set (Finset (Fin n))).PairwiseDisjoint
        (fun t => H.edgeFinset.filter (fun e => e ∈ t.sym2)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    show Disjoint (H.edgeFinset.filter (fun e => e ∈ t₁.sym2))
      (H.edgeFinset.filter (fun e => e ∈ t₂.sym2))
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have he₁' := Finset.mem_filter.1 he₁
    have he₂' := Finset.mem_filter.1 he₂
    exact hInd t₁ ht₁ t₂ ht₂ ⟨hne, e, he₁'.1, he₁'.2, he₂'.2⟩
  have hGCard : G.edgeFinset.card = 3 * S.card := by
    rw [hGEdgeEq, Finset.card_biUnion hGEdgeDisj]
    calc ∑ t ∈ S, (H.edgeFinset.filter (fun e => e ∈ t.sym2)).card
        = ∑ _t ∈ S, 3 := Finset.sum_congr rfl fun t ht => card_triangle_edges_fin H (hSsub ht)
      _ = 3 * S.card := by simp [mul_comm]
  have hGAdm : Admissible G 2 := by
    constructor
    · intro e he
      have he' := (hGEdgeSet e).1 (SimpleGraph.mem_edgeFinset.1 he)
      simp only [Finset.mem_biUnion, Finset.mem_filter] at he'
      obtain ⟨t, htS, _, het⟩ := he'
      have ht_clq : t ∈ G.cliqueFinset 3 := by
        rw [SimpleGraph.mem_cliqueFinset_iff]
        refine ⟨fun x hx y hy hxy => ⟨hxy, t, htS, hx, hy⟩,
          (SimpleGraph.mem_cliqueFinset_iff.1 (hSsub htS)).2⟩
      exact ⟨t, Finset.mem_filter.2 ⟨ht_clq, het⟩⟩
    · intro e he
      by_contra hGt1
      have hGt2 : 2 ≤ (trianglesContaining G e).card := by omega
      have he' := (hGEdgeSet e).1 (SimpleGraph.mem_edgeFinset.1 he)
      simp only [Finset.mem_biUnion, Finset.mem_filter] at he'
      obtain ⟨t₀, ht₀S, heH, het₀⟩ := he'
      have ht₀_clq : t₀ ∈ G.cliqueFinset 3 := by
        rw [SimpleGraph.mem_cliqueFinset_iff]
        refine ⟨fun x hx y hy hxy => ⟨hxy, t₀, ht₀S, hx, hy⟩,
          (SimpleGraph.mem_cliqueFinset_iff.1 (hSsub ht₀S)).2⟩
      have ht₀_tri : t₀ ∈ trianglesContaining G e := Finset.mem_filter.2 ⟨ht₀_clq, het₀⟩
      have hErPos : 0 < ((trianglesContaining G e).erase t₀).card := by
        rw [Finset.card_erase_of_mem ht₀_tri]; omega
      obtain ⟨tStar, htStar_mem⟩ := Finset.card_pos.1 hErPos
      rcases Finset.mem_erase.1 htStar_mem with ⟨htStar_ne, htStar_tri⟩
      rcases Finset.mem_filter.1 htStar_tri with ⟨htStar_G, hetStar⟩
      have htStar_H : tStar ∈ T := by
        rw [SimpleGraph.mem_cliqueFinset_iff] at htStar_G ⊢
        exact ⟨fun x hx y hy hxy => hGleH (htStar_G.1 hx hy hxy), htStar_G.2⟩
      have htStar_notS : tStar ∉ S := fun htStarS =>
        hInd t₀ ht₀S tStar htStarS ⟨htStar_ne.symm, e, heH, het₀, hetStar⟩
      let E_tStar := H.edgeFinset.filter (fun e' => e' ∈ tStar.sym2)
      have hE_tStar_card : E_tStar.card = 3 := card_triangle_edges_fin H htStar_H
      have hEdgeCov : ∀ e' ∈ E_tStar, ∃ s ∈ S.filter (triConflict H tStar), e' ∈ s.sym2 := by
        intro e' he'
        rcases Finset.mem_filter.1 he' with ⟨he'H, he't⟩
        induction e' using Sym2.ind with | _ a b =>
        have hab_H : H.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he'H
        have ha_t : a ∈ tStar := (Finset.mem_sym2_iff.1 he't) a (by simp)
        have hb_t : b ∈ tStar := (Finset.mem_sym2_iff.1 he't) b (by simp)
        have hab_G : G.Adj a b := (SimpleGraph.mem_cliqueFinset_iff.1 htStar_G).1 ha_t hb_t hab_H.ne
        have he'_G := (hGEdgeSet s(a, b)).1 (show s(a, b) ∈ G.edgeSet from hab_G)
        simp only [Finset.mem_biUnion, Finset.mem_filter] at he'_G
        obtain ⟨s, hsS, _, hes⟩ := he'_G
        have hs_ne : tStar ≠ s := fun heq => htStar_notS (heq ▸ hsS)
        exact ⟨s, Finset.mem_filter.2 ⟨hsS, hs_ne, s(a, b), he'H, he't, hes⟩, hes⟩
      let pickS : Sym2 (Fin n) → Finset (Fin n) := fun e' =>
        if h : e' ∈ E_tStar then (hEdgeCov e' h).choose else ∅
      have hPickS_spec : ∀ {e' : Sym2 (Fin n)} (h : e' ∈ E_tStar),
          pickS e' ∈ S.filter (triConflict H tStar) ∧ e' ∈ (pickS e').sym2 := by
        intro e' h
        simpa [pickS, dif_pos h] using (hEdgeCov e' h).choose_spec
      have hLeCard : E_tStar.card ≤ (S.filter (triConflict H tStar)).card := by
        refine Finset.card_le_card_of_injOn pickS
          (fun e' he' => (hPickS_spec he').1) ?_
        intro e₁ he₁ e₂ he₂ heq
        by_contra hne
        obtain ⟨hs₁, he₁s⟩ := hPickS_spec he₁
        obtain ⟨-, he₂s⟩ := hPickS_spec he₂
        have he₂s' : e₂ ∈ (pickS e₁).sym2 := heq ▸ he₂s
        have hs₁_clq := SimpleGraph.mem_cliqueFinset_iff.1 (hSsub (Finset.mem_filter.1 hs₁).1)
        have htStar_clq := SimpleGraph.mem_cliqueFinset_iff.1 htStar_H
        have he₁_filt := Finset.mem_filter.1 (Finset.mem_coe.1 he₁)
        have he₂_filt := Finset.mem_filter.1 (Finset.mem_coe.1 he₂)
        have hEqT := eq_of_two_edges_mem_sym2 htStar_clq.2 hs₁_clq.2 hne
          he₁_filt.1 he₂_filt.1 he₁_filt.2 he₂_filt.2 he₁s he₂s'
        exact htStar_notS (hEqT ▸ (Finset.mem_filter.1 hs₁).1)
      have hSubConf : S.filter (triConflict H tStar) ⊆ T.filter (triConflict H tStar) := by
        intro s hs
        exact Finset.mem_filter.2 ⟨hSsub (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩
      have hDegLe3 := (confDeg_eq_sum_and_le_three H hAdm htStar_H).2
      have hDegEq3 : confDeg H tStar = 3 := by
        have h1 : (S.filter (triConflict H tStar)).card ≤ confDeg H tStar :=
          Finset.card_le_card hSubConf
        omega
      have hLe2 := hDeg3 tStar htStar_H hDegEq3
      omega
  have hF2 : 3 * S.card ≤ F n 2 := by
    rw [← hGCard]
    exact card_le_F hGAdm
  rw [← hHcard]
  omega

end FactorTwoUpperBound

section UnconditionalObstructions

open Classical

private lemma existsUnique_common_neighbor_on {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hAdm : IsAdmissibleOn 2 G) {x y : V} (hxy : G.Adj x y) :
    ∃! z : V, G.Adj x z ∧ G.Adj y z := by
  have he : s(x, y) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hxy
  have hge : 1 ≤ (trianglesContaining G s(x, y)).card := Finset.card_pos.2 (hAdm.1 s(x, y) he)
  have hle : (trianglesContaining G s(x, y)).card ≤ 1 := hAdm.2 s(x, y) he
  have hcard : (Finset.univ.filter (fun z : V => G.Adj x z ∧ G.Adj y z)).card = 1 := by
    rw [← card_trianglesContaining_eq_card_commonNeighbors G hxy]
    omega
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.1 hcard
  refine ⟨z, ?_, ?_⟩
  · have : z ∈ Finset.univ.filter (fun w : V => G.Adj x w ∧ G.Adj y w) := by
      rw [hz_eq]; simp
    simpa using this
  · intro w hw
    have : w ∈ Finset.univ.filter (fun u : V => G.Adj x u ∧ G.Adj y u) := by
      simpa using hw
    rw [hz_eq, Finset.mem_singleton] at this
    exact this

private def gluedEmbK {V_H : Type} (v₀ : V_H) {s : ℕ} : Fin (s + 1) → V_H ⊕ Fin s :=
  Fin.cases (Sum.inl v₀) Sum.inr

private lemma gluedEmbK_inj {V_H : Type} (v₀ : V_H) {s : ℕ} :
    Function.Injective (gluedEmbK v₀ (s := s)) := by
  intro x y h
  cases x using Fin.cases <;> cases y using Fin.cases
  · rfl
  · simp [gluedEmbK] at h
  · simp [gluedEmbK] at h
  · simp only [gluedEmbK, Fin.cases_succ, Sum.inr.injEq] at h
    exact congrArg Fin.succ h

private def gluedAdj {V_H : Type} (H : SimpleGraph V_H) (v₀ : V_H)
    {s : ℕ} (K : SimpleGraph (Fin (s + 1))) (a b : V_H ⊕ Fin s) : Prop :=
  (∃ u v : V_H, a = Sum.inl u ∧ b = Sum.inl v ∧ H.Adj u v) ∨
  (∃ x y : Fin (s + 1), a = gluedEmbK v₀ x ∧ b = gluedEmbK v₀ y ∧ K.Adj x y)

private lemma gluedAdj_symm {V_H : Type} (H : SimpleGraph V_H) (v₀ : V_H)
    {s : ℕ} (K : SimpleGraph (Fin (s + 1))) {a b : V_H ⊕ Fin s}
    (h : gluedAdj H v₀ K a b) : gluedAdj H v₀ K b a :=
  h.elim (fun ⟨u, v, h1, h2, hadj⟩ => Or.inl ⟨v, u, h2, h1, hadj.symm⟩)
    (fun ⟨x, y, h1, h2, hadj⟩ => Or.inr ⟨y, x, h2, h1, hadj.symm⟩)

private lemma gluedAdj_loopless {V_H : Type} (H : SimpleGraph V_H) (v₀ : V_H)
    {s : ℕ} (K : SimpleGraph (Fin (s + 1))) (a : V_H ⊕ Fin s) : ¬ gluedAdj H v₀ K a a := by
  rintro (⟨u, v, h1, h2, hadj⟩ | ⟨x, y, h1, h2, hadj⟩)
  · exact hadj.ne (Sum.inl.inj (h1.symm.trans h2))
  · exact hadj.ne (gluedEmbK_inj v₀ (h1.symm.trans h2))

private def gluedGraph {V_H : Type} (H : SimpleGraph V_H) (v₀ : V_H)
    {s : ℕ} (K : SimpleGraph (Fin (s + 1))) : SimpleGraph (V_H ⊕ Fin s) where
  Adj := gluedAdj H v₀ K
  symm _ _ h := gluedAdj_symm H v₀ K h
  loopless := ⟨gluedAdj_loopless H v₀ K⟩

private lemma gluedGraph_admissible_and_card {V_H : Type} [Fintype V_H] [DecidableEq V_H]
    (H : SimpleGraph V_H) (hH : IsAdmissibleOn 2 H) (v₀ : V_H)
    {s : ℕ} (K : SimpleGraph (Fin (s + 1))) (hK : Admissible K 2) :
    IsAdmissibleOn 2 (gluedGraph H v₀ K) ∧
      (gluedGraph H v₀ K).edgeFinset.card = H.edgeFinset.card + K.edgeFinset.card := by
  let J := gluedGraph H v₀ K
  have hAdj_inl : ∀ {u v : V_H}, J.Adj (Sum.inl u) (Sum.inl v) ↔ H.Adj u v := by
    intro u v
    constructor
    · rintro (⟨u', v', h1, h2, hadj⟩ | ⟨x, y, h1, h2, hadj⟩)
      · rw [Sum.inl.inj h1, Sum.inl.inj h2]; exact hadj
      · cases x using Fin.cases <;> cases y using Fin.cases
        · exact absurd hadj (K.loopless.irrefl 0)
        · simp [gluedEmbK] at h2
        · simp [gluedEmbK] at h1
        · simp [gluedEmbK] at h1
    · intro huv
      exact Or.inl ⟨u, v, rfl, rfl, huv⟩
  have hAdj_emb : ∀ {x y : Fin (s + 1)},
      J.Adj (gluedEmbK v₀ x) (gluedEmbK v₀ y) ↔ K.Adj x y := by
    intro x y
    constructor
    · rintro (⟨u, v, h1, h2, hadj⟩ | ⟨x', y', h1, h2, hadj⟩)
      · cases x using Fin.cases <;> cases y using Fin.cases
        · simp only [gluedEmbK, Fin.cases_zero, Sum.inl.injEq] at h1 h2
          rw [← h1, ← h2] at hadj
          exact absurd hadj (H.loopless.irrefl v₀)
        · simp [gluedEmbK] at h2
        · simp [gluedEmbK] at h1
        · simp [gluedEmbK] at h1
      · rw [gluedEmbK_inj v₀ h1, gluedEmbK_inj v₀ h2]; exact hadj
    · intro hxy
      exact Or.inr ⟨x, y, rfl, rfl, hxy⟩
  have hTriOne : ∀ e' ∈ J.edgeFinset, (trianglesContaining J e').card = 1 := by
    intro e' he'
    induction e' using Sym2.ind with | _ a b =>
    have hab : J.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he'
    rw [card_trianglesContaining_eq_card_commonNeighbors J hab]
    rcases hab with ⟨u, v, rfl, rfl, huv⟩ | ⟨x, y, rfl, rfl, hxy⟩
    · obtain ⟨w₀, ⟨huw₀, hvw₀⟩, hw₀_uniq⟩ := existsUnique_common_neighbor_on hH huv
      have hCommon :
          Finset.univ.filter (fun z : V_H ⊕ Fin s => J.Adj (Sum.inl u) z ∧ J.Adj (Sum.inl v) z) =
            {Sum.inl w₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases z with w | i
        · constructor
          · rintro ⟨huw, hvw⟩
            exact congrArg Sum.inl (hw₀_uniq w ⟨hAdj_inl.1 huw, hAdj_inl.1 hvw⟩)
          · intro h
            obtain rfl := Sum.inl.inj h
            exact ⟨hAdj_inl.2 huw₀, hAdj_inl.2 hvw₀⟩
        · constructor
          · rintro ⟨hui, hvi⟩
            rcases hui with ⟨_, _, _, h2, -⟩ | ⟨x₁, _, hx1, -, -⟩
            · exact absurd h2.symm Sum.inl_ne_inr
            · rcases hvi with ⟨_, _, _, h2, -⟩ | ⟨x₂, _, hx2, -, -⟩
              · exact absurd h2.symm Sum.inl_ne_inr
              · have hu0 : (Sum.inl u : V_H ⊕ Fin s) = Sum.inl v₀ := by
                  cases x₁ using Fin.cases
                  · exact hx1
                  · simp [gluedEmbK] at hx1
                have hv0 : (Sum.inl v : V_H ⊕ Fin s) = Sum.inl v₀ := by
                  cases x₂ using Fin.cases
                  · exact hx2
                  · simp [gluedEmbK] at hx2
                exact absurd ((Sum.inl.inj hu0).trans (Sum.inl.inj hv0).symm) huv.ne
          · intro h
            exact absurd h.symm Sum.inl_ne_inr
      rw [hCommon, Finset.card_singleton]
    · obtain ⟨z₀, ⟨hxz₀, hyz₀⟩, hz₀_uniq⟩ :=
        existsUnique_common_neighbor_on (admissible_iff_isAdmissibleOn.1 hK) hxy
      have hInOrb : ∀ {z : V_H ⊕ Fin s},
          J.Adj (gluedEmbK v₀ x) z ∧ J.Adj (gluedEmbK v₀ y) z →
            ∃ w : Fin (s + 1), z = gluedEmbK v₀ w := by
        intro z ⟨hxz, hyz⟩
        have hNotBoth0 : x ≠ 0 ∨ y ≠ 0 := by
          by_contra h
          push_neg at h
          exact hxy.ne (h.1.trans h.2.symm)
        have aux : ∀ {p : Fin (s + 1)},
            p ≠ 0 → J.Adj (gluedEmbK v₀ p) z → ∃ w : Fin (s + 1), z = gluedEmbK v₀ w := by
          intro p hp hpz
          cases p using Fin.cases
          · exact absurd rfl hp
          · rcases hpz with ⟨_, _, h1, -, -⟩ | ⟨_, w, -, rfl, -⟩
            · simp [gluedEmbK] at h1
            · exact ⟨w, rfl⟩
        rcases hNotBoth0 with hx0 | hy0
        · exact aux hx0 hxz
        · exact aux hy0 hyz
      have hCommon :
          Finset.univ.filter (fun z : V_H ⊕ Fin s =>
            J.Adj (gluedEmbK v₀ x) z ∧ J.Adj (gluedEmbK v₀ y) z) =
            {gluedEmbK v₀ z₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hz
          obtain ⟨w, rfl⟩ := hInOrb hz
          exact congrArg (gluedEmbK v₀) (hz₀_uniq w ⟨hAdj_emb.1 hz.1, hAdj_emb.1 hz.2⟩)
        · rintro rfl
          exact ⟨hAdj_emb.2 hxz₀, hAdj_emb.2 hyz₀⟩
      rw [hCommon, Finset.card_singleton]
  have hAdmJ : IsAdmissibleOn 2 J :=
    ⟨fun e' he' => Finset.card_pos.1 (by rw [hTriOne e' he']; omega),
     fun e' he' => by rw [hTriOne e' he']⟩
  let inlEmb : Sym2 V_H ↪ Sym2 (V_H ⊕ Fin s) := ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let embK : Fin (s + 1) ↪ V_H ⊕ Fin s := ⟨gluedEmbK v₀, gluedEmbK_inj v₀⟩
  let kEmb : Sym2 (Fin (s + 1)) ↪ Sym2 (V_H ⊕ Fin s) := ⟨Sym2.map embK, Sym2.map.injective embK.injective⟩
  have hEdgeEq : J.edgeFinset = H.edgeFinset.map inlEmb ∪ K.edgeFinset.map kEmb := by
    ext e'
    induction e' using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      Finset.mem_map, inlEmb, kEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨u, v, rfl, rfl, huv⟩ | ⟨x, y, rfl, rfl, hxy⟩)
      · exact Or.inl ⟨s(u, v), huv, rfl⟩
      · exact Or.inr ⟨s(x, y), hxy, rfl⟩
    · rintro (⟨e₀, he₀, heq⟩ | ⟨e₀, he₀, heq⟩)
      · induction e₀ using Sym2.ind with | _ u v =>
        have huv : H.Adj u v := he₀
        change s(Sum.inl u, Sum.inl v) = s(a, b) at heq
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hAdj_inl.2 huv
        · exact hAdj_inl.2 huv.symm
      · induction e₀ using Sym2.ind with | _ x y =>
        have hxy : K.Adj x y := he₀
        change s(gluedEmbK v₀ x, gluedEmbK v₀ y) = s(a, b) at heq
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hAdj_emb.2 hxy
        · exact hAdj_emb.2 hxy.symm
  have hDisjHK : Disjoint (H.edgeFinset.map inlEmb) (K.edgeFinset.map kEmb) := by
    rw [Finset.disjoint_left]
    intro e' heH heK
    obtain ⟨e₁, -, rfl⟩ := Finset.mem_map.1 heH
    obtain ⟨e₂, he₂K, heq⟩ := Finset.mem_map.1 heK
    induction e₁ using Sym2.ind with | _ u v =>
    induction e₂ using Sym2.ind with | _ x y =>
    have hxy : K.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he₂K
    change s(gluedEmbK v₀ x, gluedEmbK v₀ y) = s(Sum.inl u, Sum.inl v) at heq
    have hNotBoth0 : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h
      push_neg at h
      exact hxy.ne (h.1.trans h.2.symm)
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hNotBoth0 with hx0 | hy0
      · cases x using Fin.cases
        · exact hx0 rfl
        · simp [gluedEmbK] at h1
      · cases y using Fin.cases
        · exact hy0 rfl
        · simp [gluedEmbK] at h2
    · rcases hNotBoth0 with hx0 | hy0
      · cases x using Fin.cases
        · exact hx0 rfl
        · simp [gluedEmbK] at h1
      · cases y using Fin.cases
        · exact hy0 rfl
        · simp [gluedEmbK] at h2
  have hCard : J.edgeFinset.card = H.edgeFinset.card + K.edgeFinset.card := by
    rw [hEdgeEq, Finset.card_union_of_disjoint hDisjHK, Finset.card_map, Finset.card_map]
  exact ⟨hAdmJ, hCard⟩

/-- Unconditional obstruction I: gluing an `F_2(s + 1)`-extremizer onto the `N = n - s`-vertex
compressed graph at a shared vertex yields an `F_2`-admissible graph on `n` vertices whenever
`s + 1 ≤ n`, forcing `F (s + 1) 2 ≤ 3 * B` (and hence `1 ≤ B` whenever `2 ≤ s`). -/
theorem paid_compression_gluing_lower_bound {n k : ℕ}
    (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2) (hExt : G.edgeFinset.card = F n 2)
    (S : Finset (Fin n)) (M : Fin k → Finset (Sym2 {v : Fin n // v ∉ S}))
    (hComp : IsValidCompression G S M)
    (hs_lt : S.card - k + 1 ≤ n) :
    let s : ℕ := S.card - k
    let B : ℕ := (sacrificedTriangles G S M).card
    F (s + 1) 2 ≤ 3 * B ∧ (2 ≤ s → 1 ≤ B) := by
  set s : ℕ := S.card - k
  set B : ℕ := (sacrificedTriangles G S M).card
  have hMain : F (s + 1) 2 ≤ 3 * B := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · have hF1 : F (0 + 1) 2 = 0 := by
        obtain ⟨G₁, _, hcard₁⟩ := F_spec 1 2
        have hle := G₁.card_edgeFinset_le_card_choose_two
        rw [Fintype.card_fin, Nat.choose_eq_zero_of_lt (by omega)] at hle
        change F 1 2 = 0
        omega
      rw [hs0, hF1]
      exact Nat.zero_le _
    · have hk_le : k ≤ S.card := by omega
      have hCompRes := compressed_cap_one_admissible_and_card G
        (admissible_iff_isAdmissibleOn.1 hAdm) S M hComp.1 hComp.2.1 hComp.2.2
      set H := compressedGraph G S M
      have hN_card : Fintype.card ({v : Fin n // v ∉ S} ⊕ Fin k) = n - s := by
        have hV := hCompRes.2.2.1 hk_le
        rw [Fintype.card_fin] at hV
        exact hV
      have hN_pos : 0 < Fintype.card ({v : Fin n // v ∉ S} ⊕ Fin k) := by omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.1 hN_pos
      obtain ⟨K, hK_adm, hK_card⟩ := F_spec (s + 1) 2
      have hGlue := gluedGraph_admissible_and_card H hCompRes.1 v₀ K hK_adm
      have hCardSum : Fintype.card (({v : Fin n // v ∉ S} ⊕ Fin k) ⊕ Fin s) = n := by
        rw [Fintype.card_sum, Fintype.card_fin, hN_card]
        omega
      have hEquiv := Fintype.equivFinOfCardEq hCardSum
      have hLeFn2 : H.edgeFinset.card + K.edgeFinset.card ≤ F n 2 := by
        rw [← hGlue.2]
        exact card_le_F_of_emb hGlue.1 hEquiv.toEmbedding
      have hH_plus : H.edgeFinset.card + 3 * B = F n 2 := by
        rw [← hExt]
        exact hCompRes.2.2.2.1
      rw [hK_card] at hLeFn2
      omega
  refine ⟨hMain, fun hs2 => ?_⟩
  have h3 : 3 ≤ F (s + 1) 2 := three_le_F (by omega : 3 ≤ s + 1) le_rfl
  omega

/-- Unconditional obstruction II: lossless compression (`B = 0`, `s ≥ 1`) of an `F_2(n)`-extremizer
forces `F n 2 ≤ F (n - s) 2` (hence `F n 2 ≤ F (n - 1) 2`, contradicting `F (n - 1) 2 < F n 2`);
moreover, at every order `n ≥ 3`, lossless compression saving `s ≥ 2` vertices is unconditionally
impossible. -/
theorem lossless_compression_forces_flat_F2 {n k : ℕ}
    (G : SimpleGraph (Fin n)) (hAdm : Admissible G 2) (hExt : G.edgeFinset.card = F n 2)
    (S : Finset (Fin n)) (M : Fin k → Finset (Sym2 {v : Fin n // v ∉ S}))
    (hComp : IsValidCompression G S M)
    (hB0 : (sacrificedTriangles G S M).card = 0)
    (hs1 : 1 ≤ S.card - k) :
    let s : ℕ := S.card - k
    F n 2 ≤ F (n - s) 2 ∧
    F n 2 ≤ F (n - 1) 2 ∧
    (3 ≤ n → 2 ≤ s → False) := by
  set s : ℕ := S.card - k
  have hk_le : k ≤ S.card := by omega
  have hS_le : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hCompRes := compressed_cap_one_admissible_and_card G
    (admissible_iff_isAdmissibleOn.1 hAdm) S M hComp.1 hComp.2.1 hComp.2.2
  set H := compressedGraph G S M
  have hN_card : Fintype.card ({v : Fin n // v ∉ S} ⊕ Fin k) = n - s := by
    have hV := hCompRes.2.2.1 hk_le
    rw [Fintype.card_fin] at hV
    exact hV
  have hH_card : H.edgeFinset.card = F n 2 := by
    have hE := hCompRes.2.2.2.2
    rw [hB0, Nat.mul_zero, Nat.sub_zero, hExt] at hE
    exact hE
  have hLeSub : F n 2 ≤ F (n - s) 2 := by
    rw [← hH_card]
    exact card_le_F_of_emb hCompRes.1 (Fintype.equivFinOfCardEq hN_card).toEmbedding
  have hLePred : F n 2 ≤ F (n - 1) 2 :=
    hLeSub.trans (F_mono_n (by omega : n - s ≤ n - 1))
  refine ⟨hLeSub, hLePred, fun hn3 hs2 => ?_⟩
  have hFn2_ge3 : 3 ≤ F n 2 := three_le_F hn3 le_rfl
  have hH_ge3 : 3 ≤ H.edgeFinset.card := hH_card.symm ▸ hFn2_ge3
  have hCh : H.edgeFinset.card ≤ (n - s).choose 2 := by
    convert H.card_edgeFinset_le_card_choose_two
    exact hN_card.symm
  have hN_ge3 : 3 ≤ n - s := by
    by_contra hlt
    have hle : n - s ≤ 2 := by omega
    have hch_le : (n - s).choose 2 ≤ 1 := by
      rcases (by omega : n - s = 0 ∨ n - s = 1 ∨ n - s = 2) with h | h | h <;> simp [h]
    omega
  have hs_lt : s + 1 ≤ n := by omega
  have hObs := (paid_compression_gluing_lower_bound G hAdm hExt S M hComp hs_lt).2 hs2
  omega

end UnconditionalObstructions

end Erdos600InducedMatching



