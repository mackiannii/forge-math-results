module

public import Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chord Overlay and Guarded-Fiber Unique-Sum Persistence for Erdős #600(ii)

Unconditionally proves:
1. `unique_sum_chord_overlay_rs`: adding `X–Z` chords for a vertex-disjoint matching `M` of
   unique-sum pairs (`r_{A+A}(a+b) = 2`) to `RS(G, A)` over an odd-order finite abelian group `G`
   produces an `F_3`-admissible graph on `3 * |G|` vertices with `3 * |G| * |A| + |G| * |M|` edges.
2. `single_sphere_behrend_unique_sum`: on any integer sphere `S_R ⊂ ℤ^d`, pairs `{a₁, a₂}` with
   `‖a₁ - a₂‖_2^2 = 2` have a unique sum representation on `S_R`.
3. `guarded_fiber_unique_sum_persistence`: guarded-fiber persistence of unique sums from a 3-AP-free
   base `B ⊆ ZMod M` into `A = ⋃_{x ∈ B} F_x ⊆ ZMod p`.
-/

@[expose] public section

namespace Erdos600GlobalExtremality

section RSChordOverlay

open Classical

private lemma two_smul_inj_of_odd {G : Type} [Fintype G] [AddCommGroup G]
    [Fact (Odd (Fintype.card G))] {x y : G} (h : x + x = y + y) : x = y := by
  have hz2 : (x - y) + (x - y) = 0 := by
    rw [sub_add_sub_comm, h, sub_self]
  obtain ⟨k, hk⟩ := Fact.out (p := Odd (Fintype.card G))
  have hcard : (Fintype.card G) • (x - y) = 0 := card_nsmul_eq_zero
  have hzero : x - y = 0 := by
    calc x - y = (0 : G) + (x - y) := (zero_add _).symm
      _ = k • ((x - y) + (x - y)) + (x - y) := by rw [hz2, smul_zero]
      _ = (k • (2 • (x - y))) + 1 • (x - y) := by rw [two_nsmul, one_nsmul]
      _ = (2 * k + 1) • (x - y) := by rw [← mul_nsmul, ← add_nsmul]
      _ = (Fintype.card G) • (x - y) := by rw [hk]
      _ = 0 := hcard
  exact sub_eq_zero.1 hzero

private lemma sym2Sum_not_twoA {G : Type} [AddCommGroup G]
    {A : Finset G} {M : Finset (Sym2 G)}
    (hM_sub : ∀ p ∈ M, ¬ p.IsDiag ∧ (∀ a ∈ p, a ∈ A))
    (hM_uniq : ∀ p ∈ M, ∀ a ∈ A, ∀ b ∈ A, a + b = sym2Sum p → s(a, b) = p)
    {p : Sym2 G} (hp : p ∈ M) {c : G} (hc : c ∈ A) :
    sym2Sum p ≠ c + c := by
  intro heq
  have hdiag : s(c, c) = p := hM_uniq p hp c hc c hc heq.symm
  have hnd := (hM_sub p hp).1
  rw [← hdiag] at hnd
  exact hnd (by simp)

private lemma sym2Sum_injOn {G : Type} [AddCommGroup G]
    {A : Finset G} {M : Finset (Sym2 G)}
    (hM_sub : ∀ p ∈ M, ¬ p.IsDiag ∧ (∀ a ∈ p, a ∈ A))
    (hM_uniq : ∀ p ∈ M, ∀ a ∈ A, ∀ b ∈ A, a + b = sym2Sum p → s(a, b) = p) :
    Set.InjOn sym2Sum (M : Set (Sym2 G)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  induction p₁ using Sym2.ind with | _ a b =>
  have ha : a ∈ A := (hM_sub s(a, b) hp₁).2 a (by simp)
  have hb : b ∈ A := (hM_sub s(a, b) hp₁).2 b (by simp)
  exact hM_uniq p₂ hp₂ a ha b hb (by simpa [sym2Sum] using heq)

private lemma rsChordGraph_common_01 {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : Finset G) (hAP : IsThreeAPFree A)
    (M : Finset (Sym2 G))
    (hM_match : IsMatching M)
    (hM_uniq : ∀ p ∈ M, ∀ a ∈ A, ∀ b ∈ A, a + b = sym2Sum p → s(a, b) = p)
    (x : G) {a : G} (ha : a ∈ A) :
    1 ≤ (Finset.univ.filter (fun w : Fin 3 × G =>
      (rsChordGraph A M).Adj (0, x) w ∧ (rsChordGraph A M).Adj (1, x + a) w)).card ∧
    (Finset.univ.filter (fun w : Fin 3 × G =>
      (rsChordGraph A M).Adj (0, x) w ∧ (rsChordGraph A M).Adj (1, x + a) w)).card ≤ 2 := by
  let H := rsChordGraph A M
  let S := Finset.univ.filter (fun w : Fin 3 × G => H.Adj (0, x) w ∧ H.Adj (1, x + a) w)
  change 1 ≤ S.card ∧ S.card ≤ 2
  have hBase : (2, x + (a + a)) ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · right; right; right; right; left
      refine ⟨rfl, rfl, Or.inl ⟨a, ha, by dsimp only; abel⟩⟩
    · right; right; left
      refine ⟨rfl, rfl, ?_⟩
      dsimp only
      have : x + (a + a) - (x + a) = a := by abel
      rw [this]; exact ha
  have hGe1 : 1 ≤ S.card := Finset.card_pos.2 ⟨_, hBase⟩
  have hEraseLe : (S.erase (2, x + (a + a))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    have aux : ∀ w ∈ S.erase (2, x + (a + a)),
        ∃ p ∈ M, ∃ b ∈ A, p = s(a, b) ∧ w = (2, x + sym2Sum p) := by
      rintro ⟨i, z⟩ hw
      rw [Finset.mem_erase, Finset.mem_filter] at hw
      rcases hw with ⟨hne_base, _, h0w, h1w⟩
      dsimp only [H, rsChordGraph, rsChordAdj] at h0w h1w
      fin_cases i <;> dsimp only at hne_base h0w h1w ⊢
      · simp at h0w
      · simp at h1w
      · have h02 : (∃ c ∈ A, z - x = c + c) ∨ (∃ p ∈ M, z - x = sym2Sum p) := by
          simpa using h0w
        have hb_mem : z - (x + a) ∈ A := by simpa using h1w
        set b := z - (x + a)
        have hdiff : z - x = a + b := by dsimp only [b]; abel
        have hz_eq : ((2 : Fin 3), z) = (2, x + (a + b)) := by
          ext
          · rfl
          · dsimp only; rw [← hdiff]; abel
        rcases h02 with ⟨c, hc, hcc⟩ | ⟨p, hp, hsum⟩
        · have heq_ab : a + b = c + c := hdiff.symm.trans hcc
          obtain ⟨hab, hac⟩ := hAP a ha b hb_mem c hc heq_ab
          have hz_base : ((2 : Fin 3), z) = (2, x + (a + a)) := by
            rw [hz_eq, hab]
          exact absurd hz_base hne_base
        · have hs : s(a, b) = p := hM_uniq p hp a ha b hb_mem (hdiff.symm.trans hsum)
          have hz_p : ((2 : Fin 3), z) = (2, x + sym2Sum p) := by
            rw [hz_eq]; exact Prod.ext rfl (by rw [← hsum, hdiff])
          exact ⟨p, hp, b, hb_mem, hs.symm, hz_p⟩
    obtain ⟨p₁, hp₁, b₁, _, hp₁_eq, rfl⟩ := aux w₁ hw₁
    obtain ⟨p₂, hp₂, b₂, _, hp₂_eq, rfl⟩ := aux w₂ hw₂
    have hp_eq : p₁ = p₂ :=
      hM_match.2 a p₁ hp₁ p₂ hp₂ (by rw [hp₁_eq]; simp) (by rw [hp₂_eq]; simp)
    rw [hp_eq]
  have hSplit := Finset.card_erase_add_one hBase
  exact ⟨hGe1, by omega⟩

private lemma rsChordGraph_common_12 {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : Finset G) (hAP : IsThreeAPFree A)
    (M : Finset (Sym2 G))
    (hM_match : IsMatching M)
    (hM_uniq : ∀ p ∈ M, ∀ a ∈ A, ∀ b ∈ A, a + b = sym2Sum p → s(a, b) = p)
    (y : G) {b : G} (hb : b ∈ A) :
    1 ≤ (Finset.univ.filter (fun w : Fin 3 × G =>
      (rsChordGraph A M).Adj (1, y) w ∧ (rsChordGraph A M).Adj (2, y + b) w)).card ∧
    (Finset.univ.filter (fun w : Fin 3 × G =>
      (rsChordGraph A M).Adj (1, y) w ∧ (rsChordGraph A M).Adj (2, y + b) w)).card ≤ 2 := by
  let H := rsChordGraph A M
  let S := Finset.univ.filter (fun w : Fin 3 × G => H.Adj (1, y) w ∧ H.Adj (2, y + b) w)
  change 1 ≤ S.card ∧ S.card ≤ 2
  have hBase : (0, y - b) ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · right; left
      refine ⟨rfl, rfl, ?_⟩
      dsimp only
      have : y - (y - b) = b := by abel
      rw [this]; exact hb
    · right; right; right; right; right
      refine ⟨rfl, rfl, Or.inl ⟨b, hb, by dsimp only; abel⟩⟩
  have hGe1 : 1 ≤ S.card := Finset.card_pos.2 ⟨_, hBase⟩
  have hEraseLe : (S.erase (0, y - b)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    have aux : ∀ w ∈ S.erase (0, y - b),
        ∃ p ∈ M, ∃ a ∈ A, p = s(a, b) ∧ w = (0, (y + b) - sym2Sum p) := by
      rintro ⟨i, z⟩ hw
      rw [Finset.mem_erase, Finset.mem_filter] at hw
      rcases hw with ⟨hne_base, _, h1w, h2w⟩
      dsimp only [H, rsChordGraph, rsChordAdj] at h1w h2w
      fin_cases i <;> dsimp only at hne_base h1w h2w ⊢
      · have ha_mem : y - z ∈ A := by simpa using h1w
        have h20 : (∃ c ∈ A, (y + b) - z = c + c) ∨ (∃ p ∈ M, (y + b) - z = sym2Sum p) := by
          simpa using h2w
        set a := y - z
        have hdiff : (y + b) - z = a + b := by dsimp only [a]; abel
        have hz_eq : ((0 : Fin 3), z) = (0, (y + b) - (a + b)) := by
          ext
          · rfl
          · dsimp only; rw [← hdiff]; abel
        rcases h20 with ⟨c, hc, hcc⟩ | ⟨p, hp, hsum⟩
        · have heq_ab : a + b = c + c := hdiff.symm.trans hcc
          obtain ⟨hab, _⟩ := hAP a ha_mem b hb c hc heq_ab
          have hw_base : ((0 : Fin 3), z) = (0, y - b) := by
            rw [hz_eq, hab]
            exact Prod.ext rfl (by abel_nf)
          exact absurd hw_base hne_base
        · have hs : s(a, b) = p := hM_uniq p hp a ha_mem b hb (hdiff.symm.trans hsum)
          have hz_p : ((0 : Fin 3), z) = (0, (y + b) - sym2Sum p) := by
            rw [hz_eq]; exact Prod.ext rfl (by rw [← hsum, hdiff])
          exact ⟨p, hp, a, ha_mem, hs.symm, hz_p⟩
      · simp at h1w
      · simp at h2w
    obtain ⟨p₁, hp₁, a₁, _, hp₁_eq, rfl⟩ := aux w₁ hw₁
    obtain ⟨p₂, hp₂, a₂, _, hp₂_eq, rfl⟩ := aux w₂ hw₂
    have hp_eq : p₁ = p₂ :=
      hM_match.2 b p₁ hp₁ p₂ hp₂ (by rw [hp₁_eq]; simp) (by rw [hp₂_eq]; simp)
    rw [hp_eq]
  have hSplit := Finset.card_erase_add_one hBase
  exact ⟨hGe1, by omega⟩

private lemma rsChordGraph_common_02_rs {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : Finset G) (hAP : IsThreeAPFree A) (M : Finset (Sym2 G))
    (x : G) {c : G} (hc : c ∈ A) :
    (Finset.univ.filter (fun w : Fin 3 × G =>
      (rsChordGraph A M).Adj (0, x) w ∧ (rsChordGraph A M).Adj (2, x + (c + c)) w)).card = 1 := by
  let H := rsChordGraph A M
  have hEq :
      Finset.univ.filter (fun w : Fin 3 × G => H.Adj (0, x) w ∧ H.Adj (2, x + (c + c)) w) =
        {(1, x + c)} := by
    ext ⟨i, z⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    dsimp only [H, rsChordGraph, rsChordAdj]
    constructor
    · rintro ⟨_, h0w, h2w⟩
      fin_cases i <;> dsimp only at h0w h2w ⊢
      · simp at h0w
      · have ha_mem : z - x ∈ A := by simpa using h0w
        have hb_mem : (x + (c + c)) - z ∈ A := by simpa using h2w
        have hsum : (z - x) + ((x + (c + c)) - z) = c + c := by abel
        obtain ⟨_, hbc⟩ := hAP (z - x) ha_mem ((x + (c + c)) - z) hb_mem c hc hsum
        have hz : z = x + c := by
          calc z = x + (c + c) - ((x + (c + c)) - z) := by abel
            _ = x + (c + c) - c := by rw [hbc]
            _ = x + c := by abel
        exact Prod.ext rfl hz
      · simp at h2w
    · intro heq
      rcases Prod.ext_iff.1 heq with ⟨rfl, rfl⟩
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · left; refine ⟨rfl, rfl, ?_⟩
        dsimp only; have : x + c - x = c := by abel
        rw [this]; exact hc
      · right; right; right; left; refine ⟨rfl, rfl, ?_⟩
        dsimp only; have : x + (c + c) - (x + c) = c := by abel
        rw [this]; exact hc
  rw [hEq, Finset.card_singleton]

private lemma rsChordGraph_common_02_ch {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : Finset G) (M : Finset (Sym2 G))
    (hM_sub : ∀ p ∈ M, ¬ p.IsDiag ∧ (∀ a ∈ p, a ∈ A))
    (hM_uniq : ∀ p ∈ M, ∀ a ∈ A, ∀ b ∈ A, a + b = sym2Sum p → s(a, b) = p)
    (x : G) {p : Sym2 G} (hp : p ∈ M) :
    (Finset.univ.filter (fun w : Fin 3 × G =>
      (rsChordGraph A M).Adj (0, x) w ∧ (rsChordGraph A M).Adj (2, x + sym2Sum p) w)).card = 2 := by
  induction p using Sym2.ind with | _ a₀ b₀ =>
  have ha₀ : a₀ ∈ A := (hM_sub s(a₀, b₀) hp).2 a₀ (by simp)
  have hb₀ : b₀ ∈ A := (hM_sub s(a₀, b₀) hp).2 b₀ (by simp)
  have hab_ne : a₀ ≠ b₀ := by
    have hnd := (hM_sub s(a₀, b₀) hp).1
    intro h; subst h; exact hnd (by simp)
  let H := rsChordGraph A M
  have hEq :
      Finset.univ.filter (fun w : Fin 3 × G =>
        H.Adj (0, x) w ∧ H.Adj (2, x + sym2Sum s(a₀, b₀)) w) =
        {((1 : Fin 3), x + a₀), ((1 : Fin 3), x + b₀)} := by
    ext ⟨i, z⟩
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    dsimp only [H, rsChordGraph, rsChordAdj, sym2Sum, Sym2.lift_mk]
    constructor
    · rintro ⟨_, h0w, h2w⟩
      fin_cases i <;> dsimp only at h0w h2w ⊢
      · simp at h0w
      · have ha_mem : z - x ∈ A := by simpa using h0w
        have hb_mem : (x + (a₀ + b₀)) - z ∈ A := by simpa using h2w
        have hsum : (z - x) + ((x + (a₀ + b₀)) - z) = sym2Sum s(a₀, b₀) := by
          simp only [sym2Sum, Sym2.lift_mk]; abel
        have hs := hM_uniq s(a₀, b₀) hp (z - x) ha_mem ((x + (a₀ + b₀)) - z) hb_mem hsum
        rcases Sym2.eq_iff.1 hs with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
        · left; exact Prod.ext rfl (eq_add_of_sub_eq' (by simpa [add_comm] using ha_eq))
        · right; exact Prod.ext rfl (eq_add_of_sub_eq' (by simpa [add_comm] using ha_eq))
      · simp at h2w
    · rintro (heq | heq) <;> rcases Prod.ext_iff.1 heq with ⟨rfl, rfl⟩
      · refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · left; refine ⟨rfl, rfl, ?_⟩
          dsimp only; have : x + a₀ - x = a₀ := by abel
          rw [this]; exact ha₀
        · right; right; right; left; refine ⟨rfl, rfl, ?_⟩
          dsimp only; have : x + (a₀ + b₀) - (x + a₀) = b₀ := by abel
          rw [this]; exact hb₀
      · refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · left; refine ⟨rfl, rfl, ?_⟩
          dsimp only; have : x + b₀ - x = b₀ := by abel
          rw [this]; exact hb₀
        · right; right; right; left; refine ⟨rfl, rfl, ?_⟩
          dsimp only; have : x + (a₀ + b₀) - (x + b₀) = a₀ := by abel
          rw [this]; exact ha₀
  have hne : ((1 : Fin 3), x + a₀) ≠ ((1 : Fin 3), x + b₀) := by
    intro h
    exact hab_ne (add_left_cancel (Prod.ext_iff.1 h).2)
  rw [hEq]
  exact Finset.card_pair hne

theorem unique_sum_chord_overlay_rs {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    [Fact (Odd (Fintype.card G))]
    (A : Finset G) (hAP : IsThreeAPFree A)
    (M : Finset (Sym2 G))
    (hM_sub : ∀ p ∈ M, ¬ p.IsDiag ∧ (∀ a ∈ p, a ∈ A))
    (hM_match : IsMatching M)
    (hM_uniq : ∀ p ∈ M, ∀ a ∈ A, ∀ b ∈ A, a + b = sym2Sum p → s(a, b) = p) :
    open Classical in
    IsAdmissibleOn 3 (rsChordGraph A M) ∧
    (rsChordGraph A M).edgeFinset.card = 3 * Fintype.card G * A.card + Fintype.card G * M.card ∧
    3 * Fintype.card G * A.card + Fintype.card G * M.card ≤ F (3 * Fintype.card G) 3 := by
  let H := rsChordGraph A M
  let E01 : G × A ↪ Sym2 (Fin 3 × G) :=
    { toFun := fun xa => s((0, xa.1), (1, xa.1 + xa.2.1))
      inj' := by
        intro ⟨x₁, ⟨a₁, _⟩⟩ ⟨x₂, ⟨a₂, _⟩⟩ h
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hx : x₁ = x₂ := (Prod.ext_iff.1 h1).2
          have ha : x₁ + a₁ = x₂ + a₂ := (Prod.ext_iff.1 h2).2
          subst hx
          exact Prod.ext rfl (Subtype.ext (add_left_cancel ha))
        · exfalso; have h01 := (Prod.ext_iff.1 h1).1; simp at h01 }
  let E12 : G × A ↪ Sym2 (Fin 3 × G) :=
    { toFun := fun yb => s((1, yb.1), (2, yb.1 + yb.2.1))
      inj' := by
        intro ⟨y₁, ⟨b₁, _⟩⟩ ⟨y₂, ⟨b₂, _⟩⟩ h
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hy : y₁ = y₂ := (Prod.ext_iff.1 h1).2
          have hb : y₁ + b₁ = y₂ + b₂ := (Prod.ext_iff.1 h2).2
          subst hy
          exact Prod.ext rfl (Subtype.ext (add_left_cancel hb))
        · exfalso; have h12 := (Prod.ext_iff.1 h1).1; simp at h12 }
  let E02_rs : G × A ↪ Sym2 (Fin 3 × G) :=
    { toFun := fun xc => s((0, xc.1), (2, xc.1 + (xc.2.1 + xc.2.1)))
      inj' := by
        intro ⟨x₁, ⟨c₁, _⟩⟩ ⟨x₂, ⟨c₂, _⟩⟩ h
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hx : x₁ = x₂ := (Prod.ext_iff.1 h1).2
          have hc : x₁ + (c₁ + c₁) = x₂ + (c₂ + c₂) := (Prod.ext_iff.1 h2).2
          subst hx
          exact Prod.ext rfl (Subtype.ext (two_smul_inj_of_odd (add_left_cancel hc)))
        · exfalso; have h02 := (Prod.ext_iff.1 h1).1; simp at h02 }
  let E02_ch : G × M ↪ Sym2 (Fin 3 × G) :=
    { toFun := fun xp => s((0, xp.1), (2, xp.1 + sym2Sum xp.2.1))
      inj' := by
        intro ⟨x₁, ⟨p₁, hp₁⟩⟩ ⟨x₂, ⟨p₂, hp₂⟩⟩ h
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hx : x₁ = x₂ := (Prod.ext_iff.1 h1).2
          have hp : x₁ + sym2Sum p₁ = x₂ + sym2Sum p₂ := (Prod.ext_iff.1 h2).2
          subst hx
          exact Prod.ext rfl (Subtype.ext (sym2Sum_injOn hM_sub hM_uniq hp₁ hp₂ (add_left_cancel hp)))
        · exfalso; have h02 := (Prod.ext_iff.1 h1).1; simp at h02 }
  let S01 := (Finset.univ : Finset (G × A)).map E01
  let S12 := (Finset.univ : Finset (G × A)).map E12
  let S02r := (Finset.univ : Finset (G × A)).map E02_rs
  let S02c := (Finset.univ : Finset (G × M)).map E02_ch
  have hEdgeEq : H.edgeFinset = S01 ∪ (S12 ∪ (S02r ∪ S02c)) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    rcases u with ⟨ui, ux⟩; rcases v with ⟨vi, vx⟩
    rw [SimpleGraph.mem_edgeFinset]
    dsimp only [S01, S12, S02r, S02c]
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, Prod.exists,
      Subtype.exists, E01, E12, E02_rs, E02_ch, Function.Embedding.coeFn_mk]
    constructor
    · intro huv
      rcases huv with ⟨hu, hv, ha⟩ | ⟨hu, hv, ha⟩ | ⟨hu, hv, hb⟩ | ⟨hu, hv, hb⟩ |
        ⟨hu, hv, h02⟩ | ⟨hu, hv, h02⟩
      · dsimp only at hu hv ha; subst hu hv
        left; refine ⟨ux, vx - ux, ha, ?_⟩
        have : ux + (vx - ux) = vx := by abel
        rw [this]
      · dsimp only at hu hv ha; subst hu hv
        left; refine ⟨vx, ux - vx, ha, ?_⟩
        rw [Sym2.eq_swap]; have : vx + (ux - vx) = ux := by abel
        rw [this]
      · dsimp only at hu hv hb; subst hu hv
        right; left; refine ⟨ux, vx - ux, hb, ?_⟩
        have : ux + (vx - ux) = vx := by abel
        rw [this]
      · dsimp only at hu hv hb; subst hu hv
        right; left; refine ⟨vx, ux - vx, hb, ?_⟩
        rw [Sym2.eq_swap]; have : vx + (ux - vx) = ux := by abel
        rw [this]
      · dsimp only at hu hv h02; subst hu hv
        rcases h02 with ⟨c, hc, hcc⟩ | ⟨p, hp, hsum⟩
        · right; right; left; refine ⟨ux, c, hc, ?_⟩
          have : ux + (c + c) = vx := by rw [← hcc]; abel
          rw [this]
        · right; right; right; refine ⟨ux, p, hp, ?_⟩
          have : ux + sym2Sum p = vx := by rw [← hsum]; abel
          rw [this]
      · dsimp only at hu hv h02; subst hu hv
        rcases h02 with ⟨c, hc, hcc⟩ | ⟨p, hp, hsum⟩
        · right; right; left; refine ⟨vx, c, hc, ?_⟩
          rw [Sym2.eq_swap]
          have : vx + (c + c) = ux := by rw [← hcc]; abel
          rw [this]
        · right; right; right; refine ⟨vx, p, hp, ?_⟩
          rw [Sym2.eq_swap]
          have : vx + sym2Sum p = ux := by rw [← hsum]; abel
          rw [this]
    · rintro (⟨x, a, ha, heq⟩ | ⟨y, b, hb, heq⟩ | ⟨x, c, hc, heq⟩ | ⟨x, p, hp, heq⟩)
      · rw [← heq]
        left; exact ⟨rfl, rfl, by dsimp only; simpa [add_sub_cancel_left] using ha⟩
      · rw [← heq]
        right; right; left; exact ⟨rfl, rfl, by dsimp only; simpa [add_sub_cancel_left] using hb⟩
      · rw [← heq]
        right; right; right; right; left
        exact ⟨rfl, rfl, Or.inl ⟨c, hc, by dsimp only; abel⟩⟩
      · rw [← heq]
        right; right; right; right; left
        exact ⟨rfl, rfl, Or.inr ⟨p, hp, by dsimp only; abel⟩⟩
  have hD_02rc : Disjoint S02r S02c := by
    rw [Finset.disjoint_left]
    intro e hr hc
    dsimp only [S02r, S02c] at hr hc
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Prod.exists, Subtype.exists] at hr hc
    obtain ⟨x₁, c, hcA, rfl⟩ := hr
    obtain ⟨x₂, p, hpM, heq⟩ := hc
    dsimp only [E02_ch, E02_rs] at heq
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hx : x₂ = x₁ := (Prod.ext_iff.1 h1).2
      have hs : x₂ + sym2Sum p = x₁ + (c + c) := (Prod.ext_iff.1 h2).2
      subst hx
      exact sym2Sum_not_twoA hM_sub hM_uniq hpM hcA (add_left_cancel hs)
    · exfalso; have h02 := (Prod.ext_iff.1 h1).1; simp at h02
  have hD_12_02 : Disjoint S12 (S02r ∪ S02c) := by
    rw [Finset.disjoint_left]
    intro e h12 h02
    dsimp only [S12, S02r, S02c] at h12 h02
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, Prod.exists,
      Subtype.exists] at h12 h02
    obtain ⟨y, b, _, rfl⟩ := h12
    rcases h02 with ⟨x, c, _, heq⟩ | ⟨x, p, _, heq⟩
    · dsimp only [E02_rs, E12] at heq
      rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd (Prod.ext_iff.1 h1).1 (by simp)
    · dsimp only [E02_ch, E12] at heq
      rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd (Prod.ext_iff.1 h1).1 (by simp)
  have hD_01_rest : Disjoint S01 (S12 ∪ (S02r ∪ S02c)) := by
    rw [Finset.disjoint_left]
    intro e h01 hrest
    dsimp only [S01, S12, S02r, S02c] at h01 hrest
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, Prod.exists,
      Subtype.exists] at h01 hrest
    obtain ⟨x, a, _, rfl⟩ := h01
    rcases hrest with ⟨y, b, _, heq⟩ | ⟨x', c, _, heq⟩ | ⟨x', p, _, heq⟩
    · dsimp only [E12, E01] at heq
      rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (Prod.ext_iff.1 h1).1 (by simp)
      · exact absurd (Prod.ext_iff.1 h2).1 (by simp)
    · dsimp only [E02_rs, E01] at heq
      rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (Prod.ext_iff.1 h2).1 (by simp)
      · exact absurd (Prod.ext_iff.1 h1).1 (by simp)
    · dsimp only [E02_ch, E01] at heq
      rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (Prod.ext_iff.1 h2).1 (by simp)
      · exact absurd (Prod.ext_iff.1 h1).1 (by simp)
  have hCard : H.edgeFinset.card = 3 * Fintype.card G * A.card + Fintype.card G * M.card := by
    rw [hEdgeEq, Finset.card_union_of_disjoint hD_01_rest, Finset.card_union_of_disjoint hD_12_02,
      Finset.card_union_of_disjoint hD_02rc]
    simp only [S01, S12, S02r, S02c, Finset.card_map, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe]
    ring
  have hAdm : IsAdmissibleOn 3 H := by
    have hBounds : ∀ e ∈ H.edgeFinset,
        1 ≤ (trianglesContaining H e).card ∧ (trianglesContaining H e).card ≤ 2 := by
      intro e he
      rw [hEdgeEq] at he
      dsimp only [S01, S12, S02r, S02c] at he
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, Prod.exists,
        Subtype.exists, E01, E12, E02_rs, E02_ch, Function.Embedding.coeFn_mk] at he
      rcases he with ⟨x, a, ha, rfl⟩ | ⟨y, b, hb, rfl⟩ | ⟨x, c, hc, rfl⟩ | ⟨x, p, hp, rfl⟩
      · have hadj : H.Adj (0, x) (1, x + a) := by
          left; refine ⟨rfl, rfl, ?_⟩
          dsimp only; simpa [add_sub_cancel_left] using ha
        rw [card_trianglesContaining_eq_card_commonNeighbors H hadj]
        exact rsChordGraph_common_01 A hAP M hM_match hM_uniq x ha
      · have hadj : H.Adj (1, y) (2, y + b) := by
          right; right; left; refine ⟨rfl, rfl, ?_⟩
          dsimp only; simpa [add_sub_cancel_left] using hb
        rw [card_trianglesContaining_eq_card_commonNeighbors H hadj]
        exact rsChordGraph_common_12 A hAP M hM_match hM_uniq y hb
      · have hadj : H.Adj (0, x) (2, x + (c + c)) := by
          right; right; right; right; left
          exact ⟨rfl, rfl, Or.inl ⟨c, hc, by dsimp only; abel⟩⟩
        rw [card_trianglesContaining_eq_card_commonNeighbors H hadj]
        dsimp only [H]
        rw [rsChordGraph_common_02_rs A hAP M x hc]
        omega
      · have hadj : H.Adj (0, x) (2, x + sym2Sum p) := by
          right; right; right; right; left
          exact ⟨rfl, rfl, Or.inr ⟨p, hp, by dsimp only; abel⟩⟩
        rw [card_trianglesContaining_eq_card_commonNeighbors H hadj]
        dsimp only [H]
        rw [rsChordGraph_common_02_ch A M hM_sub hM_uniq x hp]
        omega
    exact ⟨fun e he => Finset.card_pos.1 (hBounds e he).1, fun e he => (hBounds e he).2⟩
  have hCardProd : Fintype.card (Fin 3 × G) = 3 * Fintype.card G := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hLeF : 3 * Fintype.card G * A.card + Fintype.card G * M.card ≤ F (3 * Fintype.card G) 3 := by
    rw [← hCard]
    exact card_le_F_of_emb hAdm (Fintype.equivFinOfCardEq hCardProd).toEmbedding
  exact ⟨hAdm, hCard, hLeF⟩

end RSChordOverlay

section BehrendSphereUniqueSum

private lemma vecNormSq_eq_zero_iff {d : ℕ} {v : Fin d → ℤ} :
    vecNormSq v = 0 ↔ v = 0 := by
  unfold vecNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))]
  simp [funext_iff]

theorem single_sphere_behrend_unique_sum {d : ℕ} {R : ℤ} {a₁ a₂ b₁ b₂ : Fin d → ℤ}
    (ha₁ : vecNormSq a₁ = R) (ha₂ : vecNormSq a₂ = R)
    (hb₁ : vecNormSq b₁ = R) (hb₂ : vecNormSq b₂ = R)
    (hdist : vecNormSq (a₁ - a₂) = 2)
    (hsum : b₁ + b₂ = a₁ + a₂) :
    (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁) := by
  have hcoord : ∀ i : Fin d, b₁ i + b₂ i = a₁ i + a₂ i := fun i => congrFun hsum i
  have hParallelogram : ∀ x y : Fin d → ℤ,
      vecNormSq (x + y) + vecNormSq (x - y) = 2 * vecNormSq x + 2 * vecNormSq y := by
    intro x y
    simp only [vecNormSq, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hb_diff : vecNormSq (b₁ - b₂) = 2 := by
    have hb := hParallelogram b₁ b₂
    have ha := hParallelogram a₁ a₂
    rw [hb₁, hb₂, hsum] at hb
    rw [ha₁, ha₂, hdist] at ha
    linarith
  have hSumSq_eq :
      vecNormSq (b₁ - a₁) + vecNormSq (b₁ - a₂) = vecNormSq (b₁ - b₂) := by
    simp only [vecNormSq, Pi.sub_apply, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin d,
        (b₁ i - a₁ i) ^ 2 + (b₁ i - a₂ i) ^ 2 =
          a₁ i ^ 2 + a₂ i ^ 2 - 2 * (b₁ i * b₂ i) := by
      intro i
      have hai : a₁ i = b₁ i + b₂ i - a₂ i := by linarith [hcoord i]
      rw [hai]; ring
    have h2 : ∑ i : Fin d, (a₁ i ^ 2 + a₂ i ^ 2 - 2 * (b₁ i * b₂ i)) =
        vecNormSq a₁ + vecNormSq a₂ - 2 * ∑ i : Fin d, b₁ i * b₂ i := by
      simp only [vecNormSq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have h3 : ∑ i : Fin d, (b₁ i - b₂ i) ^ 2 =
        vecNormSq b₁ + vecNormSq b₂ - 2 * ∑ i : Fin d, b₁ i * b₂ i := by
      simp only [vecNormSq]
      calc ∑ i : Fin d, (b₁ i - b₂ i) ^ 2
          = ∑ i : Fin d, (b₁ i ^ 2 + b₂ i ^ 2 - 2 * (b₁ i * b₂ i)) :=
            Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ i : Fin d, b₁ i ^ 2 + ∑ i : Fin d, b₂ i ^ 2 - 2 * ∑ i : Fin d, b₁ i * b₂ i := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    calc ∑ i : Fin d, ((b₁ i - a₁ i) ^ 2 + (b₁ i - a₂ i) ^ 2)
        = ∑ i : Fin d, (a₁ i ^ 2 + a₂ i ^ 2 - 2 * (b₁ i * b₂ i)) := Finset.sum_congr rfl (fun i _ => h1 i)
      _ = vecNormSq a₁ + vecNormSq a₂ - 2 * ∑ i : Fin d, b₁ i * b₂ i := h2
      _ = vecNormSq b₁ + vecNormSq b₂ - 2 * ∑ i : Fin d, b₁ i * b₂ i := by rw [ha₁, ha₂, hb₁, hb₂]
      _ = ∑ i : Fin d, (b₁ i - b₂ i) ^ 2 := h3.symm
  have hEven1 : vecNormSq (b₁ - a₁) = 2 * (R - ∑ i : Fin d, b₁ i * a₁ i) := by
    simp only [vecNormSq, Pi.sub_apply]
    calc ∑ i : Fin d, (b₁ i - a₁ i) ^ 2
        = ∑ i : Fin d, (b₁ i ^ 2 + a₁ i ^ 2 - 2 * (b₁ i * a₁ i)) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = vecNormSq b₁ + vecNormSq a₁ - 2 * ∑ i : Fin d, b₁ i * a₁ i := by
          simp only [vecNormSq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * (R - ∑ i : Fin d, b₁ i * a₁ i) := by rw [hb₁, ha₁]; ring
  have hEven2 : vecNormSq (b₁ - a₂) = 2 * (R - ∑ i : Fin d, b₁ i * a₂ i) := by
    simp only [vecNormSq, Pi.sub_apply]
    calc ∑ i : Fin d, (b₁ i - a₂ i) ^ 2
        = ∑ i : Fin d, (b₁ i ^ 2 + a₂ i ^ 2 - 2 * (b₁ i * a₂ i)) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = vecNormSq b₁ + vecNormSq a₂ - 2 * ∑ i : Fin d, b₁ i * a₂ i := by
          simp only [vecNormSq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * (R - ∑ i : Fin d, b₁ i * a₂ i) := by rw [hb₁, ha₂]; ring
  have hNonneg1 : 0 ≤ vecNormSq (b₁ - a₁) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hNonneg2 : 0 ≤ vecNormSq (b₁ - a₂) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hZero : vecNormSq (b₁ - a₁) = 0 ∨ vecNormSq (b₁ - a₂) = 0 := by omega
  rcases hZero with hz1 | hz2
  · left
    have hb1_eq : b₁ = a₁ := sub_eq_zero.1 (vecNormSq_eq_zero_iff.1 hz1)
    have hb2_eq : b₂ = a₂ := by
      rw [hb1_eq] at hsum
      exact add_left_cancel hsum
    exact ⟨hb1_eq, hb2_eq⟩
  · right
    have hb1_eq : b₁ = a₂ := sub_eq_zero.1 (vecNormSq_eq_zero_iff.1 hz2)
    have hb2_eq : b₂ = a₁ := by
      rw [hb1_eq, add_comm a₁ a₂] at hsum
      exact add_left_cancel hsum
    exact ⟨hb1_eq, hb2_eq⟩

end BehrendSphereUniqueSum

section GuardedFiberPersistence

theorem guarded_fiber_unique_sum_persistence {M p : ℕ} [NeZero M] [NeZero p]
    (B : Finset (ZMod M)) (hB : IsThreeAPFree B)
    (c : ZMod M → ℤ) (L : ℕ)
    (Ffib : ZMod M → Finset (ZMod p))
    (hBounds : ∀ w ∈ B, 0 ≤ c w ∧ c w + (L : ℤ) < (p : ℤ))
    (hFib : ∀ w ∈ B, ∀ u ∈ Ffib w,
      ∃ u_z : ℤ, c w ≤ u_z ∧ u_z ≤ c w + (L : ℤ) ∧ (u_z : ZMod p) = u)
    (hGuard : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, y + z ≠ x + x →
      ∀ k ∈ ({(-1 : ℤ), 0, 1} : Finset ℤ),
        (2 : ℤ) * (L : ℤ) < |c y + c z - 2 * c x - k * (p : ℤ)|) :
    let A : Finset (ZMod p) := B.biUnion Ffib
    ∀ x ∈ B, ∀ a₁ ∈ Ffib x, ∀ a₂ ∈ Ffib x, ∀ a' ∈ A, ∀ b' ∈ A,
      a' + b' = a₁ + a₂ → a' ∈ Ffib x ∧ b' ∈ Ffib x := by
  intro A x hx a₁ ha₁ a₂ ha₂ a' ha' b' hb' hSum
  rw [Finset.mem_biUnion] at ha' hb'
  obtain ⟨y, hyB, ha'_mem⟩ := ha'
  obtain ⟨z, hzB, hb'_mem⟩ := hb'
  obtain ⟨a₁_z, ha₁_lo, ha₁_hi, ha₁_eq⟩ := hFib x hx a₁ ha₁
  obtain ⟨a₂_z, ha₂_lo, ha₂_hi, ha₂_eq⟩ := hFib x hx a₂ ha₂
  obtain ⟨a'_z, ha'_lo, ha'_hi, ha'_eq⟩ := hFib y hyB a' ha'_mem
  obtain ⟨b'_z, hb'_lo, hb'_hi, hb'_eq⟩ := hFib z hzB b' hb'_mem
  have hMod : ((a'_z + b'_z : ℤ) : ZMod p) = ((a₁_z + a₂_z : ℤ) : ZMod p) := by
    push_cast
    rw [ha'_eq, hb'_eq, ha₁_eq, ha₂_eq, hSum]
  have hDvd : (p : ℤ) ∣ (a'_z + b'_z) - (a₁_z + a₂_z) := by
    simpa [sub_eq_add_neg] using
      (ZMod.intCast_eq_intCast_iff_dvd_sub (a₁_z + a₂_z) (a'_z + b'_z) p).1 hMod.symm
  obtain ⟨k, hk⟩ := hDvd
  have hk_mul : (a'_z + b'_z) - (a₁_z + a₂_z) = k * (p : ℤ) := by
    rw [hk, mul_comm]
  have hxB := hBounds x hx
  have hyB_bd := hBounds y hyB
  have hzB_bd := hBounds z hzB
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hRange_lo : -2 * (p : ℤ) < k * (p : ℤ) := by
    rw [← hk_mul]; omega
  have hRange_hi : k * (p : ℤ) < 2 * (p : ℤ) := by
    rw [← hk_mul]; omega
  have hk_gt : -2 < k := by
    by_contra hle
    have hk_le : k ≤ -2 := Int.not_lt.1 hle
    have : k * (p : ℤ) ≤ -2 * (p : ℤ) := mul_le_mul_of_nonneg_right hk_le hp_pos.le
    omega
  have hk_lt : k < 2 := by
    by_contra hge
    have hk_ge : 2 ≤ k := Int.not_lt.1 hge
    have : 2 * (p : ℤ) ≤ k * (p : ℤ) := mul_le_mul_of_nonneg_right hk_ge hp_pos.le
    omega
  have hk_mem : k ∈ ({(-1 : ℤ), 0, 1} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hAbs_le : |c y + c z - 2 * c x - k * (p : ℤ)| ≤ (2 : ℤ) * (L : ℤ) := by
    have hEq_diff :
        c y + c z - 2 * c x - k * (p : ℤ) =
          (a₁_z - c x) + (a₂_z - c x) - (a'_z - c y) - (b'_z - c z) := by
      rw [← hk_mul]; ring
    rw [hEq_diff, abs_le]
    constructor <;> omega
  have hyz_eq : y + z = x + x := by
    by_contra hne
    have hStrict := hGuard x hx y hyB z hzB hne k hk_mem
    omega
  obtain ⟨hyz, hzx⟩ := hB y hyB z hzB x hx hyz_eq
  have hy_eq_x : y = x := hyz.trans hzx
  exact ⟨hy_eq_x ▸ ha'_mem, hzx ▸ hb'_mem⟩

end GuardedFiberPersistence

end Erdos600GlobalExtremality
