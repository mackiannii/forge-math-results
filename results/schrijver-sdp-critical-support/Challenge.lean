module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Challenge: Critical Supports in the Trace-One Schrijver Semidefinite Program

Formal problem specification for the Chung–Richardson critical-support decomposition
conjecture (Chung & Richardson, *Weighted Laplacians and the Sigma Function of a Graph*,
Conjecture 5.7; restated in Liu & Yuan, `arXiv:2612.01591v1`, Conjecture 2.8), together with:
1. `SchrijverCritical.verified_disproof`: full refutation `¬ TargetConjecture` via the
   6-vertex, 10-edge witness `overline{P_6}`.
2. `SchrijverCritical.verified_partial`: the strict partial breakthrough on the 6-vertex witness
   (including failure of complete positivity).
3. `SchrijverCritical.cp_optimal_eq_13_14`: the completely positive optimal-face entry identity
   `X 1 3 = X 1 4`.
4. `SchrijverCritical.family_obstruction`: infinite obstruction family showing every 3-colorable
   finite graph containing the 10-edge witness as a subgraph admits an optimal matrix of value 3
   with no critical-support decomposition.
-/

@[expose] public section

noncomputable section

/-- A real `n × n` matrix is symmetric positive semidefinite if it is symmetric
and satisfies `xᵀ B x ≥ 0` for every vector `x : Fin n → ℝ`. -/
def IsSymmPosSemidef {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, B i j = B j i) ∧
  (∀ x : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j)

/-- Feasibility in the trace-one Schrijver semidefinite program for `ϑ'(Gᶜ)`:
`B` is symmetric positive semidefinite, entrywise nonnegative, has trace `1`,
and vanishes on all non-edges of `G` (equivalently, all edges of `Gᶜ`). -/
def IsSchrijverFeasible {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSymmPosSemidef B ∧
  (∀ i j : Fin n, 0 ≤ B i j) ∧
  (∑ i : Fin n, B i i = 1) ∧
  (∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → B i j = 0)

/-- Objective value `⟨J, B⟩ = ∑_{i, j} B_{i, j}` of the trace-one Schrijver program. -/
def schrijverObj {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, B i j

/-- `B` is an optimal matrix in the trace-one Schrijver program for `ϑ'(Gᶜ)`. -/
def IsOptimalSchrijver {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSchrijverFeasible G B ∧
  ∀ B' : Matrix (Fin n) (Fin n) ℝ,
    IsSchrijverFeasible G B' → schrijverObj B' ≤ schrijverObj B

/-- `v` equals the optimal value `σ(G) = ϑ'(Gᶜ)` of the trace-one Schrijver program for `G`,
expressed as the least upper bound of `schrijverObj` over all feasible matrices. -/
def IsSchrijverValue {n : ℕ} (G : SimpleGraph (Fin n)) (v : ℝ) : Prop :=
  (∀ X : Matrix (Fin n) (Fin n) ℝ, IsSchrijverFeasible G X → schrijverObj X ≤ v) ∧
  (∀ c : ℝ,
    (∀ X : Matrix (Fin n) (Fin n) ℝ, IsSchrijverFeasible G X → schrijverObj X ≤ c) →
    v ≤ c)

/-- The edge support graph `H_B` of a matrix `B`, whose edges are the distinct pairs `{u, v}`
with nonzero off-diagonal entry in `B`. -/
def edgeSupportGraph {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => B u v ≠ 0)

/-- The graph obtained from `H` by deleting the undirected edge `{u, v}`. -/
def deleteEdge {n : ℕ} (H : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b : Fin n => H.Adj a b ∧ ¬ (a = u ∧ b = v) ∧ ¬ (a = v ∧ b = u))

/-- A subgraph `H` of `G` is `σ(G)`-critical if `σ(H) = σ(G)` and deleting any edge of `H`
strictly decreases `σ` (where `σ(H) = ϑ'(Hᶜ)`). -/
def IsSigmaCritical {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  (∀ u v : Fin n, H.Adj u v → G.Adj u v) ∧
  ∃ v : ℝ,
    IsSchrijverValue G v ∧
    IsSchrijverValue H v ∧
    ∀ u w : Fin n, H.Adj u w →
      ∃ c : ℝ, c < v ∧
        ∀ X : Matrix (Fin n) (Fin n) ℝ,
          IsSchrijverFeasible (deleteEdge H u w) X → schrijverObj X ≤ c

/-- Conjecture 2.8 (Chung and Richardson [6, Conjecture 5.7]):
For every graph `G` and every optimal matrix `B` in the trace-one Schrijver program for `ϑ'(Gᶜ)`,
there exist optimal matrices `B_1, …, B_k` for the same program and nonnegative coefficients
`λ_1, …, λ_k` with `∑ i, λ_i = 1` such that `B = ∑ i, λ_i B_i` and the edge support graph
`H_{B_i}` is a `σ(G)`-critical subgraph of `G` for every `i`. -/
def TargetConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ),
    IsOptimalSchrijver G B →
    ∃ (k : ℕ) (Bs : Fin k → Matrix (Fin n) (Fin n) ℝ) (lam : Fin k → ℝ),
      (∀ i : Fin k, IsOptimalSchrijver G (Bs i)) ∧
      (∀ i : Fin k, 0 ≤ lam i) ∧
      (∑ i : Fin k, lam i = 1) ∧
      (∀ u v : Fin n, B u v = ∑ i : Fin k, lam i * Bs i u v) ∧
      (∀ i : Fin k, IsSigmaCritical G (edgeSupportGraph (Bs i)))

-- [Strict Partial Breakthrough Statement — NOT a full solve of TargetConjecture]
abbrev PartialBreakthrough : Prop :=
  ∃ (G : SimpleGraph (Fin 6)) (B : Matrix (Fin 6) (Fin 6) ℝ),
    IsOptimalSchrijver G B ∧
    schrijverObj B = 3 ∧
    edgeSupportGraph B = G ∧
    G.Adj 0 3 ∧
    IsSchrijverValue G 3 ∧
    IsSchrijverValue (deleteEdge G 0 3) 3 ∧
    ¬ IsSigmaCritical G (edgeSupportGraph B) ∧
    ¬ (∃ (k : ℕ) (x : Fin k → Fin 6 → ℝ),
      (∀ l i, 0 ≤ x l i) ∧
      ∀ i j, B i j = ∑ l : Fin k, x l i * x l j)

namespace SchrijverCritical

/-- The nonzero off-diagonal positions in the six-vertex witness. -/
def witnessEdge (i j : Fin 6) : Prop := i ≠ j ∧
  ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
     (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨
     (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
     (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
     (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4))

/-- The conclusion of the Chung–Richardson conjecture at the specified matrix. -/
def CriticalDecomposition {m : ℕ} (K : SimpleGraph (Fin m)) (B : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ (k : ℕ) (X : Fin k → Matrix (Fin m) (Fin m) ℝ) (a : Fin k → ℝ),
    (∀ i, IsOptimalSchrijver K (X i)) ∧ (∀ i, 0 ≤ a i) ∧ (∑ i, a i = 1) ∧
    (∀ u v, B u v = ∑ i, a i * X i u v) ∧ (∀ i, IsSigmaCritical K (edgeSupportGraph (X i)))

/-- Refutation of Chung–Richardson Conjecture 5.7 (Liu–Yuan Conjecture 2.8) via the
6-vertex, 10-edge witness `overline{P_6}`. -/
theorem verified_disproof : ¬ TargetConjecture := by
  sorry

/-- Strict partial breakthrough on the 6-vertex witness `overline{P_6}`, including
non-membership in the completely positive cone. -/
theorem verified_partial : PartialBreakthrough := by
  sorry

/-- Every completely positive optimal matrix for the 6-vertex, 10-edge witness `overline{P_6}`
satisfies `X 1 3 = X 1 4`. -/
theorem cp_optimal_eq_13_14
    (G : SimpleGraph (Fin 6))
    (hG : ∀ i j : Fin 6,
      G.Adj i j ↔ i ≠ j ∧
        ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
           (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨
           (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
           (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
           (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)))
    (X : Matrix (Fin 6) (Fin 6) ℝ)
    (hXf : IsSchrijverFeasible G X)
    (hXo : schrijverObj X = 3)
    (k : ℕ) (x : Fin k → Fin 6 → ℝ)
    (hx_nn : ∀ l i, 0 ≤ x l i)
    (hX_cp : ∀ i j, X i j = ∑ l : Fin k, x l i * x l j) :
    X 1 3 = X 1 4 := by
  sorry

/-- Every 3-colorable graph containing the complement of `P₆` has a Schrijver
optimizer of value 3 which admits no critical-support decomposition. -/
theorem family_obstruction {m : ℕ} (K : SimpleGraph (Fin m)) (e : Fin 6 ↪ Fin m)
    (contains : ∀ i j, witnessEdge i j → K.Adj (e i) (e j))
    (c : Fin m → Fin 3) (hc : ∀ i j, K.Adj i j → c i ≠ c j) :
    ∃ B, IsOptimalSchrijver K B ∧ schrijverObj B = 3 ∧ ¬ CriticalDecomposition K B := by
  sorry

end SchrijverCritical

end

end
