module

public import SharpAdj.BestConstant

/-!
# Solution: Exact Optimal Weighted Adjunction Constant `d / (s + d - 1)` for All `1 ≤ d ≤ s`

Re-exports the verified proof modules in `SharpAdj.*` without importing `Challenge`.
All main theorems (`Sharp.factor_dichotomy`, `Sharp.theorem_from_GKLO`,
`Sharp.indexed_counterexamples`, `Sharp.exponential_bound_iff`, `Sharp.best_constant`)
use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
taking published external theorems (`Sharp.Tile.CompleteDesignExistence` and Lemma 7.9)
explicitly as theorem premises.
-/
