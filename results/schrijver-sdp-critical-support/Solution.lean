module

public import SchrijverCritical.Defs
public import SchrijverCritical.Partial
public import SchrijverCritical.Full
public import SchrijverCritical.Family

/-!
# Solution: Critical Supports in the Trace-One Schrijver Semidefinite Program

Re-exports the verified proof modules in `SchrijverCritical.*` without importing
`Challenge`. All four target theorems (`SchrijverCritical.verified_disproof`,
`SchrijverCritical.verified_partial`, `SchrijverCritical.cp_optimal_eq_13_14`, and
`SchrijverCritical.family_obstruction`) compile with `warningAsError = true` and
`autoImplicit = false` using only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/
