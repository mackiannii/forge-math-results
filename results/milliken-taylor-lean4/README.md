# Standalone Lean 4 Formalization of the Infinite Milliken–Taylor Theorem

Reusable, zero-dependency (stock Mathlib `v4.36.0` only) Lean 4.36.0 formalization of the **Infinite Milliken–Taylor Theorem** (K. R. Milliken, *J. Combin. Theory Ser. A* 18, 1975, 276–290; A. D. Taylor, *J. Combin. Theory Ser. A* 21, 1976, 137–146). An earlier historical revision of this library was verified under Lean `v4.28.0` / Mathlib `v4.28.0` before upgrading to Lean `v4.36.0`.

## Main Public Theorems

1. **`MillikenTaylor.milliken_taylor_canonical`**: For any $r \in \mathbb{N}$ and any finite coloring $\chi : (\mathrm{Fin}\, r \to \mathrm{Finset}\, \mathbb{N}) \to C$ (`[Fintype C]`), there exists a strictly ordered infinite sequence $B : \mathbb{N} \to \mathrm{Finset}\, \mathbb{N}$ of nonempty finite sets and a color $c \in C$ such that every strictly ordered $r$-tuple $A_0 < \dots < A_{r-1}$ of nonempty finite unions of blocks from $B$ satisfies $\chi(A) = c$.
2. **`MillikenTaylor.milliken_taylor`**: Relative refinement version: given any strictly ordered infinite sequence $B : \mathbb{N} \to \mathrm{Finset}\, \mathbb{N}$ of nonempty finite sets and any $r \ge 1$, refines $B$ to a strictly ordered infinite block-union subsequence $B'$ monochromatic on all ordered $r$-tuples from $\mathrm{FU}(B')$.

## Proof Method & Prior Formalization Context

- Builds on Mathlib's Ellis–Numakura compact-semigroup idempotent-ultrafilter infrastructure (`Mathlib.Combinatorics.Hindman`), extending from $1$-dimensional Hindman finite sums/unions to arbitrary $r$-dimensional ordered finite-union tuples via an idempotent tail ultrafilter on $(\mathrm{Finset}\, \mathbb{N}, \cup)$ and an inductive $r$-fold ultrafilter quantifier `Large`.
- Stock Mathlib `v4.36.0` formalizes Hindman's theorem (`Mathlib.Combinatorics.Hindman`) but does not include Milliken–Taylor.
- Completely decoupled from Erdős #895 or any graph theory imports, suitable for reuse in Ramsey theory and Mathlib upstreaming.

## Reproducible Verification

```bash
bash verify.sh
```
