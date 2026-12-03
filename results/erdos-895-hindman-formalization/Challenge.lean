module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Challenge: Erdős Problem #895 (Finite-Dimensional Independent Hindman Set Variant)

Exact formal statement of `Erdos895.erdos_895.variants.hindman` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/895.lean`).

## Historical Attribution (Prior Art — Not an Open Conjecture)
- **Finite-dimensional theorem (established 1998):** T. Łuczak, V. Rödl, and T. Schoen,
  *Independent finite sums in graphs defined on the natural numbers*, Discrete Mathematics
  181 (1998), 289–294, Theorem 5 (`doi:10.1016/S0012-365X(97)00064-2`), proved the strictly
  stronger theorem for all `K_m`-free graphs (`m ≥ 3`); corroborated in D. S. Gunderson,
  I. Leader, H. J. Prömel, and V. Rödl, *Independent Deuber sets in graphs on the natural
  numbers*, J. Combin. Theory Ser. A 103(2) (2003), 305–322, Section 2
  (`doi:10.1016/S0097-3165(03)00100-6`).
- **Infinite-dimensional variant (false, 1997):** W. A. Deuber, D. S. Gunderson, N. Hindman,
  and D. Strauss, *Independent finite sums for K_m-free graphs*, J. Combin. Theory Ser. A
  78(2) (1997), 171–198 (`doi:10.1006/jcta.1996.2760`), constructed a triangle-free graph on
  `ℤ⁺` containing no infinite independent finite-sums set `FS(A)`.
-/

@[expose] public section

open Filter

namespace Erdos895

/-- Every sufficiently large triangle-free graph on `{1, ..., n}` contains a `k`-generator
independent finite-sums (Hindman) set `{∑_{i ∈ S} a_i : ∅ ≠ S ⊆ Fin k}` for strictly
increasing positive integers `a_1 < ... < a_k`. -/
theorem erdos_895.variants.hindman :
    ∀ k : ℕ, ∀ᶠ n in atTop, ∀ G : SimpleGraph (Set.Icc 1 n), G.CliqueFree 3 →
      ∃ a : Fin k → ℕ, StrictMono a ∧ ∃ I : Set (Set.Icc 1 n), G.IsIndepSet I ∧
        Subtype.val '' I = {m | ∃ S : Finset (Fin k), S.Nonempty ∧ m = ∑ i ∈ S, a i} := by
  sorry

end Erdos895
