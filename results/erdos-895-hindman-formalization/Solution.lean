module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Compactness
public import MillikenTaylor
public import TriangleGadget

/-!
# Solution: Complete Unconditional Lean 4 Formalization of `Erdos895.erdos_895.variants.hindman`

Proves the triangle-free (`m = 3`) arbitrary finite-dimensional independent finite-sums theorem
(established in greater generality for all `K_m`-free graphs by Łuczak, Rödl, and Schoen,
*Discrete Math.* 181, 1998, Theorem 5; corroborated in Gunderson et al., *JCTA* 103(2), 2003, §2)
with zero staged hypotheses, discharging Infinite Milliken–Taylor from Mathlib ultrafilter
compactness (`MillikenTaylor.lean`), binary block-sum encoding and a recursive closed-form
transitive-triangle gadget (`TriangleGadget.lean`), and Tychonoff compactness (`Compactness.lean`).
-/

@[expose] public section

open Filter

namespace Erdos895

theorem erdos_895.variants.hindman :
    ∀ k : ℕ, ∀ᶠ n in atTop, ∀ G : SimpleGraph (Set.Icc 1 n), G.CliqueFree 3 →
      ∃ a : Fin k → ℕ, StrictMono a ∧ ∃ I : Set (Set.Icc 1 n), G.IsIndepSet I ∧
        Subtype.val '' I = {m | ∃ S : Finset (Fin k), S.Nonempty ∧ m = ∑ i ∈ S, a i} := by
  intro k
  apply Erdos895Proof.compactness_to_infinite_graph k
  intro G hG
  obtain ⟨B, P, hB_ne, hB_ord, hB_hom⟩ := Erdos895Proof.iterated_milliken_taylor k G
  obtain ⟨hmono, hpos, hsum⟩ := Erdos895Proof.binary_block_sums_properties k B hB_ne hB_ord
  refine ⟨fun i : Fin k => ∑ x ∈ B i.val, 2 ^ x, hmono, hpos, ?_⟩
  intro S T hS hT hST hadj
  obtain ⟨r, hr2, hrk, c, A, hc_red, hA_fu, hA_ord, hS_eq, hT_eq⟩ :=
    Erdos895Proof.subset_pair_run_compression k B hB_ne hB_ord S T hS hT hST
  rw [hsum S, hsum T, hS_eq, hT_eq] at hadj
  have hP : P r c := (hB_hom r hr2 hrk A hA_fu hA_ord c).mp hadj
  exact Erdos895Proof.reduced_pattern_forces_triangle G hG r hr2 B hB_ne hB_ord c hc_red
    (fun A' hA'_fu hA'_ord => (hB_hom r hr2 hrk A' hA'_fu hA'_ord c).mpr hP)

end Erdos895
