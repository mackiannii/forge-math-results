module

public import SharpAdj.SharpTheorem
public import SharpAdj.Comparison

@[expose] public section

namespace Sharp

/-- Counterexamples to Allagan et al. Conjecture 8.3 at every integer pair with 3 ≤ d ≤ s,
conditional on the hypergraph design existence input to `theorem_from_GKLO`. -/
theorem indexed_counterexamples (design : Tile.CompleteDesignExistence) (s d : ℕ) (hd : 3≤d) (hds : d≤s) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : List (Finset V)) (D : Finset V),
      (∀ L ∈ A, L.card = s) ∧ D.card = d ∧ 0 < indexedWeight s A ∧
      indexedWeight s (D :: A) < (1-Real.exp (-(d/s : ℝ))) * indexedWeight s A := by
  obtain ⟨V,fi,de,A,D,hu,hc,hp,hr⟩ := theorem_from_GKLO design s d (by omega) hds
  letI := fi
  letI := de
  refine ⟨V,fi,de,A,D,hu,hc,hp,(div_lt_iff₀ hp).mp ?_⟩
  rw [hr]
  simp only [Nat.cast_sub (show 1≤s+d by omega),Nat.cast_add,Nat.cast_one]
  exact (factor_dichotomy s d (by omega) hds).1.mpr hd

/-- A factor works for every indexed family of uniform lists at these integer parameters. -/
def BoundAt (s d : ℕ) (b : ℝ) : Prop :=
  ∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : List (Finset V)) (D : Finset V),
    (∀ L ∈ A, L.card = s) → D.card = d → b * indexedWeight s A ≤ indexedWeight s (D :: A)

/-- The lower-bound premise is the inequality of Allagan et al. Lemma 7.9. -/
theorem exponential_bound_iff (design : Tile.CompleteDesignExistence) (s d : ℕ) (hd : 0<d) (hds : d≤s)
    (lower : BoundAt s d ((d : ℝ)/(s+d-1))) : BoundAt s d (1-Real.exp (-(d/s : ℝ))) ↔ d≤2 := by
  constructor
  · intro h
    by_contra! hlarge
    obtain ⟨V,fi,de,A,D,hu,hc,_,hb⟩ := indexed_counterexamples design s d (by omega) hds
    exact (not_lt_of_ge (h V fi de A D hu hc)) hb
  · intro hsmall V fi de A D hu hc
    letI := fi
    letI := de
    have hw : 0 ≤ indexedWeight s A := by
      classical
      unfold indexedWeight
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    exact (mul_le_mul_of_nonneg_right ((factor_dichotomy s d hd hds).2.mpr hsmall).le hw).trans
      (lower V fi de A D hu hc)

end Sharp

end
