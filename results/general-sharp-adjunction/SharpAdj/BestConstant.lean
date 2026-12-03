module

public import SharpAdj.SharpConsequences

@[expose] public section

namespace Sharp

/-- The factor d/(s+d−1) is the largest uniformly valid constant. The two premises are the
external results used here: complete-host hypergraph designs and the known adjunction lower bound. -/
theorem best_constant (design : Tile.CompleteDesignExistence) (s d : ℕ) (hd : 1≤d) (hds : d≤s)
    (lower : BoundAt s d ((d : ℝ)/(s+d-1 : ℕ))) :
    IsGreatest {b : ℝ | BoundAt s d b} ((d : ℝ)/(s+d-1 : ℕ)) := by
  refine ⟨lower,?_⟩
  intro b hb
  obtain ⟨V,fi,de,A,D,hu,hc,hp,hr⟩ := theorem_from_GKLO design s d hd hds
  rw [←hr]
  exact (le_div_iff₀ hp).mpr (hb V fi de A D hu hc)

end Sharp

end
