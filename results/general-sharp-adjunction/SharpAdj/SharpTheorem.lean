module

public import SharpAdj.Endpoints
public import SharpAdj.TileCount
public import SharpAdj.DesignInput

@[expose] public section

noncomputable section
namespace Sharp

def WitnessOn (V : Type) [Fintype V] [DecidableEq V] (s d : ℕ) : Prop :=
  ∃ (A : Finset (Finset V)) (D : Finset V), (∀ L ∈ A, L.card = s) ∧ D.card = d ∧
    0 < weight s A ∧ weight s (insert D A) / weight s A = (d : ℚ) / (s+d-1 : ℕ)

def Attains (s d : ℕ) : Prop := ∃ (V : Type) (f : Fintype V) (q : DecidableEq V), @WitnessOn V f q s d

/-- The only external existence input here is a partition of the complete uniform hypergraph. -/
def PatternPartitions : Prop := ∀ (r d : ℕ), 2 ≤ r → 2 ≤ d → d ≤ r+1 →
  ∃ (n k : ℕ), r ≤ n ∧ 0 < k ∧ ∃ (e : Fin k → Tile.Vertex r d ↪ Fin n), Tile.Partition e

theorem universal_attainment (design : PatternPartitions) (s d : ℕ) (hd : 1 ≤ d) (hs : d ≤ s) : Attains s d := by
  classical
  by_cases h : d=1
  · subst d
    obtain ⟨A,D,hu,hc,ho,hn⟩ := singleton_endpoint s (by omega)
    refine ⟨Fin s,inferInstance,inferInstance,A,D,hu,hc,?_,?_⟩
    · rw [ho]; norm_num
    · simp [hn,ho,one_div]
  by_cases h₂ : s=2
  · subst s
    have he : d=2 := by omega
    subst d
    obtain ⟨A,D,hu,hc,hp,hw⟩ := binary_endpoint
    exact ⟨Fin 3 ⊕ Fin 2,inferInstance,inferInstance,A,D,hu,hc,hp,by simpa using hw⟩
  obtain ⟨r,rfl⟩ : ∃ r, s = r+1 := ⟨s-1,by omega⟩
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨n,k,hn,hk,e,hpart⟩ := design r d (by omega) hd₂ hs
  letI : NeZero d := ⟨by omega⟩
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let K := Tile.toData hpart (by simpa using hn)
  have hc : Fintype.card (Fin d) * K.bare.card = r*K.facet.card := by
    simpa [K,Tile.toData,Nat.mul_comm] using (Tile.counts hpart).symm
  obtain ⟨hpos,hratio⟩ := ratio_from_counts K (base_iff _) (adjoin_iff _) hc (Tile.facet_pos (e:=e)) (by simpa using (by omega : 0 < d))
  refine ⟨Fin n ⊕ Fin d,inferInstance,inferInstance,base K,markers (Fin n) (Fin d),uniform_base _,by simp [markers],hpos,?_⟩
  have he : r+1+d-1 = r+d := by omega
  simpa [he] using hratio

/-- Indexed lists and real-valued weights on the union of colors, in the source convention. -/
theorem indexed_attainment (design : PatternPartitions) (s d : ℕ) (hd : 1 ≤ d) (hs : d ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : List (Finset V)) (D : Finset V),
      (∀ L ∈ A, L.card = s) ∧ D.card = d ∧ 0 < indexedWeight s A ∧
      indexedWeight s (D :: A) / indexedWeight s A = (d : ℝ) / (s+d-1 : ℕ) := by
  obtain ⟨V,fi,de,A,D,hu,hc,hp,hw⟩ := universal_attainment design s d hd hs
  letI := fi
  letI := de
  refine ⟨V,fi,de,A.toList,D,?_,hc,?_,?_⟩
  · intro L hL
    exact hu L (by simpa using hL)
  · rw [indexed_weight_eq]; simp only [Finset.toList_toFinset]; exact_mod_cast hp
  · simp only [indexed_weight_eq,List.toFinset_cons,Finset.toList_toFinset, ← Rat.cast_div]
    rw [hw]
    simp only [Rat.cast_div,Rat.cast_natCast]

/-- Universal attainment with the complete-host case of GKLO as explicit mathematical input. -/
theorem theorem_from_GKLO (design : Tile.CompleteDesignExistence) (s d : ℕ) (hd : 1 ≤ d) (hs : d ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : List (Finset V)) (D : Finset V),
      (∀ L ∈ A, L.card = s) ∧ D.card = d ∧ 0 < indexedWeight s A ∧
      indexedWeight s (D :: A) / indexedWeight s A = (d : ℝ) / (s+d-1 : ℕ) :=
  indexed_attainment (fun r b hr hb _ => Tile.partitions_of_designs design r b hr hb) s d hd hs
end Sharp

end
