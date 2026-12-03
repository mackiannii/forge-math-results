module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Erdos895Proof

open Filter Topology

theorem compactness_to_infinite_graph (k : ℕ)
    (hinf : ∀ G : SimpleGraph ℕ, G.CliqueFree 3 →
      ∃ a : Fin k → ℕ, StrictMono a ∧ (∀ i, 1 ≤ a i) ∧
        ∀ S T : Finset (Fin k), S.Nonempty → T.Nonempty → S ≠ T →
          ¬ G.Adj (∑ i ∈ S, a i) (∑ i ∈ T, a i)) :
    ∀ᶠ n in Filter.atTop, ∀ G : SimpleGraph (Set.Icc 1 n), G.CliqueFree 3 →
      ∃ a : Fin k → ℕ, StrictMono a ∧ ∃ I : Set (Set.Icc 1 n), G.IsIndepSet I ∧
        Subtype.val '' I = {m | ∃ S : Finset (Fin k), S.Nonempty ∧ m = ∑ i ∈ S, a i} := by
  classical
  by_contra hnot
  rw [Filter.eventually_atTop] at hnot
  push_neg at hnot
  let n : ℕ → ℕ := fun m => (hnot m).choose
  have hn_ge : ∀ m, m ≤ n m := fun m => (hnot m).choose_spec.1
  let Gseq : ∀ m, SimpleGraph (Set.Icc 1 (n m)) := fun m => (hnot m).choose_spec.2.choose
  have hGseq_cf : ∀ m, (Gseq m).CliqueFree 3 := fun m => (hnot m).choose_spec.2.choose_spec.1
  have hGseq_no : ∀ m (a : Fin k → ℕ), StrictMono a →
      ∀ I : Set (Set.Icc 1 (n m)), (Gseq m).IsIndepSet I →
        Subtype.val '' I ≠ {x | ∃ S : Finset (Fin k), S.Nonempty ∧ x = ∑ i ∈ S, a i} :=
    fun m => (hnot m).choose_spec.2.choose_spec.2
  let f : ℕ → (ℕ × ℕ → Bool) := fun m p =>
    decide (∃ (hx : p.1 ∈ Set.Icc 1 (n m)) (hy : p.2 ∈ Set.Icc 1 (n m)),
      (Gseq m).Adj ⟨p.1, hx⟩ ⟨p.2, hy⟩)
  have hf_true : ∀ m x y, f m (x, y) = true ↔
      ∃ (hx : x ∈ Set.Icc 1 (n m)) (hy : y ∈ Set.Icc 1 (n m)),
        (Gseq m).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro m x y
    simp [f]
  obtain ⟨g, -, hg_clust⟩ := isCompact_univ.exists_clusterPt (f := Filter.map f Filter.atTop)
    (Filter.le_principal_iff.mpr Filter.univ_mem)
  have happrox : ∀ (F : Finset (ℕ × ℕ)) (M : ℕ), ∃ m ≥ M, ∀ p ∈ F, f m p = g p := by
    intro F M
    let U : Set (ℕ × ℕ → Bool) := ⋂ p ∈ F, (fun h : ℕ × ℕ → Bool => h p) ⁻¹' {g p}
    have hU_open : IsOpen U := by
      refine isOpen_biInter_finset fun p _ => ?_
      exact (isOpen_discrete {g p}).preimage (continuous_apply p)
    have hgU : g ∈ U := by
      simp [U]
    have hU_mem : U ∈ 𝓝 g := hU_open.mem_nhds hgU
    have hV_mem : f '' Set.Ici M ∈ Filter.map f Filter.atTop :=
      Filter.mem_map.mpr (Filter.mem_of_superset (Filter.Ici_mem_atTop M)
        (Set.subset_preimage_image f (Set.Ici M)))
    haveI : Filter.NeBot (𝓝 g ⊓ Filter.map f Filter.atTop) := hg_clust
    obtain ⟨_, hmU, m, hmM, rfl⟩ := Filter.nonempty_of_mem (Filter.inter_mem_inf hU_mem hV_mem)
    refine ⟨m, hmM, fun p hp => ?_⟩
    have := Set.mem_iInter₂.mp hmU p hp
    simpa using this
  let G : SimpleGraph ℕ :=
    { Adj := fun x y => g (x, y) = true
      symm := by
        intro x y hxy
        obtain ⟨m, -, hm⟩ := happrox {(x, y), (y, x)} 0
        have hm1 : f m (x, y) = true := by
          rw [hm (x, y) (by simp), hxy]
        obtain ⟨hx, hy, hadj⟩ := (hf_true m x y).mp hm1
        have hm2 : f m (y, x) = true := (hf_true m y x).mpr ⟨hy, hx, (Gseq m).symm hadj⟩
        rw [← hm (y, x) (by simp), hm2]
      loopless := ⟨by
        intro x hxx
        obtain ⟨m, -, hm⟩ := happrox {(x, x)} 0
        have hm1 : f m (x, x) = true := by
          rw [hm (x, x) (by simp), hxx]
        obtain ⟨hx, hx', hadj⟩ := (hf_true m x x).mp hm1
        exact (Gseq m).loopless.irrefl ⟨x, hx⟩ hadj⟩ }
  have hG_cf : G.CliqueFree 3 := by
    intro t ⟨hclique, hcard⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    have gxy : g (x, y) = true := hclique (by simp) (by simp) hxy
    have gxz : g (x, z) = true := hclique (by simp) (by simp) hxz
    have gyz : g (y, z) = true := hclique (by simp) (by simp) hyz
    obtain ⟨m, -, hm⟩ := happrox {(x, y), (x, z), (y, z)} 0
    have fxy : f m (x, y) = true := by rw [hm (x, y) (by simp), gxy]
    have fxz : f m (x, z) = true := by rw [hm (x, z) (by simp), gxz]
    have fyz : f m (y, z) = true := by rw [hm (y, z) (by simp), gyz]
    obtain ⟨hx, hy, adj_xy⟩ := (hf_true m x y).mp fxy
    obtain ⟨hx', hz, adj_xz⟩ := (hf_true m x z).mp fxz
    obtain ⟨hy', hz', adj_yz⟩ := (hf_true m y z).mp fyz
    let vx : Set.Icc 1 (n m) := ⟨x, hx⟩
    let vy : Set.Icc 1 (n m) := ⟨y, hy⟩
    let vz : Set.Icc 1 (n m) := ⟨z, hz⟩
    have hvxy : vx ≠ vy := fun h => hxy (congrArg Subtype.val h)
    have hvxz : vx ≠ vz := fun h => hxz (congrArg Subtype.val h)
    have hvyz : vy ≠ vz := fun h => hyz (congrArg Subtype.val h)
    refine hGseq_cf m {vx, vy, vz} ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact adj_xy
      · exact adj_xz
      · exact (Gseq m).symm adj_xy
      · exact (huv rfl).elim
      · exact adj_yz
      · exact (Gseq m).symm adj_xz
      · exact (Gseq m).symm adj_yz
      · exact (huv rfl).elim
    · exact Finset.card_eq_three.mpr ⟨vx, vy, vz, hvxy, hvxz, hvyz, rfl⟩
  obtain ⟨a, ha_mono, ha_pos, ha_indep⟩ := hinf G hG_cf
  let M : ℕ := ∑ i : Fin k, a i
  let nonemptySubsets : Finset (Finset (Fin k)) :=
    (Finset.univ : Finset (Fin k)).powerset.filter Finset.Nonempty
  let sums : Finset ℕ := nonemptySubsets.image (fun S => ∑ i ∈ S, a i)
  obtain ⟨m, hmM, hm_eq⟩ := happrox (sums ×ˢ sums) M
  have hM_le_nm : M ≤ n m := le_trans hmM (hn_ge m)
  have hsum_mem : ∀ S : Finset (Fin k), S.Nonempty → (∑ i ∈ S, a i) ∈ Set.Icc 1 (n m) := by
    intro S ⟨i₀, hi₀⟩
    refine ⟨?_, ?_⟩
    · exact le_trans (ha_pos i₀) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀)
    · exact le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ S)) hM_le_nm
  let I : Set (Set.Icc 1 (n m)) :=
    {v | ∃ S : Finset (Fin k), S.Nonempty ∧ v.1 = ∑ i ∈ S, a i}
  have hI_indep : (Gseq m).IsIndepSet I := by
    intro u hu v hv huv hadj
    rcases hu with ⟨S, hS, huS⟩
    rcases hv with ⟨T, hT, hvT⟩
    have hST : S ≠ T := by
      intro hEq
      apply huv
      apply Subtype.ext
      rw [huS, hvT, hEq]
    have hu_sums : u.1 ∈ sums := by
      refine Finset.mem_image.mpr ⟨S, ?_, huS.symm⟩
      simp [nonemptySubsets, hS]
    have hv_sums : v.1 ∈ sums := by
      refine Finset.mem_image.mpr ⟨T, ?_, hvT.symm⟩
      simp [nonemptySubsets, hT]
    have hf_uv : f m (u.1, v.1) = true := (hf_true m u.1 v.1).mpr ⟨u.2, v.2, hadj⟩
    have hg_uv : g (u.1, v.1) = true := by
      rw [← hm_eq (u.1, v.1) (Finset.mem_product.mpr ⟨hu_sums, hv_sums⟩), hf_uv]
    have hG_ST : G.Adj (∑ i ∈ S, a i) (∑ i ∈ T, a i) := by
      show g (∑ i ∈ S, a i, ∑ i ∈ T, a i) = true
      rwa [← huS, ← hvT]
    exact ha_indep S T hS hT hST hG_ST
  have hI_image : Subtype.val '' I =
      {x | ∃ S : Finset (Fin k), S.Nonempty ∧ x = ∑ i ∈ S, a i} := by
    ext x
    constructor
    · rintro ⟨v, ⟨S, hS, hvS⟩, rfl⟩
      exact ⟨S, hS, hvS⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨⟨∑ i ∈ S, a i, hsum_mem S hS⟩, ⟨S, hS, rfl⟩, rfl⟩
  exact hGseq_no m a ha_mono I hI_indep hI_image

end Erdos895Proof
