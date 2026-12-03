module

public import SharpAdj.Tile
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace Sharp.Tile

/-- The divisibility of the complete host. Testing all common divisors of the i-degrees
is equivalent to testing their gcd. -/
def HostDivisible {γ : Type} [DecidableEq γ] (H : Finset (Finset γ)) (r N : ℕ) : Prop :=
  ∀ i < r, ∀ b : ℕ, (∀ S : Finset γ, S.card=i → b ∣ (H.filter (fun E => S ⊆ E)).card) →
    b ∣ (N-i).choose (r-i)

/-- Complete-host case of the Glock–Kühn–Lo–Osthus existence theorem. A proposition,
not an axiom. An edge belongs to a copy precisely if it is the image of a pattern edge. -/
def CompleteDesignExistence : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (r : ℕ) (H : Finset (Finset γ)),
    2 ≤ r → r < Fintype.card γ → H.Nonempty → (∀ E ∈ H, E.card = r) →
    ∃ B, ∀ N ≥ B, HostDivisible H r N → ∃ k, ∃ e : Fin k → γ ↪ Fin N,
      ∀ R : Finset (Fin N), R.card=r → ∃! j, ∃ E ∈ H, E.map (e j) = R

private theorem admissible {γ : Type} [DecidableEq γ] (H : Finset (Finset γ)) (r B : ℕ)
    (hr : 0 < r) (hne : H.Nonempty) (uniform : ∀ E ∈ H, (E : Finset γ).card = r) :
    ∃ N ≥ B, r ≤ N ∧ HostDivisible H r N := by
  let step := r.factorial * H.card.factorial
  let W := (B+r+1)*step
  let N := W + (r-1)
  have sp : 0 < step := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have wb : B+r+1 ≤ W := Nat.le_mul_of_pos_right _ sp
  refine ⟨N, by dsimp [N]; omega, by dsimp [N]; omega, ?_⟩
  intro i hi b hb
  obtain ⟨edge,hedge⟩ := hne
  obtain ⟨S,hS,cS⟩ := Finset.exists_subset_card_eq (s:=edge) (n:=i) (by rw [uniform edge hedge];omega)
  let deg := (H.filter fun E => S ⊆ E).card
  have degpos : 0 < deg := Finset.card_pos.mpr ⟨edge,Finset.mem_filter.mpr ⟨hedge,hS⟩⟩
  have bfact : b ∣ H.card.factorial := (hb S cS).trans (Nat.dvd_factorial degpos (Finset.card_filter_le _ _))
  obtain ⟨j,hj⟩ : ∃ j, r-i = j+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have jf : (j+1).factorial ∣ r.factorial := Nat.factorial_dvd_factorial (by omega)
  have prod : (j+1).factorial * b ∣ W := (Nat.mul_dvd_mul jf bfact).trans (Nat.dvd_mul_left _ _)
  have last : N-i-j = W := by dsimp [N]; omega
  rw [hj]
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos (j+1))
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_succ,last]
  exact prod.trans (Nat.dvd_mul_right _ _)

/-- The canonical pattern as ordinary r-edges on its own vertex set. -/
noncomputable def pattern (r d : ℕ) : Finset (Finset (Vertex r d)) := by
  classical
  exact Finset.univ.filter (fun U => U.card=r ∧ ∃ x : Label r d,
    U ⊆ face (Function.Embedding.refl (Vertex r d)) x)

private theorem in_pattern {r d : ℕ} (R : Finset (Vertex r d)) : R ∈ pattern r d ↔
    R.card=r ∧ ∃ x : Label r d, R ⊆ face (Function.Embedding.refl (Vertex r d)) x := by
  classical
  simp [pattern]

private theorem map_face {r d : ℕ} {α : Type} [DecidableEq α] (e : Vertex r d ↪ α) (w : Label r d) :
    (face (Function.Embedding.refl (Vertex r d)) w).map e = face e w := by
  simp [face,apex,petal,point, Finset.map_eq_image, Finset.image_image,Function.comp_def]

/-- Images of pattern edges are precisely the rank-r subfaces in the embedded tile. -/
private theorem represented {r d : ℕ} {α : Type} [DecidableEq α] (e : Vertex r d ↪ α)
    (R : Finset α) (rc : R.card=r) : (∃ S ∈ pattern r d, S.map e = R) ↔ ∃ w, R ⊆ face e w := by
  classical
  constructor
  · rintro ⟨S,hs,rfl⟩; obtain ⟨_,w,hw⟩ := (in_pattern _).mp hs
    exact ⟨w, map_face e w ▸ Finset.map_subset_map.mpr hw⟩
  · rintro ⟨w,hw⟩
    let L := face (Function.Embedding.refl (Vertex r d)) w
    let S := L.filter fun v => e v ∈ R
    have eq : S.map e = R := by
      ext a; constructor
      · intro hz; obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz; exact (Finset.mem_filter.mp hv).2
      · intro ha
        have hl : a ∈ L.map e := (map_face e w).symm ▸ hw ha
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hl
        exact Finset.mem_map.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,ha⟩,rfl⟩
    refine ⟨S, (in_pattern _).mpr ⟨?_,w,Finset.filter_subset _ _⟩,eq⟩
    rw [← eq, Finset.card_map] at rc
    exact rc

theorem partitions_of_designs (g : CompleteDesignExistence) (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    ∃ N k, r ≤ N ∧ 0 < k ∧ ∃ e : Fin k → Vertex r d ↪ Fin N, Partition e := by
  classical
  let H := pattern r d
  let id := Function.Embedding.refl (Vertex r d)
  let x : Label r d := fun _ => ⟨0,by omega⟩
  have ne : H.Nonempty := ⟨petal id x, (in_pattern _).mpr ⟨petal_card _ _,x,petal_face _ _⟩⟩
  have uniform : ∀ R ∈ H, (R : Finset (Vertex r d)).card = r := fun R h => ((in_pattern R).mp h).1
  have cardγ : Fintype.card (Vertex r d) = r*d+1 := by simp [Vertex]
  have big : r < Fintype.card (Vertex r d) := by
    rw [cardγ]
    have := Nat.le_mul_of_pos_right r (show 0<d by omega)
    omega
  obtain ⟨B,hB⟩ := g (Vertex r d) r H hr big ne uniform
  obtain ⟨N,hN,rN,div⟩ := admissible H r B (by omega) ne uniform
  obtain ⟨k,e,he⟩ := hB N hN div
  have part : Partition e := by
    intro R rc
    obtain ⟨j,hj,uniq⟩ := he R rc
    exact ⟨j,(represented _ _ rc).mp hj,fun i hi => uniq i ((represented _ _ rc).mpr hi)⟩
  obtain ⟨R,_,rc⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin N))) (n:=r) (by simpa using rN)
  obtain ⟨j,_,_⟩ := part R rc
  exact ⟨N,k,rN,Nat.zero_lt_of_lt j.isLt,e,part⟩

end Sharp.Tile

end
