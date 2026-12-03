module

public import SharpAdj.Tile

@[expose] public section

namespace Sharp.Tile

variable {r d : ℕ} {α ι : Type} [DecidableEq α]

private theorem forbid (e : Vertex r d ↪ α) (x : Label r d) (j : Fin r) (a : Fin d) :
    point e j a ∉ omitPoint e x j := by
  intro h; obtain ⟨hn,hf⟩ := Finset.mem_erase.mp h
  exact hn (by rw [coord e x j a hf])

private theorem omit_eq (e : Vertex r d ↪ α) (x y : Label r d) (j : Fin r)
    (h : ∀ k, k ≠ j → x k = y k) : omitPoint e x j = omitPoint e y j := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [omit_card,omit_card])
  intro p hp
  exact Finset.mem_erase.mpr ⟨by rintro rfl; exact forbid e x j (y j) hp,
    (omit_subset_iff _ _ _ _).2 h hp⟩

variable [NeZero d] {e : ι → Vertex r d ↪ α}

def flagMap (e : ι → Vertex r d ↪ α) (p : Idx ι r d × Fin r) : Finset α × Fin d :=
  (omitPoint (e p.1.1) p.1.2 p.2, shade p.1.2)

private theorem flag_inj (h : Partition e) : Function.Injective (flagMap e) := by
  rintro ⟨⟨i,x⟩,j⟩ ⟨⟨l,y⟩,k⟩ he
  have hb : omitPoint (e i) x j = omitPoint (e l) y k := congrArg Prod.fst he
  have hc : shade x = shade y := congrArg Prod.snd he
  have ix : omitPoint (e i) x j ⊆ face (e i) x := Finset.erase_subset _ _
  have iy : omitPoint (e i) x j ⊆ face (e l) y := hb ▸ Finset.erase_subset _ _
  have il : i=l := (h _ (omit_card _ _ _)).unique ⟨x,ix⟩ ⟨y,iy⟩
  subst l
  have jk : k=j := by
    by_contra hn
    have hm : point (e i) k (x k) ∈ omitPoint (e i) x j := Finset.mem_erase.mpr
      ⟨fun eq => hn (point_eq _ eq).1, petal_face _ _ (point_mem _ _ _)⟩
    exact forbid _ _ _ _ (hb ▸ hm)
  subst k
  have yx := (omit_subset_iff _ _ _ _).1 iy
  have xy : x=y := (unique_shade x j (shade x)).unique ⟨fun _ _ => rfl,rfl⟩ ⟨yx,hc.symm⟩
  subst y; rfl

variable [Fintype ι]

/-- The bijection counts rank-r faces with a specified color in two ways. -/
theorem counts (h : Partition e) : (facets e).card * r = (bares e).card * d := by
  classical
  have eq : (Finset.univ.image (flagMap e)) = (bares e).product (Finset.univ : Finset (Fin d)) := by
    ext p
    constructor
    · rintro hp; obtain ⟨⟨⟨i,x⟩,j⟩,_,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ((i,x),j)), Finset.mem_univ _⟩
    · rcases p with ⟨b,c⟩
      intro hp; obtain ⟨hb,_⟩ := Finset.mem_product.mp hp
      obtain ⟨⟨⟨i,x⟩,j⟩,_,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨y,⟨hy,hc⟩,_⟩ := unique_shade x j c
      exact Finset.mem_image.mpr ⟨((i,y),j), Finset.mem_univ _, Prod.ext (omit_eq _ x y j hy).symm hc⟩
  have ct := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ (flag_inj h), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at ct
  change Fintype.card (Idx ι r d) * r = ((bares e) ×ˢ (Finset.univ : Finset (Fin d))).card at ct
  rw [Finset.card_product, Finset.card_univ,Fintype.card_fin] at ct
  rw [facets, Finset.card_image_of_injective _ (face_injective h), Finset.card_univ]; exact ct

theorem facet_pos [Nonempty ι] : 0 < (facets e).card := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (i,(fun _ : Fin r => (0 : Fin d))))⟩

end Sharp.Tile

end
