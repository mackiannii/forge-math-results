module

public import SharpAdj.TileLocal
public import SharpAdj.Interface
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Sharp.Tile

variable {r d : ℕ} {α ι : Type} [DecidableEq α]

/-- The rank-r edges of the local pattern are exactly the rank-r subfaces of its facets. -/
def Partition (e : ι → Vertex r d ↪ α) : Prop :=
  ∀ R : Finset α, R.card = r → ∃! i : ι, ∃ x : Label r d, R ⊆ face (e i) x

variable {e : ι → Vertex r d ↪ α} (h : Partition e)

include h in
private theorem same_copy {R : Finset α} (hR : R.card = r)
    {i j : ι} {x y : Label r d} (hi : R ⊆ face (e i) x) (hj : R ⊆ face (e j) y) : i=j :=
  (h R hR).unique ⟨x,hi⟩ ⟨y,hj⟩

abbrev Idx (ι : Type) (r d : ℕ) := ι × Label r d

def globalFace (e : ι → Vertex r d ↪ α) (t : Idx ι r d) := face (e t.1) t.2

include h in
theorem face_injective : Function.Injective (globalFace e) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  change face (e i) x = face (e j) y at he
  have hp := petal_face (e i) x
  have hq : petal (e i) x ⊆ face (e j) y := he ▸ hp
  have ij := same_copy h (petal_card _ _) hp hq
  subst j; rw [word_of_petal_subset _ hq]

variable [Fintype ι] [NeZero d]

def facets (e : ι → Vertex r d ↪ α) := Finset.univ.image (globalFace e)

def bares (e : ι → Vertex r d ↪ α) := Finset.univ.image
  (fun t : Idx ι r d × Fin r => omitPoint (e t.1.1) t.1.2 t.2)

omit [NeZero d] in
private theorem in_facets (i : ι) (x : Label r d) : face (e i) x ∈ facets e :=
  Finset.mem_image_of_mem _ (Finset.mem_univ (i,x))

omit [NeZero d] in
private theorem in_bares (i : ι) (x : Label r d) (j : Fin r) : omitPoint (e i) x j ∈ bares e :=
  Finset.mem_image_of_mem _ (Finset.mem_univ ((i,x),j))

noncomputable def marking (e : ι → Vertex r d ↪ α) (F : Finset α) : Finset α := by
  classical
  exact if h : ∃ t, globalFace e t = F then petal (e h.choose.1) h.choose.2 else ∅

noncomputable def coloring (e : ι → Vertex r d ↪ α) (F : Finset α) : Fin d := by
  classical
  exact if h : ∃ t, globalFace e t = F then shade h.choose.2 else 0

include h in
omit [NeZero d] in
private theorem mark_eval (i : ι) (x : Label r d) : marking e (face (e i) x) = petal (e i) x := by
  have H : ∃ t, globalFace e t = face (e i) x := ⟨(i,x),rfl⟩
  rw [marking,dif_pos H]; rw [show H.choose = (i,x) from face_injective h H.choose_spec]

include h in
private theorem color_eval (i : ι) (x : Label r d) : coloring e (face (e i) x) = shade x := by
  have H : ∃ t, globalFace e t = face (e i) x := ⟨(i,x),rfl⟩
  rw [coloring,dif_pos H]; rw [show H.choose = (i,x) from face_injective h H.choose_spec]

private theorem miss_point {A B : Finset α} (hAB : A.card < B.card) : ∃ v ∈ B, v ∉ A := by
  by_contra! h
  exact (not_lt_of_ge (Finset.card_le_card h)) hAB

include h in
omit [NeZero d] in
private theorem covers_small [Fintype α] (hr : r ≤ Fintype.card α) (X : Finset α) (hx : X.card ≤ r) :
    (∃ B ∈ bares e, X ⊆ B) ∨ (∃ F ∈ facets e, X = marking e F) := by
  obtain ⟨R,xr,_,rk⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ X) hx (by simpa using hr)
  obtain ⟨i,⟨w,ri⟩,_⟩ := h R rk
  obtain ⟨v,hv,vr⟩ := miss_point (A:=R) (B:=face (e i) w) (by rw [rk,face_card]; omega)
  rcases Finset.mem_insert.mp hv with rfl | hv
  · have rp : R ⊆ petal (e i) w := fun a ha => (Finset.mem_insert.mp (ri ha)).resolve_left (by rintro rfl; exact vr ha)
    have eqrp := Finset.eq_of_subset_of_card_le rp (by rw [petal_card,rk])
    by_cases hxr : X.card = r
    · right; refine ⟨face (e i) w, in_facets i w, ?_⟩
      rw [mark_eval h]; exact (Finset.eq_of_subset_of_card_le xr (by rw [rk,hxr])).trans eqrp
    · obtain ⟨u,hu,ux⟩ := miss_point (A:=X) (B:=petal (e i) w) (by rw [petal_card]; omega)
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
      left; refine ⟨_,in_bares i w j,?_⟩
      exact fun a ha => Finset.mem_erase.mpr ⟨by rintro rfl; exact ux ha, ri (xr ha)⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    left; refine ⟨_,in_bares i w j,?_⟩
    exact fun a ha => Finset.mem_erase.mpr ⟨by rintro rfl; exact vr (xr ha),ri (xr ha)⟩

include h in
omit [NeZero d] in
private theorem no_superset (X : Finset α) (hx : r+1 < X.card) :
    ∃ U ⊆ X, U.card = r+1 ∧ U ∉ facets e := by
  obtain ⟨Y,yx,yc⟩ := Finset.exists_subset_card_eq (s:=X) (n:=r+2) (by omega)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<Y.card by omega)
  have cv := Finset.card_erase_of_mem hv
  have c1 : (Y.erase v).card = r+1 := by omega
  by_cases h0 : Y.erase v ∈ facets e
  · obtain ⟨⟨i,w⟩,_,he⟩ := Finset.mem_image.mp h0
    change face (e i) w = Y.erase v at he
    let a := apex (e i)
    have hav : a ∈ Y.erase v := he ▸ Finset.mem_insert_self _ _
    have ha := Finset.mem_of_mem_erase hav
    have ca := Finset.card_erase_of_mem ha
    refine ⟨Y.erase a, (Finset.erase_subset _ _).trans yx, by omega, ?_⟩
    intro ham; obtain ⟨⟨j,z⟩,_,he'⟩ := Finset.mem_image.mp ham
    change face (e j) z = Y.erase a at he'
    let R := (Y.erase v).erase a
    have rc : R.card = r := by dsimp [R]; rw [Finset.card_erase_of_mem hav, c1]; omega
    have ri : R ⊆ face (e i) w := he ▸ Finset.erase_subset _ _
    have rj : R ⊆ face (e j) z := by
      rw [he']; intro u hu
      obtain ⟨hn,hh⟩ := Finset.mem_erase.mp hu
      exact Finset.mem_erase.mpr ⟨hn, Finset.mem_of_mem_erase hh⟩
    have ij := same_copy h rc ri rj; subst j
    have : a ∈ Y.erase a := he' ▸ Finset.mem_insert_self _ _
    exact Finset.notMem_erase _ _ this
  · exact ⟨Y.erase v, (Finset.erase_subset _ _).trans yx, c1, h0⟩

/-- Explicit GKLO-design input produces the combinatorial data for the blocker calculation. -/
noncomputable def toData [Fintype α] (hr : r ≤ Fintype.card α) : Sharp.Data α (Fin d) r where
  bare := bares e
  facet := facets e
  mark := marking e
  color := coloring e
  bare_card _ hb := by
    obtain ⟨⟨⟨i,x⟩,j⟩,_,rfl⟩ := Finset.mem_image.mp hb
    exact omit_card _ _ _
  facet_card _ hf := by
    obtain ⟨⟨i,x⟩,_,rfl⟩ := Finset.mem_image.mp hf
    exact face_card _ _
  mark_card _ hf := by
    obtain ⟨⟨i,x⟩,_,rfl⟩ := Finset.mem_image.mp hf
    change (marking e (face (e i) x)).card = r
    rw [mark_eval h]; exact petal_card _ _
  mark_sub _ hf := by
    obtain ⟨⟨i,x⟩,_,rfl⟩ := Finset.mem_image.mp hf
    change marking e (face _ _) ⊆ face _ _
    rw [mark_eval h]; exact petal_face _ _
  mark_unique _ hf _ hg hh := by
    obtain ⟨⟨i,x⟩,_,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨⟨j,y⟩,_,rfl⟩ := Finset.mem_image.mp hg
    change marking e (face (e i) x) ⊆ face (e j) y at hh
    rw [mark_eval h] at hh
    have ij := same_copy h (petal_card _ _) (petal_face (e i) x) hh
    subst j; rw [word_of_petal_subset _ hh]
  bare_unmarked _ hb _ hf hh := by
    obtain ⟨⟨⟨i,x⟩,j⟩,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨⟨l,y⟩,_,rfl⟩ := Finset.mem_image.mp hf
    change marking e (face (e l) y) ⊆ omitPoint (e i) x j at hh
    rw [mark_eval h] at hh
    have equiv := Finset.eq_of_subset_of_card_le hh (by rw [omit_card, petal_card])
    have li := same_copy h (petal_card _ _) (petal_face (e l) y) (hh.trans (Finset.erase_subset _ _))
    subst l; exact apex_not _ y (equiv ▸ omit_apex _ x j)
  small := by exact covers_small h hr
  no_large := by exact no_superset h
  rainbow _ hb c := by
    obtain ⟨⟨⟨i,x⟩,j⟩,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨y,⟨hy,hc⟩,_⟩ := unique_shade x j c
    exact ⟨_,in_facets i y, (omit_subset_iff _ _ _ _).2 hy, (color_eval h i y).trans hc⟩

end Sharp.Tile

end
