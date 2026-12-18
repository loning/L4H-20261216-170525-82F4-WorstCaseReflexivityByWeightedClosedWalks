import GlobalOrientation

open scoped BigOperators
open Finset

namespace ReflexivityWalk

noncomputable def slabEdges {n : ℕ} (p : Fin n → Pt66) (x : ℝ) : Finset (Fin n) :=
  univ.filter (fun i => crossesLine p i x)

theorem slab_sort {n : ℕ} (p : Fin n → Pt66) (hs : simple66 p) (x : ℝ) :
    ∃ e : Fin (slabEdges p x).card ≃ slabEdges p x,
      StrictMono (fun j => edgeAt p (e j).val x) := by
  classical
  let s := slabEdges p x
  let f : s → ℝ := fun i => edgeAt p i.val x
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    by_contra hn
    exact (heights_ne_of_simple p hs x (mem_filter.mp i.property).2
      (mem_filter.mp j.property).2 hn) h
  let img : Finset ℝ := univ.image f
  have hc : img.card = s.card := by simp [img, card_image_of_injective _ hf]
  let g : s ≃ img := Equiv.ofBijective
    (fun i => ⟨f i, mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), fun ⟨v,hv⟩ => by
      obtain ⟨i,_,he⟩ := mem_image.mp hv
      exact ⟨i, Subtype.ext he⟩⟩
  let iso := img.orderIsoOfFin hc
  let e : Fin s.card ≃ s := iso.toEquiv.trans g.symm
  refine ⟨e,?_⟩
  intro i j hij
  have h (i : Fin s.card) : f (e i) = (iso i).val :=
    congrArg Subtype.val (g.apply_symm_apply (iso i))
  change f (e i) < f (e j)
  rw [h,h]
  exact iso.strictMono hij

theorem slab_rank {n : ℕ} (p : Fin n → Pt66) (x : ℝ)
    (hx : ∀ i, (p i).1 ≠ x) (e : Fin (slabEdges p x).card ≃ slabEdges p x)
    (he : StrictMono fun j => edgeAt p (e j).val x) (j : Fin (slabEdges p x).card) :
    edgeParity p (e j).val x = j.val % 2 := by
  classical
  unfold edgeParity
  rw [halfBelow_regular p _ _ hx]
  have hcard : (sectionBelow p (e j).val x).card = j.val := by
    let f : Fin (slabEdges p x).card ↪ Fin n := ⟨fun j => (e j).val, fun _ _ h => e.injective (Subtype.ext h)⟩
    have hh : (Finset.Iio j).map f = sectionBelow p (e j).val x := by
      ext i
      constructor
      · intro hi
        obtain ⟨k,hk,rfl⟩ := mem_map.mp hi
        have hk' := mem_Iio.mp hk
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (e k).property).2, he hk'⟩
      · intro hi
        obtain ⟨_,hcross,hl⟩ := mem_filter.mp hi
        let a : slabEdges p x := ⟨i, mem_filter.mpr ⟨mem_univ _,hcross⟩⟩
        let k := e.symm a
        have hk : e k = a := e.apply_symm_apply a
        have h := he.lt_iff_lt.mp (show edgeAt p (e k).val x < edgeAt p (e j).val x by
          rw [hk]
          exact hl)
        exact mem_map.mpr ⟨k, mem_Iio.mpr h, congrArg Subtype.val hk⟩
    rw [← hh,card_map,Fin.card_Iio]
  rw [hcard]

#print axioms slab_rank

end ReflexivityWalk
