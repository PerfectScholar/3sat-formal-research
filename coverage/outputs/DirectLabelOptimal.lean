
import DirectRecognition
import ResidualChoiceHallInducedNative

namespace CanonicalResidual.Coverage.DirectRecognition

open Finset ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.HallCore ChoiceCapacity.Transversal ChoiceCapacity.Transversal.Deficit

private theorem label_mem {g : Instance Vertex} {v : Vertex} {c : Color} :
    HasColor (tagged g) v c ↔ v ∈ g.1.flatten ∧ c = Sum.inr (pickLabel g v) := by
  simp only [HasColor,tagged,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨w,hw,eqV,eqC⟩
    subst w
    exact ⟨hw,eqC.symm⟩
  · rintro ⟨hv,eq⟩
    exact ⟨v,hv,rfl,eq.symm⟩

private theorem pick_live {g : Instance Vertex} {v : Vertex} (live : v ∈ g.1.flatten) :
    pickLabel g v ∈ g.1.flatten := by
  unfold pickLabel
  cases hit : g.1.flatten.find? (radius2 g v).contains
  · exact live
  · exact List.mem_of_find?_eq_some hit

private theorem pick_reach {g : Instance Vertex} (ok : check g = true) (v : Vertex) :
    DirectShape.Reach g v (pickLabel g v) := by
  unfold pickLabel
  cases hit : g.1.flatten.find? (radius2 g v).contains with
  | none => exact .refl
  | some w =>
    change DirectShape.Reach g v w
    exact (radius2_exact ok v w).mp (List.contains_iff_mem.mp
      (List.find?_some (p := (radius2 g v).contains) hit))

private theorem same_along {g : Instance Vertex} {ls : Labels} (shape : Shape (g,ls))
    {v w : Vertex} {c : Color} (seen : HasColor (g,ls) v c) (path : DirectShape.Reach g v w) :
    HasColor (g,ls) w c := by
  induction path with
  | refl => exact seen
  | @tail u z _ edge ih =>
    have near : z ∈ g.1.flatten := edge.elim (fun h => (shape.bounded.endpoints _ h).2)
      (fun h => (shape.bounded.endpoints _ h).1)
    obtain ⟨d,mark⟩ := (shape.labels_exact z).mp near
    exact (shape.within_class ih mark edge).symm ▸ mark

noncomputable def quotient (q : Input) : Color → Color := by
  classical
  exact fun c => match c with
    | .inl n => .inl n
    | .inr v => if h : ∃ a, HasColor q v a then Classical.choose h else .inr v

private theorem quotient_on {g : Instance Vertex} {ls : Labels} (ok : check g = true)
    (shape : Shape (g,ls)) {v : Vertex} {c d : Color}
    (a : HasColor (tagged g) v c) (b : HasColor (g,ls) v d) :
    quotient (g,ls) c = d := by
  obtain ⟨_,rfl⟩ := label_mem.mp a
  have atKey := same_along shape b (pick_reach ok v)
  have h : ∃ a, HasColor (g,ls) (pickLabel g v) a := ⟨d,atKey⟩
  have same := shape.labels_unique (Classical.choose_spec h) atKey
  simpa [quotient,h] using same

private theorem colors_mem {g : Instance Vertex} (ls : Labels) (i : Fin g.1.length) (c : Color) :
    c ∈ HallProbe.colors (g,ls) i ↔
      ∃ v ∈ g.1[i.val], HasColor (g,ls) v c ∧ ¬ Adjacent g.2 v v := by
  simp only [HallProbe.colors,menu,HasColor,List.mem_toFinset,List.mem_map,List.mem_filter,
    Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨v,d⟩,⟨h,hv,no⟩,rfl⟩
    exact ⟨v,hv,h,fun e => no (blocked_exact.mpr e)⟩
  · rintro ⟨v,hv,h,no⟩
    exact ⟨(v,c),⟨h,hv,fun e => no (blocked_exact.mp e)⟩,rfl⟩

private theorem tagged_colors_mem {g : Instance Vertex} (i : Fin g.1.length) (c : Color) :
    c ∈ HallProbe.colors (tagged g) i ↔
      ∃ v ∈ g.1[i.val], HasColor (tagged g) v c ∧ ¬ Adjacent g.2 v v :=
  colors_mem (tagged g).2 i c

/-- Alternative admissible labelings only identify canonical colors. They
cannot give a smaller ordinary matching deficit on the unchanged graph. -/
theorem colors_quotient {g : Instance Vertex} {ls : Labels} (ok : check g = true)
    (shape : Shape (g,ls)) (i : Fin g.1.length) :
    HallProbe.colors (g,ls) i = (HallProbe.colors (tagged g) i).image (quotient (g,ls)) := by
  ext c
  constructor
  · intro h
    obtain ⟨v,hv,label,free⟩ := (colors_mem ls i c).mp h
    have live : v ∈ g.1.flatten := List.mem_flatten.mpr ⟨_,List.getElem_mem i.isLt,hv⟩
    have mark : HasColor (tagged g) v (Sum.inr (pickLabel g v)) := label_mem.mpr ⟨live,rfl⟩
    exact mem_image.mpr ⟨_,(tagged_colors_mem i _).mpr ⟨v,hv,mark,free⟩,quotient_on ok shape mark label⟩
  · intro h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    obtain ⟨v,hv,label,free⟩ := (tagged_colors_mem i d).mp hd
    have live : v ∈ g.1.flatten := List.mem_flatten.mpr ⟨_,List.getElem_mem i.isLt,hv⟩
    obtain ⟨c,mark⟩ := (shape.labels_exact v).mp live
    rw [quotient_on ok shape label mark]
    exact (colors_mem ls i _).mpr ⟨v,hv,mark,free⟩

theorem gap_optimal {g : Instance Vertex} {ls : Labels} (ok : check g = true)
    (shape : Shape (g,ls)) (s : Finset (Fin g.1.length)) :
    gap (HallProbe.colors (tagged g)) s ≤ gap (HallProbe.colors (g,ls)) s := by
  have eq : neighbors (HallProbe.colors (g,ls)) s =
      (neighbors (HallProbe.colors (tagged g)) s).image (quotient (g,ls)) := by
    ext c
    constructor
    · intro hc
      obtain ⟨i,hi,hc⟩ := mem_biUnion.mp hc
      rw [colors_quotient ok shape] at hc
      obtain ⟨d,hd,mark⟩ := mem_image.mp hc
      exact mem_image.mpr ⟨d,mem_biUnion.mpr ⟨i,hi,hd⟩,mark⟩
    · intro hc
      obtain ⟨d,hd,mark⟩ := mem_image.mp hc
      obtain ⟨i,hi,hd⟩ := mem_biUnion.mp hd
      change Fin g.1.length at i
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      rw [colors_quotient ok shape]
      exact mem_image.mpr ⟨d,hd,mark⟩
  change (s.card : Int) - (neighbors (HallProbe.colors (tagged g)) s).card ≤
    (s.card : Int) - (neighbors (HallProbe.colors (g,ls)) s).card
  rw [eq]
  exact sub_le_sub_left (by exact_mod_cast Finset.card_image_le) _

theorem cap_optimal {g : Instance Vertex} {ls : Labels} (ok : check g = true)
    (shape : Shape (g,ls)) {cap : Nat} (pass : within (g,ls) cap = true) :
    within (tagged g) cap = true := by
  rw [HallProbe.within_hall] at pass ⊢
  exact fun s => (gap_optimal ok shape s).trans (pass s)

end CanonicalResidual.Coverage.DirectRecognition

#print axioms CanonicalResidual.Coverage.DirectRecognition.cap_optimal


