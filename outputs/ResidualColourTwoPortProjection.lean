import ResidualColourLargeGirthPadding

/-! The exact boundary table of a two-port region has one entry for each colour orbit. -/
namespace CanonicalResidual.ColourApexFold.TwoPortProjection

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1750000

def interior (g : Graph) (ports : Edge) (region : List Nat) : Graph :=
  induce g (ports.1 :: ports.2 :: region)

def exterior (g : Graph) (region : List Nat) : Graph :=
  induce g (g.1.filter fun v => !region.contains v)

structure Enclosed (g : Graph) (ports : Edge) (region : List Nat) : Prop where
  primary : ports.1 ∈ g.1
  secondary : ports.2 ∈ g.1
  distinct : ports.1 ≠ ports.2
  contained : region ⊆ g.1
  primaryOutside : ports.1 ∉ region
  secondaryOutside : ports.2 ∉ region
  isolated : ∀ x ∈ region,∀ y ∈ g.1,adjacent g x y = true →
    y = ports.1 ∨ y = ports.2 ∨ y ∈ region

theorem exterior_member {g : Graph} {r : List Nat} {x : Nat} :
    x ∈ (exterior g r).1 ↔ x ∈ g.1 ∧ x ∉ r := by
  have contains : r.contains x = true ↔ x ∈ r := List.contains_iff_mem
  simp only [exterior,induce,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,contains]

theorem interior_member {g : Graph} {e : Edge} {r : List Nat} {x : Nat} :
    x ∈ (interior g e r).1 ↔ x = e.1 ∨ x = e.2 ∨ x ∈ r := by
  simp only [interior,induce,List.mem_cons]

private theorem interior_in_graph {g : Graph} {e : Edge} {r : List Nat}
    (closed : Enclosed g e r) : (interior g e r).1 ⊆ g.1 := by
  intro x hx
  rcases interior_member.mp hx with h | h | h
  · exact h.symm ▸ closed.primary
  · exact h.symm ▸ closed.secondary
  · exact closed.contained h

theorem restrict_exterior {g : Graph} {r : List Nat} {colour : Nat → Fin 3} (good : Proper g colour) :
    Proper (exterior g r) colour := by
  intro x hx y hy edge
  exact good x (exterior_member.mp hx).1 y (exterior_member.mp hy).1
    ((induced_adjacent (g := g) hx hy).symm ▸ edge)

theorem restrict_interior {g : Graph} {ports : Edge} {r : List Nat} {colour : Nat → Fin 3}
    (closed : Enclosed g ports r) (good : Proper g colour) : Proper (interior g ports r) colour := by
  intro x hx y hy edge
  exact good x (interior_in_graph closed hx) y (interior_in_graph closed hy)
    ((induced_adjacent (g := g) hx hy).symm ▸ edge)

def phaseColour (same : Bool) : Fin 3 := if same then 0 else 1

def Phase (g : Graph) (ports : Edge) (region : List Nat) (same : Bool) : Prop :=
  ∃ colour : Nat → Fin 3, Proper (interior g ports region) colour ∧
    colour ports.1 = 0 ∧ colour ports.2 = phaseColour same

private def rotate (a : Fin 3) : Fin 3 ≃ Fin 3 where
  toFun x := x+a
  invFun x := x-a
  left_inv x := add_sub_cancel_right x a
  right_inv x := sub_add_cancel x a

private def reflect (a : Fin 3) : Fin 3 ≃ Fin 3 where
  toFun x := a-x
  invFun x := a-x
  left_inv x := sub_sub_cancel a x
  right_inv x := sub_sub_cancel a x

theorem palette (a b : Fin 3) :
    ∃ e : Fin 3 ≃ Fin 3, e 0 = a ∧ e (phaseColour (decide (a = b))) = b := by
  by_cases equal : a = b
  · subst b
    exact ⟨rotate a,by simp [rotate],by simp [phaseColour,rotate]⟩
  by_cases forward : b = 1+a
  · exact ⟨rotate a,by simp [rotate],by simpa [phaseColour,rotate,equal] using forward.symm⟩
  · have backward : b = a-1 := by
      revert equal forward
      fin_cases a <;> fin_cases b <;> decide
    exact ⟨reflect a,by simp [reflect],by simpa [phaseColour,reflect,equal] using backward.symm⟩

theorem phase_orbit (g : Graph) (ports : Edge) (r : List Nat) (a b : Fin 3) :
    Phase g ports r (decide (a = b)) ↔
      ∃ f : Nat → Fin 3, Proper (interior g ports r) f ∧ f ports.1 = a ∧ f ports.2 = b := by
  obtain ⟨e,eu,ev⟩ := palette a b
  constructor
  · rintro ⟨f,fit,first,last⟩
    exact ⟨e ∘ f,fun x hx y hy edge eq => fit x hx y hy edge (e.injective eq),
      by simpa only [Function.comp_apply,first],by simpa only [Function.comp_apply,last]⟩
  · rintro ⟨f,fit,first,last⟩
    refine ⟨e.symm ∘ f,fun x hx y hy edge eq => fit x hx y hy edge (e.symm.injective eq),?_,?_⟩
    · rw [Function.comp_apply,first,← eu,Equiv.symm_apply_apply]
    · rw [Function.comp_apply,last]
      exact (e.symm_apply_eq.mpr ev.symm)

theorem exterior_models_exact {g : Graph} {ports : Edge} {r : List Nat}
    (closed : Enclosed g ports r) (outsidePaint : Nat → Fin 3) :
    (Proper (exterior g r) outsidePaint ∧ Phase g ports r (decide (outsidePaint ports.1 = outsidePaint ports.2))) ↔
      ∃ f : Nat → Fin 3, Proper g f ∧ ∀ v ∈ (exterior g r).1, f v = outsidePaint v := by
  constructor
  · rintro ⟨safeOutside,insidePhase⟩
    obtain ⟨insidePaint,safeInside,first,last⟩ :=
      (phase_orbit g ports r (outsidePaint ports.1) (outsidePaint ports.2)).mp insidePhase
    let paint (x : Nat) := if x ∈ r then insidePaint x else outsidePaint x
    have agreeOutside (v : Nat) (used : v ∈ (exterior g r).1) : paint v = outsidePaint v := by
      simp only [paint,ite_eq_right (exterior_member.mp used).2]
    have agreeInside (v : Nat) (used : v ∈ (interior g ports r).1) : paint v = insidePaint v := by
      rcases interior_member.mp used with h | h | h
      · subst v
        simpa only [paint,ite_eq_right closed.primaryOutside] using first.symm
      · subst v
        simpa only [paint,ite_eq_right closed.secondaryOutside] using last.symm
      · simp only [paint,ite_eq_left h]
    have innerLink (x y : Nat) (hx : x ∈ r) (hy : y ∈ g.1) (link : adjacent g x y = true) : paint x ≠ paint y := by
      have xIn : x ∈ (interior g ports r).1 := interior_member.mpr (Or.inr (Or.inr hx))
      have yIn : y ∈ (interior g ports r).1 := interior_member.mpr (closed.isolated x hx y hy link)
      rw [agreeInside _ xIn,agreeInside _ yIn]
      exact safeInside x xIn y yIn ((induced_adjacent (g := g) xIn yIn).trans link)
    refine ⟨paint,?_,agreeOutside⟩
    intro x hx y hy link
    by_cases xInside : x ∈ r
    · exact innerLink x y xInside hy link
    by_cases yInside : y ∈ r
    · exact (innerLink y x yInside hx ((adjacent_symm g _ _).trans link)).symm
    have xOut : x ∈ (exterior g r).1 := exterior_member.mpr ⟨hx,xInside⟩
    have yOut : y ∈ (exterior g r).1 := exterior_member.mpr ⟨hy,yInside⟩
    rw [agreeOutside _ xOut,agreeOutside _ yOut]
    exact safeOutside x xOut y yOut ((induced_adjacent (g := g) xOut yOut).trans link)
  · rintro ⟨paint,proper,agree⟩
    refine ⟨fun x hx y hy edge => ?_,?_⟩
    · rw [← agree x hx,← agree y hy]
      exact restrict_exterior proper x hx y hy edge
    · apply (phase_orbit g ports r _ _).mpr
      refine ⟨paint,restrict_interior closed proper,?_,?_⟩
      · exact agree _ (exterior_member.mpr ⟨closed.primary,closed.primaryOutside⟩)
      · exact agree _ (exterior_member.mpr ⟨closed.secondary,closed.secondaryOutside⟩)

theorem colourable_split {g : Graph} {ports : Edge} {r : List Nat} (closed : Enclosed g ports r) :
    Colourable g 3 ↔ ∃ f : Nat → Fin 3, Proper (exterior g r) f ∧
      Phase g ports r (decide (f ports.1 = f ports.2)) := by
  constructor
  · rintro ⟨f,fit⟩
    exact ⟨f,(exterior_models_exact closed f).mpr ⟨f,fit,fun _ _ => rfl⟩⟩
  · rintro ⟨f,h⟩
    obtain ⟨paint,fit,_⟩ := (exterior_models_exact closed f).mp h
    exact ⟨paint,fit⟩

def rewrite (g : Graph) (ports : Edge) (r : List Nat) (equal different : Bool) : Option Graph :=
  let outside := exterior g r
  if equal then
    if different then some (PairQuotient.normalize outside)
    else some (PairQuotient.normalize (PairQuotient.identify outside ports))
  else if different then some (PairQuotient.normalize (PairQuotient.addEdge outside ports))
  else none

theorem exterior_scoped (g : Graph) (r : List Nat) : PairQuotient.ScopedEdges (exterior g r) := by
  intro e used
  have stays := Bool.and_eq_true_iff.mp (List.mem_filter.mp used).2
  exact ⟨List.contains_iff_mem.mp stays.1,List.contains_iff_mem.mp stays.2⟩

theorem rewrite_exact {g : Graph} {ports : Edge} {r : List Nat} (closed : Enclosed g ports r)
    {same different : Bool}
    (sameOK : same = true ↔ Phase g ports r true)
    (differentOK : different = true ↔ Phase g ports r false) :
    PairQuotient.Feasible (rewrite g ports r same different) ↔ Colourable g 3 := by
  have hu := exterior_member.mpr ⟨closed.primary,closed.primaryOutside⟩
  have hv := exterior_member.mpr ⟨closed.secondary,closed.secondaryOutside⟩
  have phaseFor (f : Nat → Fin 3) :
      Phase g ports r (decide (f ports.1 = f ports.2)) ↔
        (if f ports.1 = f ports.2 then same else different) = true := by
    by_cases h : f ports.1 = f ports.2
    · simpa [h] using sameOK.symm
    · simpa [h] using differentOK.symm
  rw [colourable_split closed]
  simp only [phaseFor]
  cases same <;> cases different
  · simp [rewrite,PairQuotient.Feasible]
  · have exact' := (PairQuotient.normalize_exact _ 3).trans (PairQuotient.add_exact hu hv 3)
    simpa [rewrite,PairQuotient.Feasible] using exact'
  · have exact' := (PairQuotient.normalize_exact _ 3).trans
      (PairQuotient.identify_exact (exterior_scoped g r) hu closed.distinct 3)
    simpa [rewrite,PairQuotient.Feasible] using exact'
  · simpa [rewrite,PairQuotient.Feasible,Colourable] using PairQuotient.normalize_exact (exterior g r) 3

end CanonicalResidual.ColourApexFold.TwoPortProjection
