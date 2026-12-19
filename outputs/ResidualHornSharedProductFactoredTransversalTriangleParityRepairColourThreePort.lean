import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourTwoPortManyNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.ThreePort

open ColourApexFold (Proper Colourable adjacent adjacent_symm adjacent_iff induce induced_adjacent)
open ColourApexFold.TwoPortProjection.Discovery (component mem_component)
open ColourApexFold.TilePartialScan (parts component_listed)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

set_option maxRecDepth 14000
set_option maxHeartbeats 3600000

abbrev Triple := Nat × Nat × Nat
abbrev Cut := ColourGraph × Triple
abbrev PinCode := Bool × Nat

def pins (t : Triple) : List Nat := [t.1,t.2.1,t.2.2]

def outsideNames (g : ColourGraph) (boundary : List Nat) : List Nat :=
  g.1.dedup.filter fun v => !boundary.contains v

theorem mem_outside {g : ColourGraph} {boundary : List Nat} {v : Nat} :
    v ∈ outsideNames g boundary ↔ v ∈ g.1 ∧ v ∉ boundary := by
  simp [outsideNames]

def innerFrame (g : ColourGraph) (boundary : List Nat) : ColourGraph :=
  induce g (outsideNames g boundary)

def regions (g : ColourGraph) (boundary : List Nat) : List (List Nat) :=
  [] :: parts (innerFrame g boundary)

def block (g : ColourGraph) (boundary support : List Nat) : ColourGraph :=
  induce g (boundary ++ support)

def Extends (g : ColourGraph) (boundary : List Nat) (target : Nat → Color) : Prop :=
  ∃ f : Nat → Color, Proper g f ∧ ∀ v ∈ boundary, f v = target v

private theorem region_live {g : ColourGraph} {boundary r : List Nat} {v : Nat}
    (listed : r ∈ regions g boundary) (used : v ∈ r) :
    v ∈ outsideNames g boundary := by
  rcases List.mem_cons.mp listed with empty | part
  · simp [empty] at used
  · obtain ⟨seed,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp part)
    exact (mem_component.mp used).1

private theorem region_owner {g : ColourGraph} {boundary r : List Nat} {v : Nat}
    (listed : r ∈ regions g boundary) (used : v ∈ r) :
    component (innerFrame g boundary,v) = r := by
  rcases List.mem_cons.mp listed with empty | part
  · simp [empty] at used
  · obtain ⟨seed,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp part)
    exact TerminalCut.Ports.flood_same (TerminalCut.walk_reverse (mem_component.mp used).2)

private theorem own_region {g : ColourGraph} {boundary : List Nat} {v : Nat}
    (live : v ∈ outsideNames g boundary) :
    component (innerFrame g boundary,v) ∈ regions g boundary :=
  List.mem_cons_of_mem _ (component_listed live)

theorem boundary_factors {g : ColourGraph} {boundary : List Nat} {target : Nat → Color}
    (live : boundary ⊆ g.1) :
    Extends g boundary target ↔
      ∀ r ∈ regions g boundary, Extends (block g boundary r) boundary target := by
  classical
  constructor
  · rintro ⟨p,proper,pinned⟩ r listed
    have subset : (block g boundary r).1 ⊆ g.1 := by
      intro v member
      rcases List.mem_append.mp member with pin | free
      · exact live pin
      · exact (mem_outside.mp (region_live listed free)).1
    refine ⟨p,fun u hu v hv link => proper u (subset hu) v (subset hv) ?_,pinned⟩
    exact (induced_adjacent (g := g) hu hv).symm.trans link
  · intro all
    let localPaint (r : List Nat) (used : r ∈ regions g boundary) := (all r used).choose
    let paint (v : Nat) : Color :=
      if free : v ∈ outsideNames g boundary then
        localPaint (component (innerFrame g boundary,v)) (own_region free) v
      else target v
    have onPin (v : Nat) (pin : v ∈ boundary) : paint v = target v := by
      exact dite_eq_right (fun used => (mem_outside.mp used).2 pin)
    have onPiece (r : List Nat) (used : r ∈ regions g boundary) (v : Nat)
        (mem : v ∈ (block g boundary r).1) : paint v = localPaint r used v := by
      rcases List.mem_append.mp mem with pin | free
      · exact (onPin v pin).trans (((all r used).choose_spec.2) v pin).symm
      · have name := region_live used free
        have owner := region_owner used free
        change (if h : v ∈ outsideNames g boundary then
          localPaint (component (innerFrame g boundary,v)) (own_region h) v else target v) = _
        rw [dite_eq_left name]
        have same : (⟨component (innerFrame g boundary,v),own_region name⟩ :
            {r // r ∈ regions g boundary}) = ⟨r,used⟩ := Subtype.ext owner
        exact congrArg (fun s : {r // r ∈ regions g boundary} => localPaint s.val s.property v) same
    have blockEdge (r : List Nat) (used : r ∈ regions g boundary) {u v : Nat}
        (hu : u ∈ (block g boundary r).1) (hv : v ∈ (block g boundary r).1)
        (link : adjacent g u v = true) : paint u ≠ paint v := by
      rw [onPiece r used u hu,onPiece r used v hv]
      exact (all r used).choose_spec.1 u hu v hv
        ((induced_adjacent (g := g) hu hv).trans link)
    have fromFree {u v : Nat} (hu : u ∈ outsideNames g boundary) (hv : v ∈ g.1)
        (link : adjacent g u v = true) : paint u ≠ paint v := by
      let r := component (innerFrame g boundary,u)
      have first : u ∈ r := mem_component.mpr ⟨hu,.refl⟩
      apply blockEdge r (own_region hu) (List.mem_append_right _ first) _ link
      by_cases pin : v ∈ boundary
      · exact List.mem_append_left _ pin
      · have outside : v ∈ outsideNames g boundary := mem_outside.mpr ⟨hv,pin⟩
        have across : adjacent (innerFrame g boundary) u v = true :=
          (induced_adjacent (g := g) hu outside).trans link
        have used : v ∈ r := mem_component.mpr ⟨outside,.tail .refl (adjacent_iff.mp across)⟩
        exact List.mem_append_right _ used
    refine ⟨paint,?_,onPin⟩
    intro u hu v hv link
    by_cases upin : u ∈ boundary
    · by_cases vpin : v ∈ boundary
      · exact blockEdge [] List.mem_cons_self (List.mem_append_left _ upin) (List.mem_append_left _ vpin) link
      · exact (fromFree (mem_outside.mpr ⟨hv,vpin⟩) hu ((adjacent_symm g _ _).trans link)).symm
    · exact fromFree (mem_outside.mpr ⟨hu,upin⟩) hv link

def codes : List PinCode := [(true,0),(true,1),(false,0),(false,1),(false,2)]

def thirdColour (c : PinCode) : Color := ⟨c.2 % 3,Nat.mod_lt _ (by decide)⟩

def target (t : Triple) (c : PinCode) (v : Nat) : Color :=
  if v = t.1 then 0 else if v = t.2.1 then ColourApexFold.TwoPortProjection.phaseColour c.1 else thirdColour c

def Ordered (g : ColourGraph) (t : Triple) : Prop :=
  pins t ⊆ g.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2

theorem target_first (t : Triple) (c : PinCode) : target t c t.1 = 0 := by simp [target]

theorem target_second {g : ColourGraph} {t : Triple} (ordered : Ordered g t) (c : PinCode) :
    target t c t.2.1 = ColourApexFold.TwoPortProjection.phaseColour c.1 := by
  simp [target,ordered.2.1.ne.symm]

theorem target_third {g : ColourGraph} {t : Triple} (ordered : Ordered g t) (c : PinCode) :
    target t c t.2.2 = thirdColour c := by
  simp [target,(ordered.2.1.trans ordered.2.2).ne.symm,ordered.2.2.ne.symm]

theorem canonical_three_colours (a b c : Color) :
    ∃ k ∈ codes, ∃ p : Color ≃ Color, p 0 = a ∧
      p (ColourApexFold.TwoPortProjection.phaseColour k.1) = b ∧ p (thirdColour k) = c := by
  by_cases ab : a = b
  · subst b
    by_cases ac : a = c
    · subst c
      obtain ⟨p,first,_⟩ := ColourApexFold.TwoPortProjection.palette a a
      exact ⟨(true,0),by decide,p,first,first,first⟩
    · obtain ⟨p,first,last⟩ := ColourApexFold.TwoPortProjection.palette a c
      exact ⟨(true,1),by decide,p,first,first,
        by simpa [ac,thirdColour,ColourApexFold.TwoPortProjection.phaseColour] using last⟩
  · obtain ⟨p,first,second⟩ := ColourApexFold.TwoPortProjection.palette a b
    have second' : p 1 = b := by simpa [ab,ColourApexFold.TwoPortProjection.phaseColour] using second
    by_cases ac : a = c
    · subst c
      exact ⟨(false,0),by decide,p,first,second',first⟩
    by_cases bc : b = c
    · subst c
      exact ⟨(false,1),by decide,p,first,second',second'⟩
    have last : p 2 = c := by
      have eq := p.apply_symm_apply c
      have left : p.symm c ≠ 0 := fun h => ac (first.symm.trans ((congrArg p h).symm.trans eq))
      have middle : p.symm c ≠ 1 := fun h => bc (second'.symm.trans ((congrArg p h).symm.trans eq))
      have index : p.symm c = 2 := by
        have finite (x : Fin 3) : x ≠ 0 → x ≠ 1 → x = 2 := by intro x0 x1; fin_cases x <;> simp_all
        exact finite _ left middle
      exact (congrArg p index).symm.trans eq
    exact ⟨(false,2),by decide,p,first,second',last⟩

theorem colourable_in_codes {g : ColourGraph} {t : Triple} (ordered : Ordered g t) :
    Colourable g 3 ↔ ∃ k ∈ codes, Extends g (pins t) (target t k) := by
  constructor
  · rintro ⟨paint,proper⟩
    obtain ⟨k,listed,p,first,second,last⟩ :=
      canonical_three_colours (paint t.1) (paint t.2.1) (paint t.2.2)
    refine ⟨k,listed,p.symm ∘ paint,fun u hu v hv edge same => proper u hu v hv edge (p.symm.injective same),?_⟩
    intro v used
    simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with eq | eq | eq
    · subst v
      rw [Function.comp_apply,target_first,← first,p.symm_apply_apply]
    · subst v
      rw [Function.comp_apply,target_second ordered,← second,p.symm_apply_apply]
    · subst v
      rw [Function.comp_apply,target_third ordered,← last,p.symm_apply_apply]
  · rintro ⟨_,_,paint,proper,_⟩
    exact ⟨paint,proper⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.ThreePort
