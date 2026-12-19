import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourTwoPortBounded
import ResidualColourTerminalPaddingHardness

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge Proper Colourable adjacent adjacent_iff induced_adjacent)
open ColourApexFold.TwoPortProjection (Enclosed exterior interior phaseColour)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame (Standard)
open ColourApexFold.SquareParityPadding (Scoped Loopless)

namespace LeafPorts

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

namespace Host

def high (g : ColourGraph) : Prop := ∀ v ∈ g.1, 6 ≤ v

structure Ready (g : ColourGraph) : Prop where
  highLabels : high g
  scope : Scoped g
  first : 6 ∈ g.1
  second : 18 ∈ g.1
  joined : adjacent g 6 18 = true

end Host

def ports : Edge := (0,1)

def leaves : List Edge := [(0,6),(1,18)]

def path : List Edge := [(0,2),(2,3),(3,1)]

def region : List Nat := [2,3]

def outside (g : ColourGraph) : ColourGraph := (0 :: 1 :: g.1,leaves ++ g.2)

def separated (g : ColourGraph) : ColourGraph :=
  (0 :: 1 :: region ++ g.1,path ++ (leaves ++ g.2))

theorem outside_ports (g : ColourGraph) : Ports (outside g) ports :=
  ⟨by simp [outside,ports],by simp [outside,ports]⟩

private theorem proper_of_edges {g : ColourGraph} {paint : Nat → Color}
    (proper : ∀ e ∈ g.2,paint e.1 ≠ paint e.2) : Proper g paint := by
  intro u _ v _ link
  rcases adjacent_iff.mp link with forward | backward
  · exact proper (u,v) forward
  · exact (proper (v,u) backward).symm

private theorem proper_edges {g : ColourGraph} {paint : Nat → Color} (scope : Scoped g)
    (proper : Proper g paint) {e : Edge} (used : e ∈ g.2) : paint e.1 ≠ paint e.2 :=
  proper _ (scope e used).1 _ (scope e used).2 (adjacent_iff.mpr (Or.inl used))

private theorem palette_for_leaves {a b : Color} (different : a ≠ b) (same : Bool) :
    ∃ p : Color ≃ Color, p a ≠ 0 ∧ p b ≠ phaseColour same := by
  obtain ⟨back,pa,pb⟩ := ColourApexFold.TwoPortProjection.palette a b
  let dest : Color := if same then 2 else 0
  have destDifferent : (1 : Color) ≠ dest := by cases same <;> decide
  obtain ⟨next,qa,qb⟩ := ColourApexFold.TwoPortProjection.palette 1 dest
  have pb' : back 1 = b := by simpa [different,phaseColour] using pb
  have qb' : next 1 = dest := by simpa [destDifferent,phaseColour] using qb
  refine ⟨back.symm.trans next,?_,?_⟩
  · change next (back.symm a) ≠ 0
    rw [← pa,Equiv.symm_apply_apply,qa]
    decide
  · change next (back.symm b) ≠ phaseColour same
    rw [← pb',Equiv.symm_apply_apply,qb']
    cases same <;> decide

private theorem fixed_positive {g : ColourGraph} {e : Edge} (live : Ports g e) (same : Bool) :
    0 < phaseCount live same ↔ ∃ paint : Nat → Color, Proper g paint ∧
      paint e.1 = 0 ∧ paint e.2 = phaseColour same := by
  rw [phaseCount,Finset.card_pos]
  constructor
  · rintro ⟨p,used⟩
    obtain ⟨fit,pins⟩ := in_portPaints.mp used
    let paint (v : Nat) : Color :=
      if h : v ∈ g.1 then p ⟨v,List.mem_toFinset.mpr h⟩ else 0
    have proper : Proper g paint := by
      intro u hu v hv link
      simp only [paint,dite_eq_left hu,dite_eq_left hv]
      exact member_colours.mp fit _ _ link
    refine ⟨paint,proper,?_,?_⟩
    · simp only [paint,dite_eq_left live.first]
      exact congrArg Prod.fst pins
    · simp only [paint,dite_eq_left live.second]
      exact congrArg Prod.snd pins
  · rintro ⟨paint,proper,first,second⟩
    refine ⟨fun v => paint v.val,in_portPaints.mpr ⟨member_colours.mpr ?_,Prod.ext first second⟩⟩
    intro u v link
    exact proper _ (List.mem_toFinset.mp u.property) _ (List.mem_toFinset.mp v.property) link

theorem outside_phase_exact {g : ColourGraph} (ready : Host.Ready g) (same : Bool) :
    0 < phaseCount (outside_ports g) same ↔ Colourable g 3 := by
  rw [fixed_positive]
  constructor
  · rintro ⟨paint,proper,_,_⟩
    refine ⟨paint,proper_of_edges ?_⟩
    intro e used
    exact proper e.1 (by simp [outside,(ready.scope e used).1]) e.2
      (by simp [outside,(ready.scope e used).2])
      (adjacent_iff.mpr (Or.inl (List.mem_append_right _ used)))
  · rintro ⟨paint,proper⟩
    obtain ⟨p,p0,p1⟩ := palette_for_leaves (proper 6 ready.first 18 ready.second ready.joined) same
    let extend (v : Nat) : Color := if v = 0 then 0 else if v = 1 then phaseColour same else p (paint v)
    have kept (v : Nat) (used : v ∈ g.1) : extend v = p (paint v) := by
      have high := ready.highLabels v used
      have zero : v ≠ 0 := by omega
      have one : v ≠ 1 := by omega
      simp [extend,zero,one]
    refine ⟨extend,proper_of_edges ?_,by simp [extend,ports],by simp [extend,ports]⟩
    intro e used
    rcases List.mem_append.mp used with edge | edge
    · simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at edge
      rcases edge with rfl | rfl
      · simpa [extend] using p0.symm
      · simpa [extend] using p1.symm
    · rw [kept _ (ready.scope e edge).1,kept _ (ready.scope e edge).2]
      exact fun bad => proper_edges ready.scope proper edge (p.injective bad)

private theorem stays_outside {g : ColourGraph} (ready : Host.Ready g) {v : Nat} (used : v ∈ g.1) :
    v ∉ region := by
  have limit := ready.highLabels v used
  simp only [region,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem valid_split {g : ColourGraph} (ready : Host.Ready g) : Enclosed (separated g) ports region := by
  refine ⟨by simp [separated,ports],by simp [separated,ports],by decide,
    fun v used => List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_append_left _ used)))),
    by decide,by decide,?_⟩
  intro x hx y _ link
  have near : ∀ e ∈ path, e.1 = ports.1 ∨ e.1 = ports.2 ∨ e.1 ∈ region := by decide +kernel
  have far : ∀ e ∈ path, e.2 = ports.1 ∨ e.2 = ports.2 ∨ e.2 ∈ region := by decide +kernel
  have source {e : Edge} (used : e ∈ (separated g).2) (atEnd : e.1 = x ∨ e.2 = x) : e ∈ path := by
    rcases List.mem_append.mp used with inside | old
    · exact inside
    rcases List.mem_append.mp old with leaf | host
    · have apart : ∀ e ∈ leaves,e.1 ∉ region ∧ e.2 ∉ region := by decide +kernel
      exact False.elim (atEnd.elim (fun h => (apart e leaf).1 (h ▸ hx)) (fun h => (apart e leaf).2 (h ▸ hx)))
    · exact False.elim (atEnd.elim
        (fun h => stays_outside ready (ready.scope e host).1 (h ▸ hx))
        (fun h => stays_outside ready (ready.scope e host).2 (h ▸ hx)))
  rcases adjacent_iff.mp link with forward | backward
  · exact far _ (source forward (Or.inl rfl))
  · exact near _ (source backward (Or.inr rfl))

theorem exterior_eq {g : ColourGraph} (ready : Host.Ready g) :
    exterior (separated g) region = outside g := by
  have vertices : (separated g).1.filter (fun v => !region.contains v) = (outside g).1 := by
    have kept : g.1.filter (fun v => !region.contains v) = g.1 := by
      apply List.filter_eq_self.mpr
      intro v used
      simpa [List.contains_iff_mem] using stays_outside ready used
    simp only [separated,outside,region,List.cons_append,List.nil_append,List.filter_cons]
    change 0 :: 1 :: g.1.filter (fun v => !region.contains v) = 0 :: 1 :: g.1
    rw [kept]
  change ColourApexFold.induce (separated g) _ = outside g
  rw [vertices]
  have kept : (leaves ++ g.2).filter (fun e => (outside g).1.contains e.1 && (outside g).1.contains e.2) =
      leaves ++ g.2 := by
    apply List.filter_eq_self.mpr
    intro e used
    have ends : e.1 ∈ (outside g).1 ∧ e.2 ∈ (outside g).1 := by
      rcases List.mem_append.mp used with leaf | host
      · simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at leaf
        rcases leaf with rfl | rfl
        · simp [outside,ready.first]
        · simp [outside,ready.second]
      · simp [outside,(ready.scope e host).1,(ready.scope e host).2]
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr ends.1,List.contains_iff_mem.mpr ends.2⟩
  have gone : path.filter (fun e => (outside g).1.contains e.1 && (outside g).1.contains e.2) = [] := by
    have noTwo : 2 ∉ g.1 := fun used => by have h := ready.highLabels 2 used; omega
    have noThree : 3 ∉ g.1 := fun used => by have h := ready.highLabels 3 used; omega
    simp [path,outside,noTwo,noThree]
  change ((outside g).1,(path ++ (leaves ++ g.2)).filter _) = outside g
  rw [List.filter_append,gone,kept]
  rfl

theorem separated_scoped {g : ColourGraph} (ready : Host.Ready g) : Scoped (separated g) := by
  intro e used
  rcases List.mem_append.mp used with inside | outside
  · have fixture : ∀ e ∈ path, e.1 ∈ [0,1,2,3] ∧ e.2 ∈ [0,1,2,3] := by decide +kernel
    exact ⟨List.mem_append_left _ (fixture _ inside).1,List.mem_append_left _ (fixture _ inside).2⟩
  rcases List.mem_append.mp outside with leaf | host
  · simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at leaf
    rcases leaf with rfl | rfl
    · simp [separated,ready.first,region]
    · simp [separated,ready.second,region]
  · exact ⟨List.mem_append_right _ (ready.scope e host).1,List.mem_append_right _ (ready.scope e host).2⟩

theorem separated_loopless {g : ColourGraph} (loopless : Loopless g) : Loopless (separated g) := by
  intro e used
  rcases List.mem_append.mp used with internal | old
  · exact (by decide +kernel : ∀ e ∈ path, e.1 ≠ e.2) e internal
  rcases List.mem_append.mp old with leaf | host
  · exact (by decide +kernel : ∀ e ∈ leaves, e.1 ≠ e.2) e leaf
  · exact loopless e host

theorem separated_incident {g : ColourGraph} (incident : Incident g) : Incident (separated g) := by
  intro v hv
  rcases List.mem_append.mp hv with pathVertex | host
  · have pathIncident : ∀ v ∈ [0,1,2,3], ∃ e ∈ path,e.1 = v ∨ e.2 = v := by decide +kernel
    obtain ⟨e,used,atEnd⟩ := pathIncident _ pathVertex
    exact ⟨e,List.mem_append_left _ used,atEnd⟩
  · obtain ⟨e,used,atEnd⟩ := incident _ host
    exact ⟨e,List.mem_append_right _ (List.mem_append_right _ used),atEnd⟩

theorem separated_exact {g : ColourGraph} (ready : Host.Ready g) :
    Colourable (separated g) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,proper⟩
    refine ⟨paint,proper_of_edges ?_⟩
    intro e used
    exact proper e.1 (List.mem_append_right _ (ready.scope e used).1) e.2
      (List.mem_append_right _ (ready.scope e used).2)
      (adjacent_iff.mpr (Or.inl (List.mem_append_right _ (List.mem_append_right _ used))))
  · intro colour
    obtain ⟨paint,proper,pin0,pin1⟩ := (fixed_positive (outside_ports g) true).mp
      ((outside_phase_exact ready true).mpr colour)
    have first : paint 0 = 0 := pin0
    have last : paint 1 = 0 := pin1
    let fill (v : Nat) : Color := if v = 2 then 1 else if v = 3 then 2 else paint v
    have readOutside (v : Nat) (used : v ∈ (outside g).1) : fill v = paint v := by
      have outsideRegion : v ∉ region := (ColourApexFold.TwoPortProjection.exterior_member.mp
        ((exterior_eq ready).symm ▸ used)).2
      simp only [region,List.mem_cons,List.not_mem_nil,or_false,not_or] at outsideRegion
      simp [fill,outsideRegion.1,outsideRegion.2]
    have scopeOutside : Scoped (outside g) := by
      rw [← exterior_eq ready]
      exact ColourApexFold.TwoPortProjection.exterior_scoped _ _
    refine ⟨fill,proper_of_edges ?_⟩
    intro e used
    rcases List.mem_append.mp used with small | outsideEdge
    · simp only [path,List.mem_cons,List.not_mem_nil,or_false] at small
      rcases small with rfl | rfl | rfl
      · simp [fill,first]
      · change (1 : Color) ≠ 2
        decide
      · simp [fill,last]
    · have ends := scopeOutside e outsideEdge
      rw [readOutside _ ends.1,readOutside _ ends.2]
      exact proper_edges scopeOutside proper outsideEdge

end LeafPorts
end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount
