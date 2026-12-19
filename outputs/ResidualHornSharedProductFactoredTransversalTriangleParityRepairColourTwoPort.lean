import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourArticulation
import ResidualColourTwoPortProjection

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount

open ColourApexFold (Edge adjacent adjacent_symm induced_adjacent)
open ColourApexFold.TwoPortProjection (Enclosed interior exterior interior_member exterior_member phaseColour)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)
open scoped BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private def site {g : ColourGraph} (v : Nat) (used : v ∈ g.1) : Vertices g :=
  ⟨v,List.mem_toFinset.mpr used⟩

structure Ports (g : ColourGraph) (edge : Edge) : Prop where
  first : edge.1 ∈ g.1
  second : edge.2 ∈ g.1

theorem wholePorts {g : ColourGraph} {e : Edge} {r : List Nat} (ok : Enclosed g e r) :
    Ports g e :=
  ⟨ok.primary,ok.secondary⟩

theorem innerPorts (g : ColourGraph) (e : Edge) (r : List Nat) : Ports (interior g e r) e :=
  ⟨interior_member.mpr (Or.inl rfl),interior_member.mpr (Or.inr (Or.inl rfl))⟩

theorem outerPorts {g : ColourGraph} {e : Edge} {r : List Nat} (ok : Enclosed g e r) :
    Ports (exterior g r) e :=
  ⟨exterior_member.mpr ⟨ok.primary,ok.primaryOutside⟩,
    exterior_member.mpr ⟨ok.secondary,ok.secondaryOutside⟩⟩

def observe {g : ColourGraph} {e : Edge} (ports : Ports g e) (p : Paint g) : Color × Color :=
  (p (site e.1 ports.first),p (site e.2 ports.second))

noncomputable def portPaints {g : ColourGraph} {e : Edge} (ports : Ports g e) (c : Color × Color) :
    Finset (Paint g) :=
  (colourings g).filter fun p => observe ports p = c

noncomputable def phaseCount {g : ColourGraph} {e : Edge} (ports : Ports g e) (same : Bool) : Nat :=
  (portPaints ports (0,phaseColour same)).card

private abbrev Pinned {g : ColourGraph} {e : Edge} (ports : Ports g e) (c : Color × Color) :=
  ↥(portPaints ports c)

theorem in_portPaints {g : ColourGraph} {e : Edge} {ports : Ports g e}
    {c : Color × Color} {p : Paint g} : p ∈ portPaints ports c ↔ p ∈ colourings g ∧ observe ports p = c :=
  Finset.mem_filter

private def pinnedProper {g : ColourGraph} {e : Edge} {ports : Ports g e}
    {c : Color × Color} (p : Pinned ports c) : ProperPaint g :=
  ⟨p.val,(in_portPaints.mp p.property).1⟩

private theorem observe_pinned {g : ColourGraph} {e : Edge} {ports : Ports g e}
    {c : Color × Color} (p : Pinned ports c) : observe ports p.val = c :=
  (in_portPaints.mp p.property).2

private theorem innerSubset {g : ColourGraph} {e : Edge} {r : List Nat} (ok : Enclosed g e r) :
    (interior g e r).1 ⊆ g.1 := by
  intro v hv
  rcases interior_member.mp hv with eq | eq | inside
  · exact eq.symm ▸ ok.primary
  · exact eq.symm ▸ ok.secondary
  · exact ok.contained inside

private noncomputable def restrictPinned {g : ColourGraph} {e : Edge}
    (ports : Ports g e) {vertices : List Nat} (subset : vertices ⊆ g.1)
    (other : Ports (ColourApexFold.induce g vertices) e) {c : Color × Color} (p : Pinned ports c) :
    Pinned other c := by
  let paint (v : Vertices (ColourApexFold.induce g vertices)) : Color :=
    p.val (site v.val (subset (List.mem_toFinset.mp v.property)))
  refine ⟨paint,in_portPaints.mpr ⟨member_colours.mpr ?_,observe_pinned p⟩⟩
  intro v w link
  exact member_colours.mp (pinnedProper p).property _ _
    ((induced_adjacent (g := g) (List.mem_toFinset.mp v.property) (List.mem_toFinset.mp w.property)).symm.trans link)

private theorem cutEdges {g : ColourGraph} {e : Edge} {r : List Nat} (ok : Enclosed g e r)
    {v w : Nat} (hv : v ∈ g.1) (hw : w ∈ g.1) (link : adjacent g v w = true) :
    (v ∈ (interior g e r).1 ∧ w ∈ (interior g e r).1) ∨
      (v ∈ (exterior g r).1 ∧ w ∈ (exterior g r).1) := by
  by_cases inside : v ∈ r
  · exact Or.inl ⟨interior_member.mpr (Or.inr (Or.inr inside)),
      interior_member.mpr (ok.isolated v inside w hw link)⟩
  by_cases insideW : w ∈ r
  · exact Or.inl ⟨interior_member.mpr (ok.isolated w insideW v hv ((adjacent_symm g _ _).trans link)),
      interior_member.mpr (Or.inr (Or.inr insideW))⟩
  exact Or.inr ⟨exterior_member.mpr ⟨hv,inside⟩,exterior_member.mpr ⟨hw,insideW⟩⟩

private def patch {g : ColourGraph} {e : Edge} {r : List Nat} (_ok : Enclosed g e r)
    (a : Paint (interior g e r)) (b : Paint (exterior g r)) (v : Vertices g) : Color :=
  if h : v.val ∈ r then a (site v.val (interior_member.mpr (Or.inr (Or.inr h))))
  else b (site v.val (exterior_member.mpr ⟨List.mem_toFinset.mp v.property,h⟩))

private theorem patch_outer {g : ColourGraph} {e : Edge} {r : List Nat} (ok : Enclosed g e r)
    (a : Paint (interior g e r)) (b : Paint (exterior g r)) (v : Vertices g)
    (hv : v.val ∈ (exterior g r).1) : patch ok a b v = b (site v.val hv) := by
  simp only [patch,dite_eq_right (exterior_member.mp hv).2]

private theorem patch_inner {g : ColourGraph} {e : Edge} {r : List Nat} (ok : Enclosed g e r)
    {c : Color × Color} (a : Pinned (innerPorts g e r) c) (b : Pinned (outerPorts ok) c)
    (v : Vertices g) (hv : v.val ∈ (interior g e r).1) :
    patch ok a.val b.val v = a.val (site v.val hv) := by
  rcases interior_member.mp hv with atFirst | atSecond | inside
  · have same : v = site e.1 ok.primary := Subtype.ext atFirst
    subst v
    have agrees := congrArg Prod.fst ((observe_pinned b).trans (observe_pinned a).symm)
    rw [patch_outer ok _ _ _ (outerPorts ok).first]
    exact agrees
  · have same : v = site e.2 ok.secondary := Subtype.ext atSecond
    subst v
    have agrees := congrArg Prod.snd ((observe_pinned b).trans (observe_pinned a).symm)
    rw [patch_outer ok _ _ _ (outerPorts ok).second]
    exact agrees
  · simp only [patch,dite_eq_left inside]

private noncomputable def gluePinned {g : ColourGraph} {e : Edge} {r : List Nat} (ok : Enclosed g e r)
    {c : Color × Color} (a : Pinned (innerPorts g e r) c) (b : Pinned (outerPorts ok) c) :
    Pinned (wholePorts ok) c := by
  refine ⟨patch ok a.val b.val,in_portPaints.mpr ⟨member_colours.mpr ?_,?_⟩⟩
  · intro v w link
    rcases cutEdges ok (List.mem_toFinset.mp v.property) (List.mem_toFinset.mp w.property) link with left | right
    · rw [patch_inner ok a b v left.1,patch_inner ok a b w left.2]
      exact member_colours.mp (pinnedProper a).property _ _ ((induced_adjacent (g := g) left.1 left.2).trans link)
    · rw [patch_outer ok a.val b.val v right.1,patch_outer ok a.val b.val w right.2]
      exact member_colours.mp (pinnedProper b).property _ _ ((induced_adjacent (g := g) right.1 right.2).trans link)
  · change (patch ok a.val b.val (site e.1 ok.primary),patch ok a.val b.val (site e.2 ok.secondary)) = c
    rw [patch_outer ok _ _ _ (outerPorts ok).first,patch_outer ok _ _ _ (outerPorts ok).second]
    exact observe_pinned b

private noncomputable def splitPinned {g : ColourGraph} {e : Edge} {r : List Nat} (ok : Enclosed g e r)
    (c : Color × Color) : Pinned (wholePorts ok) c ≃
      Pinned (innerPorts g e r) c × Pinned (outerPorts ok) c where
  toFun p :=
    (restrictPinned (wholePorts ok) (innerSubset ok) (innerPorts g e r) p,
      restrictPinned (wholePorts ok) (fun _ h => (exterior_member.mp h).1) (outerPorts ok) p)
  invFun p := gluePinned ok p.1 p.2
  left_inv p := by
    apply Subtype.ext
    funext v
    have hv := List.mem_toFinset.mp v.property
    by_cases inside : v.val ∈ r
    · exact patch_inner ok _ _ v (interior_member.mpr (Or.inr (Or.inr inside)))
    · exact patch_outer ok _ _ v (exterior_member.mpr ⟨hv,inside⟩)
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> funext v
    · have hv := List.mem_toFinset.mp v.property
      exact patch_inner ok p.1 p.2 (site v.val (innerSubset ok hv)) hv
    · have hv := List.mem_toFinset.mp v.property
      exact patch_outer ok p.1.val p.2.val (site v.val (exterior_member.mp hv).1) hv

theorem pinned_split_count {g : ColourGraph} {e : Edge} {r : List Nat} (ok : Enclosed g e r)
    (c : Color × Color) :
    (portPaints (wholePorts ok) c).card =
      (portPaints (innerPorts g e r) c).card * (portPaints (outerPorts ok) c).card := by
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_congr (splitPinned ok c)

private noncomputable def recolour {g : ColourGraph} {e : Edge} (ports : Ports g e)
    {c d : Color × Color} (palette : Color ≃ Color) (first : palette c.1 = d.1)
    (second : palette c.2 = d.2) (p : Pinned ports c) : Pinned ports d := by
  refine ⟨fun v => palette (p.val v),in_portPaints.mpr ⟨member_colours.mpr ?_,?_⟩⟩
  · intro v w edge same
    exact (member_colours.mp (pinnedProper p).property v w edge) (palette.injective same)
  · change (palette ((observe ports p.val).1),palette ((observe ports p.val).2)) = d
    rw [observe_pinned p]
    exact Prod.ext first second

theorem palette_phase_count {g : ColourGraph} {e : Edge} (ports : Ports g e) (a b : Color) :
    (portPaints ports (a,b)).card = phaseCount ports (decide (a = b)) := by
  obtain ⟨p,first,second⟩ := ColourApexFold.TwoPortProjection.palette a b
  let iso : Pinned ports (0,phaseColour (decide (a = b))) ≃ Pinned ports (a,b) :=
    { toFun := recolour ports p first second
      invFun := recolour ports p.symm (p.symm_apply_eq.mpr first.symm) (p.symm_apply_eq.mpr second.symm)
      left_inv := fun f => Subtype.ext (funext fun v => p.symm_apply_apply (f.val v))
      right_inv := fun f => Subtype.ext (funext fun v => p.apply_symm_apply (f.val v)) }
  simpa only [phaseCount,Fintype.card_coe] using (Fintype.card_congr iso).symm

theorem phase_total_count {g : ColourGraph} {e : Edge} (ports : Ports g e) :
    (colourings g).card = 3 * phaseCount ports true + 6 * phaseCount ports false := by
  classical
  have byPorts := Finset.card_eq_sum_card_fiberwise (s := colourings g)
    (t := Finset.univ) (f := observe ports) (fun _ _ => Finset.mem_univ _)
  change (colourings g).card = ∑ c : Color × Color, (portPaints ports c).card at byPorts
  rw [byPorts,Fintype.sum_prod_type]
  simp only [palette_phase_count,Fin.sum_univ_three]
  norm_num
  omega

def combine (leftSame leftDifferent rightSame rightDifferent : Nat) : Nat :=
  3 * leftSame * rightSame + 6 * leftDifferent * rightDifferent

theorem two_port_count {g : ColourGraph} {e : Edge} {r : List Nat} (ok : Enclosed g e r) :
    (colourings g).card = combine
      (phaseCount (innerPorts g e r) true) (phaseCount (innerPorts g e r) false)
      (phaseCount (outerPorts ok) true) (phaseCount (outerPorts ok) false) := by
  rw [phase_total_count (wholePorts ok)]
  simp only [phaseCount,pinned_split_count ok,combine,Nat.mul_assoc]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount
