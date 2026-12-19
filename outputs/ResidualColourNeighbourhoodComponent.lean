import ResidualColourNeighbourhoodThirdNative
import ResidualColourCutFactor
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchGraph

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodComponent

open Cslib.Logic.PL
open ColourApexFold (Proper Colourable adjacent adjacent_iff adjacent_symm induce induced_adjacent)
open ColourApexFold.SquareParityPadding (Scoped)
open ColourApexFold.OnePortPeel (Enclosed frame available mem_available component_enclosed induced_scope)
open ColourApexFold.TwoPortProjection.Discovery (component mem_component)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open TerminalCut.IncidentEquality
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 18000
set_option maxHeartbeats 850000

def ports (g : ColourGraph) : List (Option Nat) := none :: g.1.dedup.map some

def readRegion (ns : List Nat) (table : GuardImplicationTable.Rows) (v : Nat) : List Nat :=
  ns.filter (fun u => GuardImplicationTable.path table (v,true) (u,true))

def regions (off : ColourGraph) : List (List Nat) :=
  let table := Batch.routes off.2
  (off.1.map (readRegion off.1 table)).dedup

theorem regions_eq_flood (off : ColourGraph) :
    regions off = (off.1.map fun v => component (off,v)).dedup := by
  unfold regions
  apply congrArg List.dedup
  apply List.map_congr_left
  intro seed _
  unfold readRegion component TerminalCut.Ports.flood
  apply List.filter_congr
  intro v _
  exact Bool.eq_iff_iff.mpr ((Batch.route_exact off.2 seed v).trans (Merge.connected_exact off.2 seed v).symm)

def border (g : ColourGraph) (port : Option Nat) (inside : List Nat) : List Nat :=
  g.1.filter (fun v => port == some v || inside.contains v)

def piece (g : ColourGraph) (port : Option Nat) (inside : List Nat) : ColourGraph :=
  induce g (border g port inside)

def pendingRegions (g : ColourGraph) (port : Option Nat) (parts : List (List Nat)) : List (List Nat) :=
  parts.filter (fun r => !NeighbourhoodThird.guard (piece g port r))

def trim (g : ColourGraph) (port : Option Nat) : ColourGraph :=
  piece g port (pendingRegions g port (regions (frame g port))).flatten

theorem mem_border {g : ColourGraph} {port : Option Nat} {r : List Nat} {v : Nat} :
    v ∈ border g port r ↔ v ∈ g.1 ∧ (port = some v ∨ v ∈ r) := by
  simp only [border,List.mem_filter,Bool.or_eq_true_iff,beq_iff_eq,List.contains_iff_mem]

theorem region_enclosed {g : ColourGraph} {port : Option Nat} {r : List Nat}
    (listed : port ∈ ports g) (part : r ∈ regions (frame g port)) : Enclosed g port r := by
  rw [regions_eq_flood] at part
  obtain ⟨seed,live,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp part)
  exact component_enclosed listed live

private theorem component_region {off : ColourGraph} {v : Nat} (live : v ∈ off.1) :
    component (off,v) ∈ regions off := by
  rw [regions_eq_flood]
  exact List.mem_dedup.mpr (List.mem_map_of_mem live)

private theorem component_at_member {off : ColourGraph} {r : List Nat} {v : Nat}
    (part : r ∈ regions off) (used : v ∈ r) : component (off,v) = r := by
  rw [regions_eq_flood] at part
  obtain ⟨seed,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp part)
  exact (TerminalCut.Ports.flood_same (mem_component.mp used).2).symm

private theorem member_own_component {off : ColourGraph} {v : Nat} (live : v ∈ off.1) :
    v ∈ component (off,v) := mem_component.mpr ⟨live,.refl⟩

private theorem member_pending {g : ColourGraph} {port : Option Nat} {parts : List (List Nat)} {r : List Nat} :
    r ∈ pendingRegions g port parts ↔ r ∈ parts ∧ NeighbourhoodThird.guard (piece g port r) = false := by
  simp only [pendingRegions,List.mem_filter,Bool.not_eq_true']

theorem retained_port {g : ColourGraph} {port : Option Nat} {v : Nat} (live : v ∈ g.1) (atPort : port = some v) :
    v ∈ (trim g port).1 := mem_border.mpr ⟨live,.inl atPort⟩

private theorem retains_rejected {g : ColourGraph} {port : Option Nat} {r : List Nat}
    (part : r ∈ regions (frame g port)) (miss : NeighbourhoodThird.guard (piece g port r) = false) :
    (piece g port r).1 ⊆ (trim g port).1 := by
  intro v used
  obtain ⟨live,atPort | occurs⟩ := mem_border.mp used
  · exact retained_port live atPort
  · exact mem_border.mpr ⟨live,.inr (List.mem_flatten.mpr ⟨r,member_pending.mpr ⟨part,miss⟩,occurs⟩)⟩

theorem accepted_region_removed {g : ColourGraph} {port : Option Nat} {r : List Nat}
    (listed : port ∈ ports g) (part : r ∈ regions (frame g port))
    (yes : NeighbourhoodThird.guard (piece g port r) = true) : ∀ v ∈ r, v ∉ (trim g port).1 := by
  intro v used stays
  obtain ⟨_,atPort | retained⟩ := mem_border.mp stays
  · exact (region_enclosed listed part).outside v atPort |>.2 used
  · obtain ⟨s,sPart,also⟩ := List.mem_flatten.mp retained
    obtain ⟨old,miss⟩ := member_pending.mp sPart
    have same := (component_at_member part used).symm.trans (component_at_member old also)
    rw [← same,yes] at miss
    contradiction

theorem trim_is_induced (g : ColourGraph) (port : Option Nat) :
    (trim g port).1.Sublist g.1 ∧ (trim g port).2.Sublist g.2 :=
  ⟨List.filter_sublist,List.filter_sublist⟩

private theorem anchor_paint {g : ColourGraph} {port : Option Nat} {r : List Nat} {k : Nat}
    (fits : Colourable (piece g port r) k) (outer : Nat → Fin k) :
    ∃ p : Nat → Fin k, Proper (piece g port r) p ∧ ∀ v, port = some v → p v = outer v := by
  obtain ⟨p,good⟩ := fits
  cases port with
  | none => exact ⟨p,good,by simp⟩
  | some root =>
    let swap := Equiv.swap (p root) (outer root)
    refine ⟨fun v => swap (p v),fun u hu v hv link eq => good u hu v hv link (swap.injective eq),?_⟩
    intro v same
    obtain rfl := Option.some.inj same
    exact Equiv.swap_apply_left _ _

/-- The same deletions preserve every palette of size at least three, with the surviving colours fixed. -/
theorem trim_models_at_least_three {g : ColourGraph} {port : Option Nat} {k : Nat}
    (enough : 3 ≤ k) (listed : port ∈ ports g) {outer : Nat → Fin k} (good : Proper (trim g port) outer) :
    ∃ paint : Nat → Fin k, Proper g paint ∧ ∀ v ∈ (trim g port).1, paint v = outer v := by
  classical
  let off := frame g port
  let ofVertex (v : Nat) := component (off,v)
  let accepts (r : List Nat) := NeighbourhoodThird.guard (piece g port r)
  have localExists (r : List Nat) (pass : accepts r = true) :
      ∃ p : Nat → Fin k, Proper (piece g port r) p ∧ ∀ v, port = some v → p v = outer v := by
    obtain ⟨p,proper⟩ := NeighbourhoodThird.guard_sound (induced_scope _ _) pass
    have widened : Colourable (piece g port r) k := by
      refine ⟨fun v => Fin.castLE enough (p v),?_⟩
      intro u hu v hv link same
      exact proper u hu v hv link (Fin.ext (congrArg (@Fin.val k) same))
    exact anchor_paint widened outer
  let localPaint (r : List Nat) : Nat → Fin k :=
    if h : accepts r = true then Classical.choose (localExists r h) else outer
  have aligned {r : List Nat} (pass : accepts r = true) :
      Proper (piece g port r) (localPaint r) ∧ ∀ v, port = some v → localPaint r v = outer v := by
    simpa [localPaint,pass] using Classical.choose_spec (localExists r pass)
  let paint (v : Nat) := if port = some v then outer v else localPaint (ofVertex v) v
  have onPiece {r : List Nat} (part : r ∈ regions off) (pass : accepts r = true)
      {v : Nat} (used : v ∈ (piece g port r).1) : paint v = localPaint r v := by
    by_cases h : port = some v
    · exact (show paint v = outer v from ite_eq_left h).trans ((aligned pass).2 v h).symm
    · have inRegion := (mem_border.mp used).2.resolve_left h
      simp only [paint,ite_eq_right h,ofVertex,component_at_member part inRegion]
  have onRest {v : Nat} (kept : v ∈ (trim g port).1) : paint v = outer v := by
    by_cases h : port = some v
    · exact ite_eq_left h
    · obtain ⟨r,stored,used⟩ := List.mem_flatten.mp ((mem_border.mp kept).2.resolve_left h)
      obtain ⟨part,fail⟩ := member_pending.mp stored
      have failed : ¬ accepts r = true := by simp [accepts,fail]
      have same : ofVertex v = r := component_at_member (off := off) part used
      simp only [paint,ite_eq_right h,same,localPaint,dite_eq_right failed]
  have protects {u v : Nat} (liveU : u ∈ g.1) (liveV : v ∈ g.1) (nonport : port ≠ some u)
      (link : adjacent g u v = true) : paint u ≠ paint v := by
    have inFrame : u ∈ off.1 := mem_available.mpr ⟨liveU,nonport⟩
    let r := ofVertex u
    have uIn : u ∈ r := member_own_component inFrame
    have part : r ∈ regions off := component_region inFrame
    have vIn := (region_enclosed listed part).closed u uIn v liveV link
    have first : u ∈ (piece g port r).1 := mem_border.mpr ⟨liveU,.inr uIn⟩
    have second : v ∈ (piece g port r).1 := mem_border.mpr ⟨liveV,vIn⟩
    cases pass : accepts r with
    | true =>
      rw [onPiece part pass first,onPiece part pass second]
      exact (aligned pass).1 u first v second ((induced_adjacent first second).trans link)
    | false =>
      have keepU := retains_rejected part pass first
      have keepV := retains_rejected part pass second
      rw [onRest keepU,onRest keepV]
      exact good u keepU v keepV ((induced_adjacent keepU keepV).trans link)
  refine ⟨paint,?_,fun _ h => onRest h⟩
  intro u hu v hv link
  by_cases a : port = some u
  · by_cases b : port = some v
    · have keepU := retained_port hu a
      have keepV := retained_port hv b
      rw [onRest keepU,onRest keepV]
      exact good u keepU v keepV ((induced_adjacent keepU keepV).trans link)
    · exact (protects hv hu b ((adjacent_symm g v u).trans link)).symm
  · exact protects hu hv a link

theorem trim_models {g : ColourGraph} {port : Option Nat} (listed : port ∈ ports g)
    {outer : Nat → Fin 3} (good : Proper (trim g port) outer) :
    ∃ paint : Nat → Fin 3, Proper g paint ∧ ∀ v ∈ (trim g port).1, paint v = outer v :=
  trim_models_at_least_three le_rfl listed good

theorem trim_exact_at_least_three {g : ColourGraph} {port : Option Nat} {k : Nat}
    (enough : 3 ≤ k) (listed : port ∈ ports g) : Colourable (trim g port) k ↔ Colourable g k := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨p,fit,_⟩ := trim_models_at_least_three enough listed good
    exact ⟨p,fit⟩
  · rintro ⟨p,fit⟩
    have contained := (trim_is_induced g port).1.subset
    refine ⟨p,fun u hu v hv edge => fit u (contained hu) v (contained hv) ?_⟩
    exact (induced_adjacent hu hv).symm.trans edge

theorem trim_exact {g : ColourGraph} {port : Option Nat} (listed : port ∈ ports g) :
    Colourable (trim g port) 3 ↔ Colourable g 3 := trim_exact_at_least_three le_rfl listed

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodComponent
