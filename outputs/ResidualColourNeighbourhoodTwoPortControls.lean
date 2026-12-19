import ResidualColourNeighbourhoodTwoPortNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodTwoPort

open Cslib.Logic.PL
open ColourApexFold
open ColourApexFold.SquareParityPadding (Scoped)
open ColourApexFold.TwoPortProjection
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (Bipartite)

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

def doubleLinked : Graph :=
  (List.range 14,[(0,1),(1,2),(2,3),(3,4),(4,0),(5,6),(6,7),(7,8),(8,9),(9,5),
    (0,10),(10,11),(11,5),(1,12),(12,13),(13,6)])

private def adjacentCut : Proposal := (doubleLinked,(0,1),[2,3,4])
private def separatedCut : Proposal := (doubleLinked,(10,12),[0,1,2,3,4])

private def colours (third second : List Nat) (v : Nat) : Fin 3 :=
  if third.contains v then 2 else if second.contains v then 1 else 0

private theorem phase_from_paint (cap : Nat) {p : Proposal} {same : Bool} {root : Nat}
    (unblocked : (same && adjacent (localGraph p).1 (localGraph p).2.1 (localGraph p).2.2) = false)
    (painter : Nat → Fin 3) (live : root ∈ (impose (localGraph p) same).1)
    (edges : (impose (localGraph p) same).2.all (fun e => painter e.1 != painter e.2) = true)
    (classes : (impose (localGraph p) same).1.all
      (fun v => (painter v == 2) == (shadows (impose (localGraph p) same) root).contains v) = true) :
    solvePhase cap (localGraph p) same = some true := by
  let g := impose (localGraph p) same
  have covered : Scoped g := PairQuotient.normalize_scoped _
  have proper : Proper g painter := by
    intro u _ v _ edge
    rcases adjacent_iff.mp edge with direct | reverse
    · exact bne_iff_ne.mp (List.all_eq_true.mp edges _ direct)
    · exact (bne_iff_ne.mp (List.all_eq_true.mp edges _ reverse)).symm
  have pass : NeighbourhoodThird.guard g = true := by
    apply (NeighbourhoodThird.guard_iff g).mpr
    refine Or.inr ⟨root,live,(NeighbourhoodThird.accepts_set_iff_colour_class covered _).mpr ⟨painter,proper,?_⟩⟩
    intro v used
    have member := beq_iff_eq.mp (List.all_eq_true.mp classes v used)
    rw [← beq_iff_eq,← List.contains_iff_mem,member]
  unfold solvePhase
  rw [unblocked]
  change (if NeighbourhoodThird.guard g then some true else Saturation.solveGraph cap g) = _
  simp only [pass,ite_true]

theorem adjacent_cut_requires_different (cap : Nat) :
    phaseTable cap (localGraph adjacentCut) = some (false,true) := by
  have equalFails : solvePhase cap (localGraph adjacentCut) true = some false := by
    have bad : (true && adjacent (localGraph adjacentCut).1 (localGraph adjacentCut).2.1
        (localGraph adjacentCut).2.2) = true := by decide
    simp only [solvePhase,bad,ite_true]
  have differentPasses : solvePhase cap (localGraph adjacentCut) false = some true :=
    phase_from_paint cap (root := 0) rfl (colours [1,4] [3]) (by decide) (by decide) (by decide)
  simp only [phaseTable,equalFails,differentPasses,Option.bind_some,Option.map_some]

theorem separated_cut_allows_both (cap : Nat) :
    phaseTable cap (localGraph separatedCut) = some (true,true) := by
  have equalPasses : solvePhase cap (localGraph separatedCut) true = some true :=
    phase_from_paint cap (root := 2) (by decide) (colours [1,3] [0]) (by decide) (by decide) (by decide)
  have differentPasses : solvePhase cap (localGraph separatedCut) false = some true :=
    phase_from_paint cap (root := 10) rfl (colours [0,12] [2,4]) (by decide) (by decide) (by decide)
  simp only [phaseTable,equalPasses,differentPasses,Option.bind_some,Option.map_some]

theorem separated_cut_drops_interior (cap : Nat) :
    project cap separatedCut = some (some (PairQuotient.normalize (exterior doubleLinked [0,1,2,3,4]))) := by
  have report : project cap separatedCut = some (rewrite doubleLinked (10,12) [0,1,2,3,4] true true) := by
    simp only [project,separated_cut_allows_both,Option.map_some]
    rfl
  exact report

theorem double_linked_colourable : Colourable doubleLinked 3 := by
  let p (v : Nat) : Fin 3 := ([0,1,0,1,2,0,1,0,1,2,1,2,0,2] : List (Fin 3)).getD v 0
  have fits : doubleLinked.2.all (fun e => p e.1 != p e.2) = true := by decide
  refine ⟨p,fun u _ v _ edge => ?_⟩
  rcases adjacent_iff.mp edge with direct | reverse
  · exact bne_iff_ne.mp (List.all_eq_true.mp fits _ direct)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp fits _ reverse)).symm

private def links (g : Graph) (start : Nat) : List Nat → Bool
  | [] => true
  | v :: rest => adjacent g start v && links g v rest

private theorem link_walk {g : Graph} {start v : Nat} {tail : List Nat}
    (valid : links g start tail = true) (used : v ∈ start :: tail) : Merge.Walk g.2 start v := by
  induction tail generalizing start with
  | nil => obtain rfl := List.mem_singleton.mp used; exact .refl
  | cons a rest ih =>
    rcases List.mem_cons.mp used with rfl | later
    · exact .refl
    · have steps := Bool.and_eq_true_iff.mp valid
      exact (Relation.ReflTransGen.single (r := Merge.Arc g.2) (adjacent_iff.mp steps.1)).trans (ih steps.2 later)

private theorem reverse_walk {es : List Edge} {u v : Nat} (path : Merge.Walk es u v) :
    Merge.Walk es v u := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact (Relation.ReflTransGen.single (r := Merge.Arc es) (Or.symm edge)).trans ih

private def tour : List Nat := [0,4,3,2,1,12,13,6,7,8,9,5,11,10]

private def cutTour (port : Option Nat) : List Nat :=
  port.elim tour (fun v => tour.drop (tour.idxOf v + 1) ++ tour.take (tour.idxOf v))

private def checksTour (port : Option Nat) : Bool :=
  let off := OnePortPeel.frame doubleLinked port
  match cutTour port with
  | [] => false
  | u :: tail => links off u tail && off.1.all (u :: tail).contains

private theorem double_connected_off_port {port : Option Nat} (listed : port ∈ NeighbourhoodComponent.ports doubleLinked)
    {u v : Nat} (hu : u ∈ (OnePortPeel.frame doubleLinked port).1)
    (hv : v ∈ (OnePortPeel.frame doubleLinked port).1) :
    Merge.Walk (OnePortPeel.frame doubleLinked port).2 u v := by
  have checked : (NeighbourhoodComponent.ports doubleLinked).all checksTour = true := by decide
  have good := List.all_eq_true.mp checked port listed
  unfold checksTour at good
  cases path : cutTour port with
  | nil =>
    rw [path] at good
    contradiction
  | cons start tail =>
    rw [path] at good
    have valid := Bool.and_eq_true_iff.mp good
    have toward (w : Nat) (seen : w ∈ (OnePortPeel.frame doubleLinked port).1) :=
      link_walk valid.1 (List.contains_iff_mem.mp (List.all_eq_true.mp valid.2 w seen))
    exact (reverse_walk (toward u hu)).trans (toward v hv)

private theorem double_linked_guard_fails : NeighbourhoodThird.guard doubleLinked = false := by
  let first : List Edge := [(0,1),(1,2),(2,3),(3,4),(4,0)]
  let second := first.map (fun e => (e.1+5,e.2+5))
  have oddFirst : ¬ Bipartite first := fun yes => Bool.false_ne_true
    (NeighbourhoodThird.pentagon_uses_third_colour.1.symm.trans ((NeighbourhoodThird.accepts_empty_iff first).mpr yes))
  have oddSecond : ¬ Bipartite second := by
    rintro ⟨side,different⟩
    exact oddFirst ⟨fun v => side (v+5),fun e used => different _ (List.mem_map_of_mem used)⟩
  have firstPresent : first.all doubleLinked.2.contains = true := by decide
  refine NeighbourhoodThird.guard_blocked_by_two
    (fun _ used => List.contains_iff_mem.mp (List.all_eq_true.mp firstPresent _ used)) oddFirst oddSecond ?_
  let kept (v : Nat) := NeighbourhoodThird.outside doubleLinked.2 (shadows doubleLinked v)
  have result : doubleLinked.1.all (fun v => first.all (kept v).contains ||
      second.all (kept v).contains) = true := by decide
  intro v used
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp result v used)).imp
    (fun hit _ he => List.contains_iff_mem.mp (List.all_eq_true.mp hit _ he))
    (fun hit _ he => List.contains_iff_mem.mp (List.all_eq_true.mp hit _ he))

theorem double_linked_single_port_fixed : NeighbourhoodComponent.run doubleLinked = doubleLinked := by
  apply NeighbourhoodComponent.CriticalBarrier.run_same_if_no_proposal
  apply List.findSome?_eq_none_iff.mpr
  intro port listed
  let off := OnePortPeel.frame doubleLinked port
  let parts := NeighbourhoodComponent.regions off
  have covered : Scoped doubleLinked := by
    intro e used
    have all : doubleLinked.2.all (fun z => doubleLinked.1.contains z.1 && doubleLinked.1.contains z.2) = true := by decide
    simpa only [Bool.and_eq_true,List.contains_iff_mem] using List.all_eq_true.mp all e used
  have completer (r : List Nat) (used : r ∈ parts) (v : Nat) (present : v ∈ off.1) : v ∈ r := by
    rw [show parts = (off.1.map fun u => Discovery.component (off,u)).dedup from
      NeighbourhoodComponent.regions_eq_flood off] at used
    obtain ⟨seed,seedIn,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    exact Discovery.mem_component.mpr ⟨present,double_connected_off_port listed seedIn present⟩
  have borderFull {r : List Nat} (covers : off.1 ⊆ r) :
      NeighbourhoodComponent.border doubleLinked port r = doubleLinked.1 := by
    apply List.filter_eq_self.mpr
    intro v live
    by_cases atPort : port = some v
    · exact Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr atPort))
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr
        (covers (OnePortPeel.mem_available.mpr ⟨live,atPort⟩))))
  have allPending : NeighbourhoodComponent.pendingRegions doubleLinked port parts = parts := by
    apply List.filter_eq_self.mpr
    intro r used
    have names := borderFull (fun v live => completer r used v live)
    simp only [NeighbourhoodComponent.piece,names,OnePortPeel.induce_self covered,double_linked_guard_fails,Bool.not_false]
  have coversAll : off.1 ⊆ parts.flatten := by
    intro v live
    let r := Discovery.component (off,v)
    have used : r ∈ parts := by
      change r ∈ NeighbourhoodComponent.regions off
      rw [NeighbourhoodComponent.regions_eq_flood]
      exact List.mem_dedup.mpr (List.mem_map_of_mem live)
    exact List.mem_flatten.mpr ⟨r,used,completer r used v live⟩
  have same : NeighbourhoodComponent.trim doubleLinked port = doubleLinked := by
    change induce doubleLinked (NeighbourhoodComponent.border doubleLinked port
      (NeighbourhoodComponent.pendingRegions doubleLinked port parts).flatten) = doubleLinked
    rw [allPending,borderFull coversAll,OnePortPeel.induce_self covered]
  simp only [NeighbourhoodComponent.tryPort,same,Nat.lt_irrefl,ite_false]

private theorem double_linked_two_port_has_proposal (cap : Nat) : locate cap doubleLinked ≠ none := by
  let q : Discovery.Cut := (doubleLinked,(10,12))
  let off := Discovery.frame q
  let r : List Nat := [0,1,2,3,4]
  have closed : Enclosed doubleLinked (10,12) r := (closedCheck_exact separatedCut).mp (by decide)
  have stays := Discovery.component_in_enclosure (q := q) closed (seed := 0) (by decide)
  have same : Discovery.component (off,0) = r := by
    have order : off.1.filter r.contains = r := by decide
    change TerminalCut.Ports.flood off.2 off.1 0 = r
    conv_rhs => rw [← order]
    unfold TerminalCut.Ports.flood
    apply List.filter_congr
    intro v live
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hit
      exact List.contains_iff_mem.mpr (stays (List.mem_filter.mpr ⟨live,hit⟩))
    · intro hit
      exact (Merge.connected_exact ..).mpr
        (link_walk (g := off) (start := 0) (tail := [1,2,3,4]) (by decide) (List.contains_iff_mem.mp hit))
  have offered : r ∈ NeighbourhoodComponent.regions off := by
    rw [NeighbourhoodComponent.regions_eq_flood,← same]
    exact List.mem_dedup.mpr (List.mem_map_of_mem (by decide))
  exact locate_complete (g := doubleLinked) (e := (10,12)) (r := r) (by decide)
    offered (separated_cut_drops_interior cap)

theorem double_linked_two_port_strict (cap : Nat) :
    ∃ h, locate cap doubleLinked = some (some h) ∧ h.1.length < doubleLinked.1.length := by
  cases report : locate cap doubleLinked with
  | none => exact (double_linked_two_port_has_proposal cap report).elim
  | some out =>
    cases out with
    | none => exact ((locate_exact report).mpr double_linked_colourable).elim
    | some h => exact ⟨h,rfl,(locate_progress report).2.2⟩

#print axioms adjacent_cut_requires_different
#print axioms separated_cut_allows_both
#print axioms separated_cut_drops_interior
#print axioms double_linked_colourable
#print axioms double_linked_single_port_fixed
#print axioms double_linked_two_port_strict

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodTwoPort
