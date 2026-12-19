import ResidualColourNeighbourhoodComponentNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodComponent

open Cslib.Logic.PL
open ColourApexFold (Edge adjacent adjacent_iff)
open ColourApexFold.OnePortPeel (Enclosed frame component_inside induced_scope)
open ColourApexFold.TwoPortProjection.Discovery (component mem_component)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (Bipartite)

set_option maxRecDepth 5500
set_option maxHeartbeats 420000

theorem fixed_point_has_no_removable_region (g : ColourGraph) {port : Option Nat}
    (listed : port ∈ ports (run g)) {region : List Nat} (part : region ∈ regions (frame (run g) port)) :
    NeighbourhoodThird.guard (piece (run g) port region) = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨v,used⟩ := List.exists_mem_of_ne_nil _ (region_enclosed listed part).nonempty
  have removed := accepted_region_removed listed part pass v used
  have initial := (region_enclosed listed part).contained used
  have strict : (trim (run g) port).1.length < (run g).1.length := by
    by_contra! full
    have same := (trim_is_induced (run g) port).1.eq_of_length_le full
    exact removed (same.symm ▸ initial)
  have failed := List.findSome?_eq_none_iff.mp (run_fixed g) port listed
  simp [tryPort,strict] at failed

private def pentagon : ColourGraph := ([0,1,2,3,4],[(0,1),(1,2),(2,3),(3,4),(4,0)])

private def secondCycle : List Edge := pentagon.2.map (fun e => (e.1+5,e.2+5))

private def separate : ColourGraph := (pentagon.1 ++ pentagon.1.map (·+5),pentagon.2 ++ secondCycle)

private def linked : ColourGraph := ([10,11,5,6,7,8,9,0,1,2,3,4],separate.2 ++ [(0,10),(10,11),(11,5)])

private def emptyGraph : ColourGraph := ([],[])

private def checksEnclosure (g : ColourGraph) (p : Option Nat) (r : List Nat) : Bool :=
  r.all (fun u => (g.1.contains u && p != some u) &&
    g.1.all (fun v => !adjacent g u v || (p == some v || r.contains v)))

private theorem enclosure_of_check {g : ColourGraph} {p : Option Nat} {r : List Nat}
    (listed : p ∈ ports g) (nonempty : r ≠ []) (ok : checksEnclosure g p r = true) : Enclosed g p r := by
  have every (u : Nat) (used : u ∈ r) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok u used)
  refine ⟨nonempty,fun u used => List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (every u used).1).1,?_,?_⟩
  · intro v eql
    refine ⟨?_,fun used => (bne_iff_ne.mp (Bool.and_eq_true_iff.mp (every v used).1).2) eql⟩
    simpa [ports,eql] using listed
  · intro u used v live link
    have passed := List.all_eq_true.mp (every u used).2 v live
    simpa only [link,Bool.not_true,Bool.false_or,Bool.or_eq_true_iff,beq_iff_eq,List.contains_iff_mem] using passed

private def spine (off : ColourGraph) (u : Nat) : List Nat → Bool
  | [] => true
  | v::tail => adjacent off u v && spine off v tail

private theorem spine_reaches {off : ColourGraph} {seed v : Nat} {path : List Nat}
    (fits : spine off seed path = true) (used : v ∈ seed::path) : Merge.Walk off.2 seed v := by
  induction path generalizing seed with
  | nil => obtain rfl := List.mem_singleton.mp used; exact .refl
  | cons next tail ih =>
    rcases List.mem_cons.mp used with atSeed | later
    · exact atSeed ▸ .refl
    · have pass := Bool.and_eq_true_iff.mp fits
      have arc : Merge.Arc off.2 seed next := adjacent_iff.mp pass.1
      exact (Relation.ReflTransGen.single arc).trans (ih pass.2 later)

private theorem component_from_spine {g : ColourGraph} {p : Option Nat} {r path : List Nat} {root : Nat}
    (closed : Enclosed g p r) (rootIn : root ∈ r) (coverage : r ⊆ root::path)
    (fit : spine (frame g p) root path = true)
    (order : (frame g p).1.filter r.contains = r) : component (frame g p,root) = r := by
  change TerminalCut.Ports.flood (frame g p).2 (frame g p).1 root = r
  conv_rhs => rw [← order]
  unfold TerminalCut.Ports.flood
  apply List.filter_congr
  intro v live
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hit
    exact List.contains_iff_mem.mpr (component_inside closed rootIn (List.mem_filter.mpr ⟨live,hit⟩))
  · intro hit
    exact (Merge.connected_exact ..).mpr (spine_reaches fit (coverage (List.contains_iff_mem.mp hit)))

private theorem map_same_component {off : ColourGraph} {r : List Nat} {root : Nat}
    (seed : component (off,root) = r) : (r.map fun v => component (off,v)) = r.map (fun _ => r) := by
  apply List.map_congr_left
  intro v used
  have inComp : v ∈ component (off,root) := seed.symm ▸ used
  exact (TerminalCut.Ports.flood_same (mem_component.mp inComp).2).symm.trans seed

private theorem pass_of_paint {g : ColourGraph} {root : Nat}
    (scope : ColourApexFold.SquareParityPadding.Scoped g) (live : root ∈ g.1) (p : Nat → Fin 3)
    (edges : g.2.all (fun e => p e.1 != p e.2) = true)
    (colors : g.1.all (fun v => (p v == 2) == (ColourApexFold.shadows g root).contains v) = true) :
    NeighbourhoodThird.guard g = true := by
  apply (NeighbourhoodThird.guard_iff g).mpr
  refine .inr ⟨root,live,(NeighbourhoodThird.accepts_set_iff_colour_class scope _).mpr ⟨p,?_,?_⟩⟩
  · intro u _ v _ link
    rcases adjacent_iff.mp link with left | right
    · exact bne_iff_ne.mp (List.all_eq_true.mp edges _ left)
    · exact (bne_iff_ne.mp (List.all_eq_true.mp edges _ right)).symm
  · intro v used
    have same := beq_iff_eq.mp (List.all_eq_true.mp colors v used)
    rw [← beq_iff_eq,← List.contains_iff_mem,same]

private def leftCycle : List Nat := [0,1,2,3,4]
private def rightCycleWithTail : List Nat := [11,5,6,7,8,9]

private theorem linked_catalogue :
    regions (frame linked (some 10)) = [rightCycleWithTail,leftCycle] := by
  let off := frame linked (some 10)
  have first : component (off,11) = rightCycleWithTail :=
    component_from_spine (enclosure_of_check (by decide) (by decide) (by decide)) (by decide)
      (fun v h => h) (fit := show spine off 11 [5,6,7,8,9] = true by decide) (by decide)
  have second : component (off,0) = leftCycle :=
    component_from_spine (enclosure_of_check (by decide) (by decide) (by decide)) (by decide)
      (fun v h => h) (fit := show spine off 0 [1,2,3,4] = true by decide) (by decide)
  have ordered : off.1 = rightCycleWithTail ++ leftCycle := by
    decide
  rw [regions_eq_flood]
  change (off.1.map (fun v => component (off,v))).dedup = _
  rw [ordered,List.map_append,map_same_component first,map_same_component second]
  decide

theorem linked_cycles_trim_at_port : trim linked (some 10) = ([10],[]) := by
  let leftPaint (v : Nat) : Fin 3 := if ([10,1,4] : List Nat).contains v then 2 else if v = 3 then 1 else 0
  let rightPaint (v : Nat) : Fin 3 := if ([11,6,9] : List Nat).contains v then 2 else if v = 8 then 1 else 0
  have leftPass : NeighbourhoodThird.guard (piece linked (some 10) leftCycle) = true :=
    pass_of_paint (induced_scope _ _) (root := 0) (by decide) leftPaint (by decide) (by decide)
  have rightPass : NeighbourhoodThird.guard (piece linked (some 10) rightCycleWithTail) = true :=
    pass_of_paint (induced_scope _ _) (root := 5) (by decide) rightPaint (by decide) (by decide)
  unfold trim
  rw [linked_catalogue]
  simp only [pendingRegions,List.filter_cons,List.filter_nil,leftPass,rightPass,Bool.not_true]
  decide

theorem linked_guard_fails : NeighbourhoodThird.guard linked = false := by
  have oddFirst : ¬ Bipartite pentagon.2 := fun bi =>
    Bool.false_ne_true (NeighbourhoodThird.pentagon_uses_third_colour.1.symm.trans
      ((NeighbourhoodThird.accepts_empty_iff pentagon.2).mpr bi))
  have oddSecond : ¬ Bipartite secondCycle := by
    rintro ⟨side,different⟩
    apply oddFirst
    exact ⟨fun v => side (v+5),fun e used => different _ (List.mem_map_of_mem used)⟩
  refine NeighbourhoodThird.guard_blocked_by_two
    (fun _ used => List.mem_append_left _ (List.mem_append_left _ used)) oddFirst oddSecond ?_
  let kept (v : Nat) := NeighbourhoodThird.outside linked.2 (ColourApexFold.shadows linked v)
  have checked : linked.1.all (fun v => pentagon.2.all (kept v).contains ||
    secondCycle.all (kept v).contains) = true := by decide
  intro v used
  have one := Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked v used)
  exact one.imp (fun hit _ live => List.contains_iff_mem.mp (List.all_eq_true.mp hit _ live))
    (fun hit _ live => List.contains_iff_mem.mp (List.all_eq_true.mp hit _ live))

private theorem located_of_trial {g h : ColourGraph} {port : Option Nat} (listed : port ∈ ports g)
    (success : tryPort g port = some h) : ∃ next, locate g = some next ∧ next.1.length < g.1.length := by
  cases found : locate g with
  | none =>
    have no := List.findSome?_eq_none_iff.mp found port listed
    rw [success] at no
    contradiction
  | some next =>
    obtain ⟨_,_,_,smaller⟩ := locate_exact found
    exact ⟨next,rfl,smaller⟩

theorem linked_cycles_offer_strict_reduction :
    ∃ next, locate linked = some next ∧ next.1.length < linked.1.length := by
  have listed : some 10 ∈ ports linked := by decide
  have smaller : (trim linked (some 10)).1.length < linked.1.length := by
    rw [linked_cycles_trim_at_port]
    decide
  have offer : tryPort linked (some 10) = some ([10],[]) := by
    unfold tryPort
    rw [ite_eq_left smaller,linked_cycles_trim_at_port]
  exact located_of_trial listed offer

theorem solves_edgeless_reduction (cap : Nat) {g : ColourGraph}
    (smaller : (run g).1.length < g.1.length) (edgeless : (run g).2 = []) : solveGraph cap g = some true := by
  cases initial : NeighbourhoodThird.guard g <;> simp [solveGraph,initial,fromReduction,smaller,solveReduced,edgeless]

private def tetrahedron : ColourGraph := ([5,6,7,8],[(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)])

private def mixed : ColourGraph := (pentagon.1 ++ tetrahedron.1,pentagon.2 ++ tetrahedron.2)

private theorem pentagon_guard : NeighbourhoodThird.guard pentagon = true :=
  (NeighbourhoodThird.guard_iff _).mpr (.inr ⟨0,by decide,NeighbourhoodThird.pentagon_uses_third_colour.2⟩)

private theorem two_region_catalogue {off : ColourGraph} {left right : List Nat} {u v : Nat}
    (order : off.1 = left ++ right) (first : component (off,u) = left) (second : component (off,v) = right) :
    regions off = (left.map (fun _ => left) ++ right.map (fun _ => right)).dedup := by
  rw [regions_eq_flood,order,List.map_append,map_same_component first,map_same_component second]

theorem separate_cycles_trim_to_empty : trim separate none = emptyGraph := by
  let off := frame separate none
  let second := ([5,6,7,8,9] : List Nat)
  have leftPart : component (off,0) = leftCycle :=
    component_from_spine (enclosure_of_check (by decide) (by decide) (by decide)) (by decide)
      (fun v h => h) (fit := show spine off 0 [1,2,3,4] = true by decide) (by decide)
  have rightPart : component (off,5) = second :=
    component_from_spine (enclosure_of_check (by decide) (by decide) (by decide)) (by decide)
      (fun v h => h) (fit := show spine off 5 [6,7,8,9] = true by decide) (by decide)
  have order : off.1 = leftCycle ++ second := by decide
  have catalogue : regions off = [leftCycle,second] := (two_region_catalogue order leftPart rightPart).trans (by decide)
  have leftPass : NeighbourhoodThird.guard (piece separate none leftCycle) = true := pentagon_guard
  let paint (v : Nat) : Fin 3 := if ([6,9] : List Nat).contains v then 2 else if v = 8 then 1 else 0
  have rightPass : NeighbourhoodThird.guard (piece separate none second) = true :=
    pass_of_paint (induced_scope _ _) (root := 5) (by decide) paint (by decide) (by decide)
  unfold trim
  change piece separate none (pendingRegions separate none (regions off)).flatten = emptyGraph
  rw [catalogue]
  simp only [pendingRegions,List.filter_cons,List.filter_nil,leftPass,rightPass,Bool.not_true]
  decide

private theorem tetrahedron_guard_fails : NeighbourhoodThird.guard tetrahedron = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have scope : ColourApexFold.SquareParityPadding.Scoped tetrahedron := by
    intro e live
    have checked : tetrahedron.2.all (fun e => tetrahedron.1.contains e.1 && tetrahedron.1.contains e.2) = true := by decide
    simpa only [Bool.and_eq_true,List.contains_iff_mem] using List.all_eq_true.mp checked e live
  obtain ⟨p,proper⟩ := NeighbourhoodThird.guard_sound scope pass
  have live (i : Fin 4) : i.val+5 ∈ tetrahedron.1 := by fin_cases i <;> decide
  have connected (i j : Fin 4) (different : i ≠ j) : adjacent tetrahedron (i.val+5) (j.val+5) = true := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (different rfl).elim
  have injection : Function.Injective (fun i : Fin 4 => p (i.val+5)) := by
    intro i j eq
    by_contra different
    exact proper _ (live i) _ (live j) (connected i j different) eq
  have impossible := Fintype.card_le_of_injective _ injection
  simp at impossible

theorem trim_retains_unresolved_piece : trim mixed none = tetrahedron := by
  let off := frame mixed none
  have leftPart : component (off,0) = leftCycle :=
    component_from_spine (enclosure_of_check (by decide) (by decide) (by decide)) (by decide)
      (fun v h => h) (fit := show spine off 0 [1,2,3,4] = true by decide) (by decide)
  have rightPart : component (off,5) = tetrahedron.1 :=
    component_from_spine (enclosure_of_check (by decide) (by decide) (by decide)) (by decide)
      (fun v h => h) (fit := show spine off 5 [6,7,8] = true by decide) (by decide)
  have order : off.1 = leftCycle ++ tetrahedron.1 := by decide
  have catalogue : regions off = [leftCycle,tetrahedron.1] := (two_region_catalogue order leftPart rightPart).trans (by decide)
  have leftPass : NeighbourhoodThird.guard (piece mixed none leftCycle) = true := pentagon_guard
  have rightMiss : NeighbourhoodThird.guard (piece mixed none tetrahedron.1) = false := tetrahedron_guard_fails
  unfold trim
  change piece mixed none (pendingRegions mixed none (regions off)).flatten = tetrahedron
  rw [catalogue]
  simp only [pendingRegions,List.filter_cons,List.filter_nil,leftPass,rightMiss,Bool.not_true,Bool.not_false]
  decide

#print axioms linked_cycles_trim_at_port

#print axioms accepted_region_removed
#print axioms regions_eq_flood
#print axioms trim_models
#print axioms trim_exact
#print axioms rounds_valid
#print axioms run_fixed
#print axioms fixed_point_has_no_removable_region
#print axioms run_exact
#print axioms solve_cnf_exact
#print axioms keeps_prior_cnf
#print axioms regions_poly
#print axioms trim_poly
#print axioms run_poly
#print axioms solve_cnf_poly
#print axioms P_eq_NP_if_decides_remaining
#print axioms linked_guard_fails
#print axioms solves_edgeless_reduction
#print axioms linked_cycles_offer_strict_reduction
#print axioms separate_cycles_trim_to_empty
#print axioms trim_retains_unresolved_piece

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodComponent
