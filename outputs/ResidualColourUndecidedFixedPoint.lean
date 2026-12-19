import ResidualColourCyclicCoverBarrier
import ResidualColourNeighbourhoodComponentControls

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodComponent

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Colourable adjacent)
open ColourApexFold.SquareParityPadding (Scoped Loopless)
open ColourApexFold.OnePortPeel (frame mem_available)
open ColourApexFold.TwoPortProjection.Discovery (component mem_component)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame (Standard stable_poly)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (exterior)
open CanonicalResidual.ColourCyclicCover (RawUndecided exists_opposite_raw_undecided)

set_option maxRecDepth 18500
set_option maxHeartbeats 1300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev L := encList E
private abbrev H := encPair V L
private abbrev B := encBool
private abbrev C := encCNF

/-- An isolated vertex would form a removable singleton at the no-port cut. -/
theorem run_incident (g : ColourGraph) : Incident (run g) := by
  let h := run g
  intro v live
  by_contra isolated
  let r := component (frame h none,v)
  have available : v ∈ (frame h none).1 := mem_available.mpr ⟨live,by simp⟩
  have part : r ∈ regions (frame h none) := by
    rw [regions_eq_flood]
    exact List.mem_dedup.mpr (List.mem_map_of_mem available)
  have stays {x : Nat} (walk : Merge.Walk (frame h none).2 v x) : x = v := by
    induction walk with
    | refl => rfl
    | @tail a b _ edge ih =>
      subst a
      rcases edge with direct | reverse
      · exact (isolated ⟨(v,b),(List.mem_filter.mp direct).1,Or.inl rfl⟩).elim
      · exact (isolated ⟨(b,v),(List.mem_filter.mp reverse).1,Or.inr rfl⟩).elim
  have noEdges : (piece h none r).2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e used
    have origin := List.mem_filter.mp used
    have first : e.1 ∈ border h none r := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp origin.2).1
    have within : e.1 ∈ r := (mem_border.mp first).2.resolve_left (by simp)
    exact isolated ⟨e,origin.1,Or.inl (stays (mem_component.mp within).2)⟩
  have accepted : NeighbourhoodThird.guard (piece h none r) = true :=
    (NeighbourhoodThird.guard_iff _).mpr (.inl ⟨fun _ => false,by simp [noEdges]⟩)
  have rejected := fixed_point_has_no_removable_region g (by simp [ports]) part
  exact Bool.false_ne_true (rejected.symm.trans accepted)

theorem stalled_reduction_is_raw_fixed_point (cap : Nat) {g : ColourGraph}
    (scope : Scoped g) (free : Loopless g) (unique : g.1.Nodup)
    (stalls : NeighbourhoodThird.solveGraph cap (run g) = none) : RawUndecided cap (run g) := by
  let h := run g
  change NeighbourhoodThird.solveGraph cap h = none at stalls
  have reduced := rounds_valid g (fuel g)
  have hScope := run_scoped scope
  have hFree : Loopless h := fun e used => free e (reduced.edges.subset used)
  have hUnique : h.1.Nodup := unique.sublist reduced.names
  have read : readColourGraph (paritySource (rawColourQuery h)) = some h := by
    rw [raw_colour_source_exact (run_incident g),read_colour_recovers hScope hFree,List.dedup_eq_self.mpr hUnique]
  have same : run h = h := CriticalBarrier.run_same_if_no_proposal (run_fixed g)
  have guardFails : NeighbourhoodThird.guard h = false := by
    apply Bool.eq_false_iff.mpr
    intro succeeds
    simp only [NeighbourhoodThird.solveGraph,succeeds,ite_true,Option.some_ne_none] at stalls
  have no : Saturation.solveGraph cap h = none := by
    simpa only [NeighbourhoodThird.solveGraph,guardFails,Bool.false_eq_true,ite_false] using stalls
  refine ⟨read,raw_colour_width h,same,?_⟩
  change solveCNF cap (rawColourQuery h) = none
  unfold solveCNF
  rw [read]
  change solveGraph cap h = none
  simp only [solveGraph,guardFails,Bool.false_eq_true,ite_false,fromReduction,same,Nat.lt_irrefl,no]

private def chooseFixedPoint (cap : Nat) (yes no g : ColourGraph) : ColourGraph :=
  let h := run g
  (NeighbourhoodThird.solveGraph cap h).elim h (fun answer => if answer then yes else no)

private theorem choose_fixed_point_poly (cap : Nat) (yes no : ColourGraph) :
    ComputableInPolyTime (chooseFixedPoint cap yes no) H H := by
  have onAnswer : ComputableInPolyTime
      (fun p : ColourGraph × Bool => if p.2 then yes else no) (encPair H B) H :=
    (snd H B).ite (const yes) (const no)
  exact (optionElimWithInput (body := fun (_ : ColourGraph) (answer : Bool) => if answer then yes else no)
    ((NeighbourhoodThird.solve_graph_poly cap).comp run_poly) run_poly onAnswer).of_enc_eq (fun _ => rfl)

theorem choose_fixed_point_exact (cap : Nat) {yes no g : ColourGraph} (scope : Scoped g)
    (free : Loopless g) (unique : g.1.Nodup) (yesFixed : RawUndecided cap yes) (noFixed : RawUndecided cap no)
    (yesSat : (rawColourQuery yes).Satisfiable) (noUnsat : ¬ (rawColourQuery no).Satisfiable) :
    RawUndecided cap (chooseFixedPoint cap yes no g) ∧
      ((rawColourQuery (chooseFixedPoint cap yes no g)).Satisfiable ↔ Colourable g 3) := by
  let h := run g
  have exactRun : Colourable h 3 ↔ Colourable g 3 := run_exact g
  have hScope := run_scoped scope
  cases found : NeighbourhoodThird.solveGraph cap h with
  | none =>
    have selected : chooseFixedPoint cap yes no g = h := by
      change (NeighbourhoodThird.solveGraph cap h).elim h _ = h
      rw [found]
      rfl
    rw [selected]
    have hFree : Loopless h := fun e used => free e ((rounds_valid g (fuel g)).edges.subset used)
    have exactRaw := (raw_colour_query_exact h).trans (colour_query_exact hScope hFree)
    exact ⟨stalled_reduction_is_raw_fixed_point cap scope free unique found,exactRaw.trans exactRun⟩
  | some answer =>
    have selected : chooseFixedPoint cap yes no g = (if answer then yes else no) := by
      change (NeighbourhoodThird.solveGraph cap h).elim h _ = _
      rw [found]
      rfl
    rw [selected]
    have exactAnswer := (NeighbourhoodThird.solve_graph_exact cap hScope found).trans exactRun
    cases answer with
    | false =>
      have noColouring : ¬ Colourable g 3 := fun valid => Bool.false_ne_true (exactAnswer.mpr valid)
      exact ⟨noFixed,fun sat => (noUnsat sat).elim,fun valid => (noColouring valid).elim⟩
    | true =>
      have colouring : Colourable g 3 := exactAnswer.mp rfl
      exact ⟨yesFixed,fun _ => colouring,fun _ => yesSat⟩

private def hardStart (g : Standard) : ColourGraph := ((sourceGraph g).1.dedup,(sourceGraph g).2)

private theorem hard_start_poly : ComputableInPolyTime hardStart encGraph H :=
  (((AutarkyProfile.dedup_poly N).comp (fst V L)).prod (snd V L)).comp
    ((ColourApexFold.DegreeAttachment.attach_poly 4).comp stable_poly)

private theorem hard_start_scope (g : Standard) : Scoped (hardStart g) := by
  intro e used
  obtain ⟨u,v⟩ := source_scope g e used
  exact ⟨List.mem_dedup.mpr u,List.mem_dedup.mpr v⟩

private theorem hard_start_exact (g : Standard) : Colourable (hardStart g) 3 ↔ g ∈ ThreeColoring := by
  have normalizedQuery : colourQuery (hardStart g) = hardImage g := by
    simp [hardStart,hardImage,colourQuery,exterior,List.dedup_idem]
  rw [← colour_query_exact (hard_start_scope g) (show Loopless (hardStart g) from source_loopless g),normalizedQuery]
  exact hard_image_exact g

theorem exists_reduction_to_raw_fixed_points (cap : Nat) :
    ∃ reduce : Standard → CNF Nat, ComputableInPolyTime reduce encGraph C ∧
      ∀ g, (∃ h, RawUndecided cap h ∧ reduce g = rawColourQuery h) ∧
        ((reduce g).Satisfiable ↔ g ∈ ThreeColoring) := by
  obtain ⟨base,_,noFixed,noUnsat,yesFixed,yesSat⟩ := exists_opposite_raw_undecided cap
  let yes : ColourGraph := ColourCyclicCover.lift base
  let choose : ColourGraph → ColourGraph := chooseFixedPoint cap yes base
  refine ⟨rawColourQuery ∘ choose ∘ hardStart,
    raw_colour_query_poly.comp ((choose_fixed_point_poly cap yes base).comp hard_start_poly),?_⟩
  intro g
  obtain ⟨fixed,exactGraph⟩ := choose_fixed_point_exact cap (yes := yes) (no := base) (g := hardStart g)
    (hard_start_scope g) (source_loopless g) (List.nodup_dedup _) yesFixed noFixed yesSat noUnsat
  exact ⟨⟨choose (hardStart g),fixed,rfl⟩,exactGraph.trans (hard_start_exact g)⟩

theorem exists_three_sat_reduction_to_raw_fixed_points (cap : Nat) :
    ∃ reduce : CNF Nat → CNF Nat, ComputableInPolyTime reduce C C ∧
      ∀ f, (∃ h, RawUndecided cap h ∧ reduce f = rawColourQuery h) ∧
        ((reduce f).Satisfiable ↔ f ∈ ThreeSAT) := by
  obtain ⟨toGraph,graphTime,graphExact⟩ := polyTimeReducible_ThreeSAT_ThreeColoring
  obtain ⟨reduce,time,checked⟩ := exists_reduction_to_raw_fixed_points cap
  exact ⟨reduce ∘ toGraph,time.comp graphTime,fun f =>
    ⟨(checked (toGraph f)).1,(checked (toGraph f)).2.trans (graphExact f).symm⟩⟩

def RawFixedPointSAT (cap : Nat) : Set (CNF Nat) :=
  {f | (∃ g, RawUndecided cap g ∧ f = rawColourQuery g) ∧ f.Satisfiable}

theorem colour_to_undecided_fixed_points (cap : Nat) :
    PolyTimeReducible encGraph C ThreeColoring (RawFixedPointSAT cap) := by
  obtain ⟨reduce,time,exactReduction⟩ := exists_reduction_to_raw_fixed_points cap
  exact ⟨reduce,time,fun g => ⟨fun yes => ⟨(exactReduction g).1,(exactReduction g).2.mpr yes⟩,
    fun yes => (exactReduction g).2.mp yes.2⟩⟩

theorem three_sat_to_undecided_fixed_points (cap : Nat) :
    PolyTimeReducible C C ThreeSAT (RawFixedPointSAT cap) :=
  polyTimeReducible_ThreeSAT_ThreeColoring.trans (colour_to_undecided_fixed_points cap)

theorem undecided_fixed_points_npHard (cap : Nat) : NPHard C (RawFixedPointSAT cap) :=
  ThreeColoring_npHard.trans (colour_to_undecided_fixed_points cap)

theorem P_eq_NP_if_decides_raw_fixed_points (cap : Nat) (solve : CNF Nat → Bool)
    (time : ComputableInPolyTime solve C B)
    (exact : ∀ g, RawUndecided cap g → (solve (rawColourQuery g) = true ↔ (rawColourQuery g).Satisfiable))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  obtain ⟨reduce,reduceTime,exactReduction⟩ := exists_reduction_to_raw_fixed_points cap
  apply ThreeColoring_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨solve ∘ reduce,time.comp reduceTime,fun g => ?_⟩
  obtain ⟨⟨h,fixed,eq⟩,sat⟩ := exactReduction g
  have correct : solve (reduce g) = true ↔ (reduce g).Satisfiable := by
    rw [eq]
    exact exact h fixed
  exact sat.symm.trans correct.symm

#print axioms run_incident
#print axioms stalled_reduction_is_raw_fixed_point
#print axioms choose_fixed_point_exact
#print axioms exists_reduction_to_raw_fixed_points
#print axioms exists_three_sat_reduction_to_raw_fixed_points
#print axioms three_sat_to_undecided_fixed_points
#print axioms undecided_fixed_points_npHard
#print axioms P_eq_NP_if_decides_raw_fixed_points

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodComponent
