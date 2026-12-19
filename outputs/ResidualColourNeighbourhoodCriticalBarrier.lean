import ResidualColourNeighbourhoodComponentNative
import ResidualColourHighGirthAlterationWitness

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodComponent.CriticalBarrier

open Cslib.Logic.PL
open ColourApexFold (Colourable VertexCritical adjacent adjacent_iff adjacent_symm induce induced_adjacent)
open ColourApexFold.SquareParityPadding (Scoped Loopless)
open ColourApexFold.OnePortPeel (Enclosed frame mem_available)
open ColourApexFold.TwoPortProjection.Discovery (component mem_component neighbours mem_neighbours)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open StarHorn.Probe.Joint.LocalPositions.Sparse (LongCycles asSimple long_cycles_raw_pending)

set_option maxRecDepth 18000
set_option maxHeartbeats 900000

theorem critical_not_three_colourable {g : ColourGraph} {q : Nat}
    (enough : 3 ≤ q) (critical : VertexCritical g q) : ¬ Colourable g 3 := by
  rintro ⟨p,fits⟩
  apply critical.1
  refine ⟨fun v => Fin.castLE enough (p v),?_⟩
  intro u hu v hv edge same
  exact fits u hu v hv edge (Fin.ext (congrArg (@Fin.val q) same))

/-- A proper split with only one shared vertex would glue two smaller colourings. -/
theorem critical_enclosed_covers {g : ColourGraph} {q : Nat} {port : Option Nat} {r : List Nat}
    (critical : VertexCritical g q) (closed : Enclosed g port r) :
    ∀ v ∈ g.1, port = some v ∨ v ∈ r := by
  classical
  intro y live
  by_contra! missed
  let keep := g.1.filter (fun v => !r.contains v)
  have mem_keep {v : Nat} : v ∈ keep ↔ v ∈ g.1 ∧ v ∉ r := by simp [keep]
  obtain ⟨x,used⟩ := List.exists_mem_of_ne_nil _ closed.nonempty
  have missingInside : y ∉ border g port r := fun h => (mem_border.mp h).2.elim missed.1 missed.2
  obtain ⟨inside,insideFits⟩ := critical.2 (border g port r) (fun _ h => (mem_border.mp h).1)
    ⟨y,live,missingInside⟩
  obtain ⟨outside,outsideFits⟩ := critical.2 keep (fun _ h => (mem_keep.mp h).1)
    ⟨x,closed.contained used,fun h => (mem_keep.mp h).2 used⟩
  let shift : Fin q ≃ Fin q := port.elim (Equiv.refl _) (fun v => Equiv.swap (inside v) (outside v))
  have agrees {v : Nat} (shared : port = some v) : shift (inside v) = outside v := by
    simp [shift,shared]
  let paint (v : Nat) := if v ∈ r then shift (inside v) else outside v
  have in_colour {u : Nat} (h : u ∈ r) : paint u = shift (inside u) := ite_eq_left h
  have out_colour {u : Nat} (h : u ∉ r) : paint u = outside u := ite_eq_right h
  have inside_mem {u : Nat} (h : u ∈ r) : u ∈ border g port r :=
    mem_border.mpr ⟨closed.contained h,Or.inr h⟩
  have protects {u v : Nat} (hu : u ∈ r) (hv : v ∈ g.1) (edge : adjacent g u v = true) : paint u ≠ paint v := by
    rw [in_colour hu]
    have fits {v' : Nat} (atSide : v' ∈ border g port r) (link : adjacent g u v' = true) :
        shift (inside u) ≠ shift (inside v') :=
      fun same => insideFits u (inside_mem hu) v' atSide ((induced_adjacent (inside_mem hu) atSide).trans link)
        (shift.injective same)
    rcases closed.closed u hu v hv edge with shared | alsoInside
    · rw [out_colour (closed.outside v shared).2,← agrees shared]
      exact fits (mem_border.mpr ⟨hv,Or.inl shared⟩) edge
    · rw [in_colour alsoInside]
      exact fits (inside_mem alsoInside) edge
  apply critical.1
  refine ⟨paint,?_⟩
  intro u hu v hv edge
  by_cases h : u ∈ r
  · exact protects h hv edge
  by_cases j : v ∈ r
  · exact (protects j hu ((adjacent_symm g v u).trans edge)).symm
  rw [out_colour h,out_colour j]
  have a := mem_keep.mpr ⟨hu,h⟩
  have b := mem_keep.mpr ⟨hv,j⟩
  exact outsideFits u a v b ((induced_adjacent a b).trans edge)

theorem critical_frame_connected {g : ColourGraph} {q : Nat} (critical : VertexCritical g q)
    {port : Option Nat} (listed : port ∈ ports g) {u v : Nat} (hu : u ∈ (frame g port).1)
    (hv : v ∈ (frame g port).1) : Merge.Walk (frame g port).2 u v := by
  let r := component (frame g port,u)
  have part : r ∈ regions (frame g port) := by
    rw [regions_eq_flood]
    exact List.mem_dedup.mpr (List.mem_map_of_mem hu)
  have still := critical_enclosed_covers critical (region_enclosed listed part) v (mem_available.mp hv).1
  exact (mem_component.mp (still.resolve_left (mem_available.mp hv).2)).2

/-- A strict deletion would turn the critical graph into a colourable induced subgraph. -/
theorem locate_none_on_critical {g : ColourGraph} {q : Nat} (enough : 3 ≤ q)
    (unique : g.1.Nodup) (critical : VertexCritical g q) : locate g = none := by
  classical
  cases result : locate g with
  | none => rfl
  | some h =>
    obtain ⟨port,listed,rfl,shorter⟩ := locate_exact result
    have contained := (trim_is_induced g port).1.subset
    have missing : ∃ v ∈ g.1, v ∉ (trim g port).1 := by
      by_contra! everywhere
      exact (Nat.not_le_of_gt shorter) (unique.length_le_of_subset everywhere)
    have reduced : Colourable (trim g port) q := critical.2 _ contained missing
    exact (critical.1 ((trim_exact_at_least_three enough listed).mp reduced)).elim

theorem run_same_if_no_proposal {g : ColourGraph} (stopped : locate g = none) : run g = g := by
  have first : tick (false,g) = (true,g) := by simp [tick,stopped]
  have fixed : tick (true,g) = (true,g) := rfl
  change (tick^[g.1.length+1] (false,g)).2 = g
  rw [Function.iterate_succ_apply,first,Function.iterate_fixed fixed]

theorem solve_graph_eq_saturation_on_critical (cap : Nat) {g : ColourGraph} {q : Nat}
    (enough : 3 ≤ q) (scope : Scoped g) (unique : g.1.Nodup) (critical : VertexCritical g q) :
    solveGraph cap g = Saturation.solveGraph cap g := by
  have guardFails : NeighbourhoodThird.guard g = false := Bool.eq_false_iff.mpr
    (fun yes => critical_not_three_colourable enough critical (NeighbourhoodThird.guard_sound scope yes))
  have same := run_same_if_no_proposal (locate_none_on_critical enough unique critical)
  simp [solveGraph,guardFails,fromReduction,same]

private theorem incident_of_large_degree {g : ColourGraph} {cap : Nat}
    (degree : StarHorn.Probe.ShortCycles.LargeDegree g cap) : Incident g := by
  intro v live
  have many := degree v live
  have nonempty : neighbours g v ≠ [] := by
    intro empty
    rw [empty,List.length_nil] at many
    omega
  obtain ⟨u,seen⟩ := List.exists_mem_of_ne_nil _ nonempty
  rcases adjacent_iff.mp (mem_neighbours.mp seen).2.2 with forward | reverse
  · exact ⟨(v,u),forward,Or.inl rfl⟩
  · exact ⟨(u,v),reverse,Or.inr rfl⟩

theorem raw_stalls_on_critical_high_girth (cap : Nat) {g : ColourGraph} {q : Nat}
    (enough : 3 ≤ q) (scope : Scoped g) (unique : g.1.Nodup) (loopless : Loopless g)
    (critical : VertexCritical g q) (degree : StarHorn.Probe.ShortCycles.LargeDegree g cap)
    (long : LongCycles (asSimple g loopless) 20) :
    readColourGraph (paritySource (rawColourQuery g)) = some g ∧ solveCNF cap (rawColourQuery g) = none := by
  have exactly : readColourGraph (paritySource (rawColourQuery g)) = some g := by
    rw [raw_colour_source_exact (incident_of_large_degree degree),read_colour_recovers scope loopless,
      List.dedup_eq_self.mpr unique]
  refine ⟨exactly,?_⟩
  have old := long_cycles_raw_pending scope loopless degree long
  have missed : Saturation.solveGraph cap g = none := by
    simpa only [Saturation.solveCNF,exactly,Option.bind_some] using old
  simp only [solveCNF,exactly,Option.bind_some,
    solve_graph_eq_saturation_on_critical cap enough scope unique critical,missed]

/-- For any fixed cap, the actual decoder can read counterexamples requiring arbitrarily many colours. -/
theorem exists_critical_raw_undecided (cap q : Nat) (bound : cap+3 ≤ q) :
    ∃ g : ColourGraph, VertexCritical g q ∧ run g = g ∧
      readColourGraph (paritySource (rawColourQuery g)) = some g ∧
      (∀ r ∈ rawColourQuery g, r.length ≤ 3) ∧ ¬ (rawColourQuery g).Satisfiable ∧
      solveCNF cap (rawColourQuery g) = none := by
  obtain ⟨g,loopless,scope,unique,degree,long,critical⟩ :=
    CanonicalResidual.HighGirthAlteration.exists_vertex_critical_high_girth cap q bound
  have enough : 3 ≤ q := by omega
  have same := run_same_if_no_proposal (locate_none_on_critical enough unique critical)
  obtain ⟨decoded,stalled⟩ := raw_stalls_on_critical_high_girth cap enough scope unique loopless critical degree long
  have negative : ¬ (rawColourQuery g).Satisfiable := fun sat =>
    critical_not_three_colourable enough critical
      ((colour_query_exact scope loopless).mp ((raw_colour_query_exact g).mp sat))
  exact ⟨g,critical,same,decoded,raw_colour_width g,negative,stalled⟩

#print axioms trim_models_at_least_three
#print axioms trim_exact_at_least_three
#print axioms CanonicalResidual.HighGirthAlteration.exists_vertex_critical_high_girth
#print axioms critical_enclosed_covers
#print axioms critical_frame_connected
#print axioms locate_none_on_critical
#print axioms run_same_if_no_proposal
#print axioms solve_graph_eq_saturation_on_critical
#print axioms raw_stalls_on_critical_high_girth
#print axioms exists_critical_raw_undecided

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodComponent.CriticalBarrier
