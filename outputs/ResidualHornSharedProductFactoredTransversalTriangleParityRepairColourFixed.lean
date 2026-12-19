import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColour

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseVolume (Query Satisfiable)
open ColourApexFold (Colourable adjacent_iff)
open ColourApexFold.SquareParityPadding (Loopless Scoped)
open ColourApexFold.DegreeAttachment (attach source_vertex attach_scope attach_min_degree attach_short_cycle_free attach_exact)
open ColourApexFold.TwoPortProjection.Discovery (neighbours mem_neighbours)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color key exterior forbid outside_data outside_used)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame
  (lit rows Standard stableBase stable_scoped stable_free stable_nonempty stable_exact)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors (decidePrepared)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

private theorem visible_key {g : ColourGraph} (covered : Scoped g) (free : Loopless g) {v : Nat}
    (found : v ∈ (repairFrame (colourQuery g)).vars) : ∃ u ∈ g.1, ∃ c : Color, key u c = v := by
  obtain ⟨r,hr,b,read⟩ := CNF.mem_vars.mp found
  rw [colour_frame_view covered free] at hr
  rcases List.mem_append.mp hr with rowSource | edgeSource
  · obtain ⟨r,used,rfl⟩ := List.mem_map.mp rowSource
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp used
    simp only [invertRow,CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.row,List.map_map,Function.comp_def] at read
    obtain ⟨c,_,eq⟩ := List.mem_map.mp read
    exact ⟨u,List.mem_dedup.mp hu,c,congrArg Prod.fst eq⟩
  · obtain ⟨r,used,rfl⟩ := List.mem_map.mp edgeSource
    obtain ⟨e,he,c,rfl⟩ := outside_data used
    change (v,b) ∈ [(key e.1 c,true),(key e.2 c,true)] at read
    simp only [List.mem_cons,List.not_mem_nil,or_false] at read
    rcases read with first | second
    · exact ⟨e.1,(covered e he).1,c,(congrArg Prod.fst first).symm⟩
    · exact ⟨e.2,(covered e he).2,c,(congrArg Prod.fst second).symm⟩

theorem colour_frame_balanced {g : ColourGraph} (covered : Scoped g) (free : Loopless g)
    (incident : Incident g) : PureSweep.BothSigns (repairFrame (colourQuery g)) := by
  intro v used bit
  obtain ⟨u,hu,c,rfl⟩ := visible_key covered free used
  rw [colour_frame_view covered free]
  cases bit with
  | false =>
    refine ⟨invertRow (colourRow u),List.mem_append_left _ (List.mem_map_of_mem ?_),?_⟩
    · exact List.mem_map_of_mem (List.mem_dedup.mpr hu)
    · simp only [invertRow,CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.row,List.map_map,Function.comp_def]
      exact List.mem_map_of_mem (List.mem_finRange c)
  | true =>
    obtain ⟨e,he,atEnd⟩ := incident u hu
    refine ⟨invertRow (forbid e c),List.mem_append_right _ (List.mem_map_of_mem (outside_used he c)),?_⟩
    change (key u c,true) ∈ [(key e.1 c,true),(key e.2 c,true)]
    rcases atEnd with first | second
    · simp [first]
    · simp [second]

theorem colour_closed_frame {g : ColourGraph} (covered : Scoped g) (free : Loopless g) (incident : Incident g) :
    closedRepairFrame (colourQuery g) = repairFrame (colourQuery g) :=
  PureSweep.prepare_of_both (colour_frame_balanced covered free incident)

theorem colour_terminal_declines {g : ColourGraph} (covered : Scoped g) (free : Loopless g)
    (incident : Incident g) (nonempty : g.1 ≠ []) : solvePureRepair (colourQuery g) = none := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
  have keep : invertRow (colourRow v) ∈ repairFrame (colourQuery g) := by
    rw [colour_frame_view covered free]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_dedup.mpr hv)))
  have wide : ((repairFrame (colourQuery g)).all fun r => decide (r.length ≤ 2)) = false := by
    apply Bool.eq_false_iff.mpr
    intro narrow
    have conflict := of_decide_eq_true (List.all_eq_true.mp narrow _ keep)
    change 3 ≤ 2 at conflict
    omega
  simp [solvePureRepair,colour_ready,colour_closed_frame covered free incident,decidePrepared,wide]

def ClosedDefectInput (q : Query) : Prop :=
  repairReady q = true ∧
  (∀ e ∈ q.1,e.vars.length = 3 ∧ e.rhs = false) ∧
  (∀ r ∈ q.2,r.length = 2 ∧ ∀ l ∈ r,l.2 = true) ∧
  repairCore q = q.2 ∧ closedRepairFrame q = repairFrame q ∧ solvePureRepair q = none

theorem colour_query_is_closed {g : ColourGraph} (covered : Scoped g) (free : Loopless g)
    (incident : Incident g) (nonempty : g.1 ≠ []) : ClosedDefectInput (colourQuery g) := by
  refine ⟨colour_ready g,?_,?_,colour_pruning_fixed covered free,colour_closed_frame covered free incident,
    colour_terminal_declines covered free incident nonempty⟩
  · intro e he
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    exact ⟨rfl,rfl⟩
  · exact fun _ hr => colour_edges_positive hr

def sourceGraph (g : Standard) : ColourGraph := attach 4 (stableBase g)

def hardImage (g : Standard) : Query := colourQuery (sourceGraph g)

theorem source_scope (g : Standard) : Scoped (sourceGraph g) := attach_scope (stable_scoped g)

theorem source_loopless (g : Standard) : Loopless (sourceGraph g) :=
  (attach_short_cycle_free (d := 4) (stable_scoped g) (stable_free g)).noLoop

theorem source_incident (g : Standard) : Incident (sourceGraph g) := by
  intro v hv
  have bound := attach_min_degree 4 (stableBase g) v hv
  have nonempty : neighbours (sourceGraph g) v ≠ [] := by
    intro nil
    change 4 ≤ (neighbours (sourceGraph g) v).length at bound
    simp [nil] at bound
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ nonempty
  rcases adjacent_iff.mp (mem_neighbours.mp hw).2.2 with forward | backward
  · exact ⟨(v,w),forward,Or.inl rfl⟩
  · exact ⟨(w,v),backward,Or.inr rfl⟩

theorem hard_image_closed (g : Standard) : ClosedDefectInput (hardImage g) := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (stable_nonempty g)
  have kept : v ∈ (sourceGraph g).1 := source_vertex hv
  exact colour_query_is_closed (source_scope g) (source_loopless g) (source_incident g)
    (fun empty => List.not_mem_nil (empty ▸ kept))

theorem hard_image_exact (g : Standard) : Satisfiable (hardImage g) ↔ g ∈ ThreeColoring :=
  (colour_query_exact (source_scope g) (source_loopless g)).trans
    ((attach_exact (stable_scoped g)).trans (stable_exact g))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
