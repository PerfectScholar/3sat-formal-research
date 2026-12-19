import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourTwoPortManyNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount.CommonPair

open Cslib.Logic.PL
open ColourApexFold.TwoPortProjection.Discovery (Cut available frame component chooseComponent locate pairs smallComponent)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def fan : ColourGraph :=
  ([0,1,2,3,4],[(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)])

private def cut : Cut := (fan,(0,1))

private theorem walk_empty {u v : Nat} (path : Merge.Walk [] u v) : u = v := by
  cases path with
  | refl => rfl
  | tail _ link => rcases link with edge | edge <;> cases edge

private theorem fan_component (seed : Nat) (used : seed ∈ [2,3,4]) :
    component (frame cut,seed) = [seed] := by
  have edgeList : (frame cut).2 = [] := rfl
  have vertices : (frame cut).1 = [2,3,4] := rfl
  unfold component TerminalCut.Ports.flood
  rw [edgeList,vertices]
  have same : ∀ v, Merge.connected [] seed v = (v == seed) := by
    intro v
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun found => beq_iff_eq.mpr (walk_empty ((Merge.connected_exact _ _ _).mp found)).symm,
      fun tests => by
        have eq : v = seed := beq_iff_eq.mp tests
        subst v
        exact (Merge.connected_exact _ _ _).mpr .refl⟩
  simp only [List.filter_cons,same]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> decide +kernel

theorem fan_pieces : pieces cut = [[2],[3],[4]] := by
  unfold pieces ColourApexFold.TilePartialScan.parts
  change ([2,3,4].map fun seed => component (frame cut,seed)).dedup = _
  simp only [List.map_cons,List.map_nil,fan_component 2 (by decide),fan_component 3 (by decide),
    fan_component 4 (by decide)]
  rfl

private theorem fan_port_order : ∃ rest,pairs fan = (0,1) :: rest := ⟨_,rfl⟩

theorem fan_new_count : countGraphMany (boundedCount 1) fan = some 30 := by
  obtain ⟨rest,first⟩ := fan_port_order
  unfold countGraphMany
  rw [first]
  have atPair : countPair (boundedCount 1) cut = some 30 := by
    unfold countPair bothReports partsToCount
    rw [fan_pieces]
    rfl
  change ((0,1) :: rest).findSome? (fun e => countPair (boundedCount 1) (fan,e)) = _
  rw [List.findSome?_cons]
  change (match countPair (boundedCount 1) cut with
    | some n => some n
    | none => rest.findSome? (fun e => countPair (boundedCount 1) (fan,e))) = _
  rw [atPair]

theorem fan_old_undecided : countGraph 1 (boundedCount 1) fan = none := by
  have inside : smallComponent 1 (frame cut,2) = some [2] := by
    unfold smallComponent
    rw [fan_component 2 (by decide)]
    rfl
  have firstChoice : chooseComponent 1 (frame cut) = some [2] := by
    change (2 :: [3,4]).findSome? (fun s => smallComponent 1 (frame cut,s)) = _
    simp [inside]
  obtain ⟨rest,first⟩ := fan_port_order
  have selection : locate 1 fan = some ((0,1),[2]) := by
    unfold locate
    rw [first]
    have offer : ColourApexFold.TwoPortProjection.Discovery.offer 1 cut = some ((0,1),[2]) := by
      unfold ColourApexFold.TwoPortProjection.Discovery.offer
      rw [firstChoice]
      rfl
    simpa only [List.findSome?_cons,offer]
  unfold countGraph
  rw [selection]
  rfl

private theorem fan_raw_read : readColourGraph (paritySource (rawColourQuery fan)) = some fan := by
  have incident : Incident fan := by
    intro v used
    change v ∈ ([0,1,2,3,4] : List Nat) at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0,2),by decide,Or.inl rfl⟩
    · exact ⟨(1,2),by decide,Or.inl rfl⟩
    · exact ⟨(0,2),by decide,Or.inr rfl⟩
    · exact ⟨(0,3),by decide,Or.inr rfl⟩
    · exact ⟨(0,4),by decide,Or.inr rfl⟩
  have scope : ColourApexFold.SquareParityPadding.Scoped fan := by
    intro e used
    simp only [fan,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have loopless : ColourApexFold.SquareParityPadding.Loopless fan := by
    intro e used
    simp only [fan,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [raw_colour_source_exact incident,read_colour_recovers scope loopless]
  rfl

theorem fan_raw_count : countManyCNF 1 (rawColourQuery fan) = some 30 := by
  unfold countManyCNF
  rw [fan_raw_read]
  exact fan_new_count

theorem fan_raw_old_undecided : countColourTwoPortCNF 1 (boundedCount 1) (rawColourQuery fan) = none := by
  unfold countColourTwoPortCNF
  rw [fan_raw_read]
  exact fan_old_undecided

theorem unresolved_factors_replay :
    decidePhases (productReport [none,some 0,some 4],productReport [some 0,none]) = some false ∧
      decidePhases (productReport [some 2,some 3],productReport [none]) = some true ∧
      decidePhases (productReport [none],productReport [some 0]) = none := by decide +kernel

#print axioms pieces_separate
#print axioms pieces_cover
#print axioms phase_count_many
#print axioms pieces_phase_factor
#print axioms counted_parts_budget
#print axioms product_report_exact
#print axioms phase_reports_exact
#print axioms two_phase_zeros_decide
#print axioms solve_many_cnf_of_small_parts
#print axioms count_many_cnf_exact
#print axioms solve_many_cnf_exact
#print axioms count_many_cnf_poly
#print axioms solve_many_cnf_poly
#print axioms fan_new_count
#print axioms fan_old_undecided
#print axioms fan_raw_count
#print axioms fan_raw_old_undecided
#print axioms unresolved_factors_replay

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount.CommonPair
