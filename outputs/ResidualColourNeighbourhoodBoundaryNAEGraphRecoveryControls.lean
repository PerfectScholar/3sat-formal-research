import ResidualColourNeighbourhoodBoundaryNAEGraphPivot

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery

open Cslib.Logic.PL
open Cslib.Complexity (EUThreeSAT)
open ColourApexFold (Graph Colourable adjacent_iff)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

private def scrambled (g : Graph) : Graph :=
  (g.1.reverse ++ g.1,(g.2.reverse.map fun (u,v) => (v,u)) ++ g.2)

private theorem scrambled_same (g : Graph) : SameGraph (scrambled g) g := by
  refine ⟨fun v => by simp [scrambled],fun u v => Bool.eq_iff_iff.mpr ?_⟩
  simp only [adjacent_iff,scrambled,List.mem_append,List.mem_map,List.mem_reverse]
  constructor
  · rintro ((⟨⟨a,b⟩,used,eq⟩ | edge) | (⟨⟨a,b⟩,used,eq⟩ | edge))
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact Or.inr used
    · exact Or.inl edge
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact Or.inl used
    · exact Or.inr edge
  · exact fun e => e.imp Or.inr Or.inr

private theorem positive_width : positiveSample.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff positiveSample).mp (by decide)

private theorem negative_width : negativeSample.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff negativeSample).mp (by decide)

theorem reordered_graphs_decide_opposite_controls :
    Join.solve (bank positiveSample) = none ∧ Join.solve (bank negativeSample) = none ∧
      solveGraph (scrambled (graph (bank positiveSample))) = some true ∧
      solveGraph (scrambled (graph (bank negativeSample))) = some false := by
  have positive := recover_exact.mpr ⟨positive_width,scrambled_same (graph (bank positiveSample))⟩
  have negative := recover_exact.mpr ⟨negative_width,scrambled_same (graph (bank negativeSample))⟩
  obtain ⟨_,_,posNone,negNone⟩ := covered_matched_replays
  have yes : solveSource positiveSample = some true := by decide +kernel
  have no : solveSource negativeSample = some false := by decide +kernel
  exact ⟨posNone,negNone,by simp [solveGraph,positive,yes],by simp [solveGraph,negative,no]⟩

theorem rebuild_retains_repeated_clause_occurrences :
    recover (scrambled (graph (bank (positiveSample ++ positiveSample)))) =
      some (positiveSample ++ positiveSample) :=
  recover_exact.mpr ⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide),
    scrambled_same (graph (bank (positiveSample ++ positiveSample)))⟩

theorem rebuild_rejects_extra_edge :
    let g := graph (bank positiveSample)
    recover (g.1,(2,2) :: g.2) = none := by
  decide +kernel

private def cycleSource : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(1,true),(2,true),(3,true)],
    [(2,true),(3,true),(4,true)],[(3,true),(4,true),(0,true)]]

theorem pivot_gate_still_partial :
    Colourable (graph (bank cycleSource)) 3 ∧ recover (graph (bank cycleSource)) = some cycleSource ∧
      solveGraph (graph (bank cycleSource)) = none := by
  have width := (EUThreeSAT.syntaxCheck_iff cycleSource).mp (by decide)
  have read : recover (graph (bank cycleSource)) = some cycleSource :=
    recover_exact.mpr ⟨width,⟨fun _ => Iff.rfl,fun _ _ => rfl⟩⟩
  have yes : cycleSource.NAESatisfiable := ⟨fun x => x%2 == 0,by decide⟩
  have unknown : solveSource cycleSource = none := by decide
  exact ⟨(recovered_colour_iff read).mpr yes,read,by simp [solveGraph,read,unknown]⟩

#print axioms reordered_graphs_decide_opposite_controls
#print axioms rebuild_retains_repeated_clause_occurrences
#print axioms rebuild_rejects_extra_edge
#print axioms pivot_gate_still_partial

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery
