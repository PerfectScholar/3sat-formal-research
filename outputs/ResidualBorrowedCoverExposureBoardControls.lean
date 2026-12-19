import ResidualBorrowedCoverExposureBoard

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey.Board.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding (Choice Compatible mem_choicePairs)
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed
  (SquareModel IsRecoding legalPair relation checks checks_exact solveSquareInput solve_squared_defined solve_squared_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000

def jobAt (v r key : Nat) : Job := (v,rowKey r,rowKey key)

def twoBlockJobs (n : Nat) : List Job :=
  (List.range n).map (fun i => jobAt (i+1) 0 (i+100)) ++
    (List.range n).map (fun i => jobAt (i+20) 1 (i+200))

def cyclicPairs : Query :=
  ([[(1,false),(20,false)],[(2,false),(21,false)],[(3,false),(22,false)],
    [(1,false),(21,false)],[(2,false),(22,false)],[(3,false),(20,false)]],([0,1],twoBlockJobs 3))

def crossingFive : Query :=
  ((List.range 5).map fun i => [(i+1,false),(i+20,false)],([0,1],twoBlockJobs 5))

def emptyAndFive : Query := (crossingFive.1,([0,1,2],crossingFive.2.2))

private def detected : List SurveyEntry :=
  [(0,some [[jobAt 1 0 100],[jobAt 3 0 102],[jobAt 2 0 101]]),
   (1,some [[jobAt 21 1 201],[jobAt 20 1 200],[jobAt 22 1 202]])]

theorem cyclic_complete_menus : collect cyclicPairs = detected := beq_iff_eq.mp (by decide +kernel)

private def indexedCyclic := square cyclicPairs.1 (menusOf detected)

private theorem closed_cell (i j : Nat) (p q : CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Mode) (h : checks (relation indexedCyclic i j) p q = true) :
    Compatible (fun a b => legalPair indexedCyclic i j a b = true) p q := by
  have ok := (checks_exact (a := p) (b := q)).mp h
  simpa only [Compatible,relation,List.mem_filter,mem_choicePairs,true_and] using ok

private def reading (i : Nat) : CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Mode := if i = 0 then 0 else 2

private theorem cyclic_recodes : IsRecoding indexedCyclic reading := by
  intro i hi j hj
  change i ∈ ([0,1] : List Nat) at hi
  change j ∈ ([0,1] : List Nat) at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with (rfl | rfl) <;> rcases hj with (rfl | rfl)
  · exact closed_cell 0 0 0 0 (by decide +kernel)
  · exact closed_cell 0 1 0 2 (by decide +kernel)
  · exact closed_cell 1 0 2 0 (by decide +kernel)
  · exact closed_cell 1 1 2 2 (by decide +kernel)

private def assign (i : Nat) : Choice := (i != 0,false)

private theorem cyclic_pair_model : SquareModel indexedCyclic assign := by
  intro i hi j hj
  change i ∈ ([0,1] : List Nat) at hi
  change j ∈ ([0,1] : List Nat) at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with (rfl | rfl) <;> rcases hj with (rfl | rfl) <;> decide +kernel

theorem cyclic_decides_sat : solveBoard cyclicPairs = some true := by
  have ready := (solve_squared_defined indexedCyclic).mpr ⟨reading,cyclic_recodes⟩
  have sat : solveSquareInput indexedCyclic = some true := by
    cases result : solveSquareInput indexedCyclic with
    | none => simp [result] at ready
    | some v =>
      have ans := (solve_squared_exact result).mpr ⟨assign,cyclic_pair_model⟩
      rw [ans]
  have notEmpty : emptyMenu detected = false := by decide +kernel
  have allClosed : complete detected = true := by decide +kernel
  unfold solveBoard decidePlan
  rw [cyclic_complete_menus,notEmpty,allClosed]
  exact sat

theorem fifth_witness_abstains : solveBoard crossingFive = none := by decide +kernel

theorem empty_block_refutes_despite_fifth_witness :
    solveBoard emptyAndFive = some false := by decide +kernel

theorem formula_entry_empty : solveFormula [] = some true := by decide +kernel

#print axioms cyclic_complete_menus
#print axioms cyclic_decides_sat
#print axioms fifth_witness_abstains
#print axioms empty_block_refutes_despite_fifth_witness
#print axioms formula_entry_empty

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey.Board.Controls
