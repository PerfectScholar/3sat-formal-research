import ResidualPairClauseCycleHardness

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph.Replay

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

def mixed : CNF Nat := [[(2,true),(9,true)],[(2,false),(9,false)]]

def contradictory : CNF Nat := [[(7,true)],[(7,false)]]

def wide : CNF Nat := [[(0,true),(1,true),(2,true),(3,true)]]

theorem mixed_recognized_sat : reduction mixed ∈ PairedMenuSAT := by
  refine ⟨reduction_domain mixed,(reduction_exact mixed).mpr ?_⟩
  exact ⟨by simp [mixed],⟨fun v => v == 2,by decide +kernel⟩⟩

theorem contradictory_recognized_unsat : pairedDomain (reduction contradictory) = true ∧
    reduction contradictory ∉ PairedMenuSAT := by
  refine ⟨reduction_domain contradictory,fun h => ?_⟩
  obtain ⟨_,a,ha⟩ := (reduction_exact contradictory).mp h.2
  have positive := (CNF.eval_eq_true_iff _ _).mp ha [(7,true)] (by simp [contradictory])
  have negative := (CNF.eval_eq_true_iff _ _).mp ha [(7,false)] (by simp [contradictory])
  cases eq : a 7 <;> simp_all [Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem wide_maps_to_recognized_negative : pairedDomain (reduction wide) = true ∧
    reduction wide = cycleImage [[]] ∧ reduction wide ∉ PairedMenuSAT := by
  refine ⟨reduction_domain wide,by decide +kernel,fun h => ?_⟩
  have width := ((reduction_exact wide).mp h.2).1
  have impossible := width [(0,true),(1,true),(2,true),(3,true)] (by simp [wide])
  exact (show ¬(4 ≤ 3) by decide) impossible

private def trace (f : CNF Nat) : Bool × Nat × Nat × Option Bool :=
  let ms := reduction f
  let rows := Batch.fullBoard ms
  (pairedDomain ms,rows.length,(blocksFor rows).length,attempt ms)

#eval (trace mixed,trace contradictory,trace wide)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph.Replay
