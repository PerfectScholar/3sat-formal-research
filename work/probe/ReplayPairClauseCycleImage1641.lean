import ResidualPairClauseCycleImage

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph.Replay

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

def positiveUnit : CNF Nat := [[(7,true)]]

def falseClause : CNF Nat := [[]]

theorem unit_image_satisfiable : ∃ bits p,Fits (select (cycleImage positiveUnit) bits) p := by
  apply (cycleImage_exact positiveUnit (by simp [positiveUnit])).mpr
  exact ⟨fun _ => true,by decide +kernel⟩

theorem empty_clause_image_unsatisfiable : ¬ ∃ bits p,Fits (select (cycleImage falseClause) bits) p := by
  rw [cycleImage_exact falseClause (by simp [falseClause])]
  rintro ⟨a,ha⟩
  have bot := (CNF.eval_eq_true_iff _ _).mp ha [] (by simp [falseClause])
  cases bot

private def trace (f : CNF Nat) : Nat × Nat × Nat × Bool × Option Bool :=
  let ms := cycleImage f
  let rs := Batch.fullBoard ms
  let bs := blocksFor rs
  ((allEdges ms).length,rs.length,bs.length,layoutCheck rs bs,attempt ms)

#eval (trace positiveUnit,trace falseClause)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph.Replay
