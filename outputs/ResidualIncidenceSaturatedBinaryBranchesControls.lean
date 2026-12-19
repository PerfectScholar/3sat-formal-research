import ResidualIncidenceSaturatedBinaryBranches

namespace CanonicalResidual.IncidenceSaturated.BinaryBranches.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

/- The last four clauses give a unit at name 2 in each phase.
   The first two give the same binary condition exactly when align is true. -/
def source (align : Bool) : Input :=
  ([[(0,true),(3,true),(4,true)],[(0,false),(3,true),(4,align)],
    [(0,true),(1,true),(2,true)],[(0,true),(1,false),(2,true)],
    [(0,false),(1,true),(2,false)],[(0,false),(1,false),(2,false)]],0,1)

theorem old_gate_declines : ready (source true) = false := by
  decide +kernel

theorem aligned_banks : banks (source true) =
    [[[(3,true),(4,true)],[(2,true)]],[[(3,true),(4,true)],[(2,true)]],
     [[(3,true),(4,true)],[(2,false)]],[[(3,true),(4,true)],[(2,false)]]] := by
  decide +kernel

theorem switched_banks : banks (source false) =
    [[[(3,true),(4,true)],[(2,true)]],[[(3,true),(4,true)],[(2,true)]],
     [[(3,true),(4,false)],[(2,false)]],[[(3,true),(4,false)],[(2,false)]]] := by
  decide +kernel

theorem aligned_compiles : (compile (source true)).isSome = true := by
  decide +kernel

theorem switched_factor_declines :
    BinaryBankHull.Factoring.factor (banks (source false)) = none := by
  decide +kernel

def switchedProjection : CNF Nat :=
  [[(3,true),(2,false),(4,true)],[(3,true),(2,true),(4,false)]]

theorem switched_projection_exact (a : Nat → Bool) :
    switchedProjection.eval a = true ↔ BinaryBankHull.Models (banks (source false)) a := by
  rw [switched_banks]
  cases h2 : a 2 <;> cases h3 : a 3 <;> cases h4 : a 4 <;>
    simp [switchedProjection,BinaryBankHull.Models,CNF.eval_cons,Clause.eval_cons,Literal.eval,h2,h3,h4]

theorem switched_projection_width : ∀ r ∈ switchedProjection,r.length ≤ 3 := by
  simp [switchedProjection]

theorem switched_compile_declines : compile (source false) = none := by
  unfold compile BinaryBankHull.Factoring.compileFour
  rw [switched_factor_declines]
  decide

end CanonicalResidual.IncidenceSaturated.BinaryBranches.Controls
