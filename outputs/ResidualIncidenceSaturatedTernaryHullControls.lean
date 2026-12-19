import ResidualIncidenceSaturatedTernaryHull
import ResidualIncidenceSaturatedBinaryBranchesControls

namespace CanonicalResidual.IncidenceSaturated.BinaryBranches.Direct.Controls

open Cslib.Logic.PL
open BinaryBankHull.TernaryHull (check hull Representable)

set_option maxHeartbeats 3600000
set_option maxRecDepth 13000

theorem switched_checks : check (banks (BinaryBranches.Controls.source false)) = some false := by
  decide +kernel

theorem switched_compiles :
    compile (BinaryBranches.Controls.source false) =
      some (finish (BinaryBranches.Controls.source false)
        (hull (banks (BinaryBranches.Controls.source false)))) := by
  unfold compile
  have distinct : ((BinaryBranches.Controls.source false).2.1 != (BinaryBranches.Controls.source false).2.2) = true := rfl
  rw [ite_eq_left distinct,BinaryBankHull.TernaryHull.synth_of_checked switched_checks]
  rfl

theorem switched_new_coverage :
    BinaryBranches.compile (BinaryBranches.Controls.source false) = none ∧
    (compile (BinaryBranches.Controls.source false)).isSome = true := by
  rw [BinaryBranches.Controls.switched_compile_declines,switched_compiles]
  exact ⟨rfl,rfl⟩

def wide : Input :=
  ([[(0,true),(1,true),(2,true)],[(0,true),(1,false),(3,true)],
    [(0,false),(1,true),(4,true)],[(0,false),(1,false),(5,true)]],0,1)

theorem wide_banks : banks wide = [[[(2,true)]],[[(3,true)]],[[(4,true)]],[[(5,true)]]] := by
  decide +kernel

theorem wide_checks : check (banks wide) = some true := by
  rw [wide_banks]
  decide +kernel

theorem wide_unrepresentable : ¬ Representable (banks wide) :=
  (BinaryBankHull.TernaryHull.check_sound wide_checks).mp rfl

end CanonicalResidual.IncidenceSaturated.BinaryBranches.Direct.Controls
