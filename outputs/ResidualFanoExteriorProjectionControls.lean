import ResidualFanoExteriorProjectionNative
import ResidualFanoPairIndexControls

namespace CanonicalResidual.NAE.FanoIndex.Projection.Controls

open Cslib.Logic.PL
open FanoIndex.Controls (standard openFano)

set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

theorem open_reduced : step openFano = equations ((4,7,5),6,3,1,2) := by decide +kernel

theorem open_solved : solve openFano = some true := by
  rw [solve,open_reduced]
  decide +kernel

theorem reversed_rows_recovered : step (openFano.map List.reverse) = step openFano := by
  rw [open_reduced]
  decide +kernel

def oneExposed : CNF Nat := [[(4,false)]]
def twoExposed : CNF Nat := [[(1,false)],[(4,false)],[(5,false)]]

theorem one_no_ternary :
    replace (openFano ++ oneExposed,standard) = oneExposed ++ equations standard := by
  decide +kernel

theorem two_keep_pair :
    replace (openFano ++ twoExposed,standard) =
      twoExposed ++ equations standard ++ signs [1,4,5] := by
  decide +kernel

theorem two_equations_insufficient :
    (twoExposed ++ equations standard).Satisfiable ∧ ¬ (openFano ++ twoExposed).Satisfiable := by
  refine ⟨⟨fun _ => false,by decide +kernel⟩,?_⟩
  have present : whole (openFano ++ twoExposed,standard) = true := by decide +kernel
  rw [← replace_sat present,two_keep_pair]
  rintro ⟨a,ha⟩
  have tail : twoExposed.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp ha r (List.mem_append_left _ (List.mem_append_left _ hr))
  have vals : a 1 = false ∧ a 4 = false ∧ a 5 = false := by
    simpa [twoExposed,CNF.eval_cons,Clause.eval_cons,Literal.eval] using tail
  have clause : Clause.eval a [(1,true),(4,true),(5,true)] = true :=
    (CNF.eval_eq_true_iff ..).mp ha _ (List.mem_append_right _ (by simp [signs]))
  simp [Clause.eval_cons,Literal.eval,vals.1,vals.2.1,vals.2.2] at clause

end CanonicalResidual.NAE.FanoIndex.Projection.Controls
