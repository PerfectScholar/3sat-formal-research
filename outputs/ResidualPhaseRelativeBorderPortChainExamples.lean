import ResidualPhaseRelativeBorderPortChainPoint
import BinaryCoreBarrier

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain

open Cslib.Logic.PL

def triple : Clause Nat := [(0,true),(1,true),(2,true)]

private def onAt (i : Nat) (v : Nat) : Bool := v==i

theorem triple_region_not_binary_projectable :
    ¬ ∃ f : CNF Nat, (∀ r∈f, r.length≤2) ∧
      ∀ a, GuardedCoreProjection.Projects f [0,1,2] a ↔ region a (bundle triple) := by
  rintro ⟨f,width,meaning⟩
  have first := (meaning (onAt 0)).mpr ((bundle_exact triple _).mpr rfl)
  have second := (meaning (onAt 1)).mpr ((bundle_exact triple _).mpr rfl)
  have third := (meaning (onAt 2)).mpr ((bundle_exact triple _).mpr rfl)
  have yes := BinaryCoreSummary.projected_majority f [0,1,2] width _ _ _ first second third
  have impossible := (bundle_exact triple _).mp ((meaning _).mp yes)
  have no : triple.eval (fun v => BoundaryStates.majority (onAt 0 v) (onAt 1 v) (onAt 2 v))=false := rfl
  rw [no] at impossible
  contradiction

def opposing : CNF Nat := [[(0,true)],[(0,false)]]

theorem individual_extensions : ∀ gs∈compile opposing, ∃ a, region a gs := by
  intro gs used
  change gs∈[bundle [(0,true)],bundle [(0,false)]] at used
  rcases List.mem_cons.mp used with rfl | last
  · exact ⟨fun _ => true,(bundle_exact _ _).mpr rfl⟩
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨fun _ => false,(bundle_exact _ _).mpr rfl⟩

theorem no_common_boundary : ¬ Feasible (compile opposing) := by
  rintro ⟨a,feasible⟩
  have model := ((compile_point opposing a).mp feasible).2
  cases eq : a 0 <;>
    simp [opposing,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,eq] at model

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain
