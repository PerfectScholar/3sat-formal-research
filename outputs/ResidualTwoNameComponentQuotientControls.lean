import ResidualTwoNameComponentQuotientCoverage
import ResidualTwoNameComponentQuotientNative

namespace CanonicalResidual.PinSummary.ExteriorScope.TwoNameComponentQuotient.Controls

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed
  (Doubled.input Doubled.recognizeModel)

set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

private def copies (n : Nat) : CNF Nat :=
  (List.range n).flatMap fun i => [[(0,true),(10+i,true)],[(1,true),(10+i,false)]]

def positive : CNF Nat := [[(0,false)]] ++ copies 4
def negative : CNF Nat := [[(0,false)],[(1,false)]] ++ copies 4

private def expandedWork (f : CNF Nat) : Nat :=
  work ((GuardComponents.splitComponents (GuardComponents.splitRows (f,[0,1]))).map normalize)

private def inspect (f : CNF Nat) :=
  (work (blocks (f,[])),expandedWork f,work (blocks (f,[0,1])),
    (locate 4 f).map (fun p => (p.1,price p)),solveWith 4 f)

/-- info: (64, 9, 3, some ([0, 1], 3), some true) -/
#guard_msgs in
#eval inspect positive

/-- info: (64, 10, 4, some ([0, 1], 4), some false) -/
#guard_msgs in
#eval inspect negative

private def renamedInput : CNF Nat := (Doubled.input 2).relabel (fun v => 5*v)

/-- info: (none, some (2, 1, 33554432)) -/
#guard_msgs in
#eval (Doubled.recognizeModel renamedInput,
  (locate (budget renamedInput) renamedInput).map fun p => (p.1.length,p.2.length,price p))

theorem finds_model : solveWith 4 positive = some true := by decide +kernel
theorem proves_unsat : solveWith 4 negative = some false := by decide +kernel
theorem guard_declines : solveWith 1 positive = none := by decide +kernel
theorem sharing_fits :
    work (blocks (negative,[0,1])) = 4 ∧ expandedWork negative = 10 := by decide +kernel
theorem residue_collision_decided :
    let f : CNF Nat := [[(0,true)],[(5,false)]]
    solveWith 2 f = some true ∧
      CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Doubled.recognizeModel f = none := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.TwoNameComponentQuotient.Controls
