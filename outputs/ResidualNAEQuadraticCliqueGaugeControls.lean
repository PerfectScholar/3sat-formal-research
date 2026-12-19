import ResidualNAEQuadraticCliqueGaugeEntry
import ResidualNAEQuadraticCliqueCompilerReachControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Gauge.Controls

open Cslib.Logic.PL
open Iteration (Feasible)

set_option maxHeartbeats 9000000
set_option maxRecDepth 41000

private def toggle (x : Nat) (f : CNF Nat) : CNF Nat :=
  f.map (List.map (fun l => if l.1 == x then flipLiteral l else l))

def sat := toggle 0 Scaled.Controls.sat
def unsat := toggle 0 Scaled.Controls.unsat

private def paired (c : Clause Nat) : CNF Nat := [c,c.map flipLiteral]

def attractive : CNF Nat := toggle 0 (paired [(0,false),(1,true),(2,true)] ++
  paired [(0,true),(1,false),(2,true)] ++ paired [(0,true),(1,true),(2,false)])

private def report (f : CNF Nat) := (compile f).map (fun e =>
  (e.1,e.2,switchable false e.2,switchable true e.2,Scaled.fastCompiled f.length e,fast f.length e))

#eval (report sat,report unsat,report attractive)

theorem shifted_raw_controls :
    compile sat = some (-28,[((0,1),-4),((0,2),-16),((1,2),16)]) ∧
      compile unsat = some (-36,[((0,1),-4),((0,2),-16),((1,2),16)]) ∧
      (compile sat).bind (Scaled.fastCompiled sat.length) = none ∧
      (compile unsat).bind (Scaled.fastCompiled unsat.length) = none ∧
      (compile sat).bind (fast sat.length) = some true ∧
      (compile unsat).bind (fast unsat.length) = some false := by
  decide +kernel

theorem attractive_raw_control :
    (compile attractive).bind (fast 0) = some true ∧
      fast 0 (-7,[((0,1),2),((0,2),2),((1,2),-2)]) = some false := by
  decide +kernel

private def broken : List Coupling :=
  (uniform [0,1,2,3] 2).map (fun r => if r.1 == edge 2 3 then (r.1,-r.2) else r)

theorem one_edge_changes_global_sign_consistency :
    switchable false (uniform [0,1,2,3] 2) = true ∧
      switchable false broken = false ∧ switchable true broken = false ∧ fast 10 (-4,broken) = none := by
  decide +kernel

private def separate : Energy := (-8, uniform [0,1,2] 2 ++ uniform [3,4,5] (-2))

theorem two_independent_polarities :
    fast 10 (-2,uniform [0,1,2] 2) = some true ∧ fast 10 (-6,uniform [3,4,5] (-2)) = some true ∧
      switchable false separate.2 = false ∧ switchable true separate.2 = false ∧ fast 10 separate = none := by
  decide +kernel

theorem separate_model : Feasible separate :=
  ⟨fun x => x == 0, by decide +kernel⟩

#print axioms shifted_raw_controls
#print axioms attractive_raw_control
#print axioms one_edge_changes_global_sign_consistency
#print axioms two_independent_polarities
#print axioms separate_model

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Gauge.Controls
