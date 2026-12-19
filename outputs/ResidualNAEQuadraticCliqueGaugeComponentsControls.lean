import ResidualNAEQuadraticCliqueGaugeComponents
import ResidualNAEQuadraticCliqueGaugeControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.ComponentMinimum.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 11500000
set_option maxRecDepth 42000

private def shifted (n : Nat) (f : CNF Nat) : CNF Nat :=
  f.map (List.map (fun l => (l.1+n,l.2)))

private def sat : CNF Nat := Gauge.Controls.sat ++ shifted 100 Gauge.Controls.attractive
private def unsat : CNF Nat := Gauge.Controls.unsat ++ shifted 100 Gauge.Controls.attractive

private def values (clauses : Nat) (es : List Coupling) : List (Option Int) :=
  let rs := annotate es
  (groups rs).map (fun k => minimize clauses (piece rs k))

private def report (f : CNF Nat) := (compile f).map (fun e =>
  (e.1,values f.length (Budget.normalize e).2,Gauge.fast f.length e,fast f.length e))

private def bridge (e : Energy) : Energy := (e.1,e.2 ++ [((0,100),2)])

#eval (report sat,report unsat, (compile sat).map (fun e =>
  (values sat.length (Budget.normalize (bridge e)).2,fast sat.length (bridge e))))

theorem two_raw_thresholds :
    (compile sat).bind (Gauge.fast sat.length) = none ∧ (compile unsat).bind (Gauge.fast unsat.length) = none ∧
      (compile sat).bind (fast sat.length) = some true ∧ (compile unsat).bind (fast unsat.length) = some false := by
  decide +kernel

theorem same_component_minima :
    (compile sat).map (fun e => values sat.length (Budget.normalize e).2) = some [some (-28),some (-6)] ∧
      (compile unsat).map (fun e => values unsat.length (Budget.normalize e).2) = some [some (-28),some (-6)] := by
  decide +kernel

theorem bridge_blocks_separation :
    (compile sat).map (fun e => values sat.length (Budget.normalize (bridge e)).2) = some [none] ∧
      (compile sat).bind (fun e => fast sat.length (bridge e)) = none := by
  decide +kernel

#print axioms two_raw_thresholds
#print axioms same_component_minima
#print axioms bridge_blocks_separation

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.ComponentMinimum.Controls
