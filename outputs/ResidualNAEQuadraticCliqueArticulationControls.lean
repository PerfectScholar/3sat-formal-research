import ResidualNAEQuadraticCliqueArticulationSweep
import ResidualNAEQuadraticCliqueGaugeControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Articulation.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 13500000
set_option maxRecDepth 45000

private def attached (f : CNF Nat) : CNF Nat :=
  f.map (List.map (fun l => (if l.1 == 0 then 0 else l.1+100,l.2)))

private def sat : CNF Nat := Gauge.Controls.sat ++ attached Gauge.Controls.attractive
private def unsat : CNF Nat := Gauge.Controls.unsat ++ attached Gauge.Controls.attractive

private def report (f : CNF Nat) := (compile f).map (fun e =>
  let c := reduced e
  (e.1,(Bridge.removed (Budget.normalize e).2).length,(splitAll c.2).map List.length,
    minimum f.length c.2,Bridge.fast f.length e,fast f.length e))

private def chain : List Coupling :=
  uniform [0,1,2] 2 ++ uniform [2,3,4] (-2) ++ uniform [4,5,6] 2

private def extraLink (e : Energy) : Energy := (e.1,e.2 ++ [((1,101),2)])

#eval (report sat,report unsat,((refineAt chain [chain] 2).map List.length,(splitAll chain).map List.length,
  minimum 12 chain),(compile sat).map (fun e => ((splitAll (reduced (extraLink e)).2).length,fast sat.length (extraLink e))))

theorem old_branch_declines_both_raw_controls :
    (compile sat).bind (Bridge.fast sat.length) = none ∧ (compile unsat).bind (Bridge.fast unsat.length) = none ∧
      (compile sat).bind (fast sat.length) = some true ∧ (compile unsat).bind (fast unsat.length) = some false := by
  decide +kernel

theorem same_minimum_without_bridges :
    (compile sat).map (fun e => Bridge.removed (Budget.normalize e).2) = some [] ∧
      (compile sat).bind (fun e => minimum sat.length (reduced e).2) = some (-34) ∧
      (compile unsat).bind (fun e => minimum unsat.length (reduced e).2) = some (-34) := by
  decide +kernel

theorem two_shared_vertices_need_two_cuts :
    (refineAt chain [chain] 2).map List.length = [3,6] ∧
      (splitAll chain).map List.length = [3,3,3] ∧ minimum 12 chain = some (-10) := by
  decide +kernel

theorem extra_link_prevents_all_single_port_splits :
    (compile sat).map (fun e => (splitAll (reduced (extraLink e)).2).length) = some 1 ∧
      (compile sat).bind (fun e => fast sat.length (extraLink e)) = none := by
  decide +kernel

#print axioms old_branch_declines_both_raw_controls
#print axioms same_minimum_without_bridges
#print axioms two_shared_vertices_need_two_cuts
#print axioms extra_link_prevents_all_single_port_splits

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Articulation.Controls
