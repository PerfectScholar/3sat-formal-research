import ResidualConditionalHornFeedbackDecision
import ResidualConditionalHornPortControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock

set_option maxRecDepth 24500
set_option maxHeartbeats 9500000

private abbrev tri := PairPorts.Controls.triangle
private abbrev ports : Names := [0,1,2]

def duplicated : Config := ([],[(tri,ports),(tri,ports)],ports)
def impossible : Config := ([[(0,false)],[(1,false)],[(2,false)]],[(tri,ports)],ports)

theorem duplicate_denials_share_one_update :
    advance duplicated start = ([[ (0,true),(1,true),(2,true) ]],none) ∧
    (close duplicated).2 = some true :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem previously_rejected_candidate_is_refuted :
    solvePlan PairPorts.Controls.trianglePlan = none ∧ (close impossible).2 = some false :=
  ⟨PairPorts.Controls.triangle_replay_rejects.1,by decide +kernel⟩

def linkedTriangle : Rows := tri ++
  [[(0,false),(3,true)],[(0,false),(3,false)],[(1,false),(3,true)],[(1,false),(3,false)],
    [(2,false),(3,true)],[(2,false),(3,false)]]

theorem source_entry_refutes_linked_triangle : run linkedTriangle = some false := by decide +kernel

def fourPortHorn : Rows :=
  [[(0,false),(1,false),(4,true)],[(4,false),(2,false),(3,false)]]

def fourPorts : Names := [0,1,2,3]
def fourTrue : List Lit := fourPorts.map (fun v => (v,true))
def wide : Config := (fourTrue.map (fun l => [l]),[(fourPortHorn,fourPorts)],fourPorts)

theorem four_port_horn_has_wider_minimal_conflict :
    Orientation.decideHorn fourPortHorn = some true ∧
    explain fourPortHorn fourTrue = some fourTrue ∧
    (blocker fourTrue).length = 4 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem width_cap_stalls_at_four_ports : close wide = start := by
  have same : advance wide start = start := by decide +kernel
  rw [close_eq_iterate,Function.iterate_fixed same]

#print axioms duplicate_denials_share_one_update
#print axioms previously_rejected_candidate_is_refuted
#print axioms source_entry_refutes_linked_triangle
#print axioms four_port_horn_has_wider_minimal_conflict
#print axioms width_cap_stalls_at_four_ports

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Controls
