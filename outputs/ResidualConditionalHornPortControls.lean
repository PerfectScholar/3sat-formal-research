import ResidualConditionalHornPortDecision
import ResidualConditionalHornPortConflict
import ResidualConditionalHornRegionalControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock

set_option maxRecDepth 24500
set_option maxHeartbeats 11000000

private abbrev switch := ConditionalHornPairs.Controls.switch
private abbrev wideCut := Regional.Controls.wideCut

theorem three_port_switch_is_resolved :
    Regional.run wideCut = none ∧ run wideCut = some true :=
  ⟨Regional.Controls.three_live_ports_are_retained.2,by decide +kernel⟩

def contradictorySwitch : Plan :=
  ([[(0,true)],[(1,true)],[(2,true)]],[(switch,[0,1,2])])

theorem binary_hull_rejects_conflicting_outside :
    solvePlan contradictorySwitch = some false := by decide +kernel

def triangle : Rows := [[(0,true),(1,true),(2,true)]]
def allFalse : List Lit := [(0,false),(1,false),(2,false)]
def trianglePlan : Plan := (allFalse.map (fun l => [l]),[(triangle,[0,1,2])])

theorem triangle_has_no_binary_exclusion : hull triangle [0,1,2] = some [] := by decide +kernel

theorem triangle_replay_rejects :
    solvePlan trianglePlan = none ∧ explain triangle allFalse = some allFalse := by
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem three_ports_can_fail_exact_binary_representation : ¬ Closed triangle [0,1,2] := by
  apply rejected_replay_nonbinary (g := []) (a := fun _ => false)
    (by intro r used; obtain rfl := List.mem_singleton.mp used; exact le_rfl) (by decide)
    triangle_has_no_binary_exclusion rfl
  decide +kernel

#print axioms three_port_switch_is_resolved
#print axioms binary_hull_rejects_conflicting_outside
#print axioms triangle_has_no_binary_exclusion
#print axioms triangle_replay_rejects
#print axioms three_ports_can_fail_exact_binary_representation

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Controls
