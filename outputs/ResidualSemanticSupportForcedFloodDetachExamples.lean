import ResidualSemanticSupportForcedFloodDetach

namespace CanonicalResidual.SemanticSupport.ForcedFlood.Detach.Examples

open Cslib.Logic.PL
open TwoTerminal (flood)

def control (b : Bool) : CNF Nat :=
  [[(0,false),(1,true)],[(0,b),(1,false)],[(0,true),(2,true),(3,true)]]

theorem two_pieces_found :
    flood 2 (control false) (0,0) 1 = [1] ∧
      (flood 2 (control false) (0,0) 2).toFinset = {2,3} := by
  decide +kernel

theorem learned_unit (b : Bool) :
    ([(0,false)] : Clause Nat) ∈ learned 2 (control b) ↔ b = false := by
  cases b <;> decide +kernel

theorem separated_replay :
    squeeze 2 (control false) = [[(2,true),(3,true)]] ∧
      normalize 2 (control false) = [] ∧ normalize 2 (control true) = control true := by
  decide +kernel

theorem contradiction_replay :
    [] ∈ normalize 2 ([(0,true)] :: control false) := by
  decide +kernel

def delayed : CNF Nat :=
  [[(0,false),(1,true)],[(0,false),(1,false)],[(2,true),(3,true)],
    [(0,false),(2,true),(4,true)],[(0,false),(3,true),(4,true)]]

theorem second_pass_detaches :
    (ForcedFlood.prepare 2 delayed).unitPropagate = [[(2,true),(3,true)]] ∧
      normalize 2 delayed = [] := by
  decide +kernel

end CanonicalResidual.SemanticSupport.ForcedFlood.Detach.Examples
