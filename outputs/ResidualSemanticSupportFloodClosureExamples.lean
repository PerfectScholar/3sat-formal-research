import ResidualSemanticSupportFloodClosureNative

namespace CanonicalResidual.SemanticSupport.FloodClosure

open Cslib.Logic.PL

private def cascade : CNF Nat :=
  [[(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,true)],
   [(0,false),(3,true),(4,false)],[(0,false),(3,true),(4,true)],
   [(0,false),(5,true),(6,false)],[(0,false),(5,true),(6,true)],
   [(3,true),(5,true),(7,true)]]

private def middle : CNF Nat :=
  [[(3,true),(4,false)],[(3,true),(4,true)],[(5,true),(6,false)],[(5,true),(6,true)],
   [(3,true),(5,true),(7,true)]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem cascade_control :
    ForcedFlood.solve 2 cascade = none ∧ advance 1 cascade = cascade ∧
      advance 2 cascade = middle ∧ advance 2 middle = [] ∧
      saturate 2 cascade = [] ∧ solve 2 cascade = some true := by
  have old : ForcedFlood.solve 2 cascade = none := by decide +kernel
  have small : advance 1 cascade = cascade := by decide +kernel
  have first : advance 2 cascade = middle := by decide +kernel
  have second : advance 2 middle = [] := by decide +kernel
  have stops : saturate 2 cascade = [] := by
    have done : advance 2 ([] : CNF Nat) = [] := by decide
    have two : (advance 2)^[2] cascade = [] := by
      change advance 2 (advance 2 cascade) = []
      rw [first,second]
    have fuel : cascade.numVars + 1 = 7 + 2 := by decide
    rw [saturate,fuel,Function.iterate_add_apply,two,Function.iterate_fixed done]
  refine ⟨old,small,first,second,stops,?_⟩
  rw [solve,old,Option.orElse_none,stops]
  decide +kernel

private def contradiction : CNF Nat :=
  [[(0,true),(1,true)],[(0,true),(1,false)],[(0,false),(2,true)],[(0,false),(2,false)]]

theorem collision_control : advance 1 contradiction = [[]] ∧ advance 1 ([[]] : CNF Nat) = [[]] := by
  decide +kernel

end CanonicalResidual.SemanticSupport.FloodClosure
