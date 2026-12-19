import ResidualSemanticSupportSignedLearningNative

namespace CanonicalResidual.SemanticSupport.SignedLearning

open Cslib.Logic.PL

private def locked : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,true),(2,true)],[(0,true),(1,false),(2,true)]]

theorem locked_learning_control :
    SignedSaturation.advance 1 locked = locked ∧
    (advance 1 locked).numVars = locked.numVars ∧
    locked.length < (advance 1 locked).length ∧
    advance 1 (advance 1 locked) = advance 1 locked := by decide +kernel

private def delayed : CNF Nat :=
  [[(0,false),(1,false)],[(0,true),(1,false)],[(0,false),(1,true)],[(0,false),(1,false),(2,false)]]

theorem first_scan_delays_edge :
    SignedSaturation.advance 1 delayed = delayed ∧
    SignedFlood.edges 1 delayed = [] ∧
    (advance 1 delayed).numVars = delayed.numVars ∧
    delayed.length < (advance 1 delayed).length := by decide +kernel

theorem learned_rows_expose_edge :
    (0,1,false) ∈ SignedFlood.edges 1 (advance 1 delayed) ∧
    (unary 1 (advance 1 delayed)).numVars = delayed.numVars ∧
    (advance 1 (advance 1 delayed)).numVars < delayed.numVars := by decide +kernel

end CanonicalResidual.SemanticSupport.SignedLearning
