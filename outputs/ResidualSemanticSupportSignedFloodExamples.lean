import ResidualSemanticSupportSignedFloodNative

namespace CanonicalResidual.SemanticSupport.SignedFlood

open Cslib.Logic.PL

private def forbid (x y aux : Nat) (a b : Bool) : CNF Nat :=
  [[(x,!a),(y,!b),(aux,false)],[(x,!a),(y,!b),(aux,true)]]
private def wire (x y aux : Nat) (flip : Bool) : CNF Nat :=
  if flip then forbid x y aux false false ++ forbid x y (aux+1) true true
  else forbid x y aux false true ++ forbid x y (aux+1) true false
private def good : CNF Nat := wire 0 1 4 false ++ wire 1 2 6 true ++ wire 2 3 8 false ++ [[(0,true),(1,true),(3,true)]]
private def bad : CNF Nat := wire 0 1 4 true ++ wire 1 2 6 true ++ wire 2 0 8 true ++ [[(0,true),(1,true),(10,true)]]

theorem one_forbidden_phase_control :
    (packet 1 (forbid 0 1 4 false true) (0,1)).2.2 = [(false,true)] ∧
      edgeFor (packet 1 (forbid 0 1 4 false true) (0,1)) = none := by decide +kernel

theorem fragmented_control :
    (packet 1 good (0,1)).2.1.length = 2 ∧
      (packet 1 good (0,1)).2.2 = [(false,true),(true,false)] ∧
      edgeFor (packet 1 good (0,1)) = some (0,1,false) ∧
      edgeFor (packet 1 good (1,2)) = some (1,2,true) ∧
      edgeFor (packet 1 good (2,3)) = some (2,3,false) := by decide +kernel

private theorem fixed_declines {f : CNF Nat} (old : ForcedFlood.solve 1 f = none)
    (stable : FloodClosure.advance 1 f = f) : FloodClosure.solve 1 f = none := by
  simp [FloodClosure.solve,old,FloodClosure.saturate,Function.iterate_fixed stable]

private def withBinaryConstraints : CNF Nat :=
  [[(0,true),(1,true),(3,true)],[(0,true),(1,false)],[(0,false),(1,true)],
   [(1,true),(0,false)],[(1,false),(0,true)],[(1,true),(2,true)],[(1,false),(2,false)],
   [(2,true),(1,true)],[(2,false),(1,false)],[(2,true),(3,false)],[(2,false),(3,true)],
   [(3,true),(2,false)],[(3,false),(2,true)]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem signed_chain_control :
    FloodClosure.solve 1 good = none ∧ FloodClosure.solve 1 (framed 1 good) = none ∧
      (framed 1 good).contains [(0,true),(1,true),(3,true)] = true ∧
      prepare 1 good = [] ∧ solve 1 good = some true := by
  have old : FloodClosure.solve 1 good = none :=
    fixed_declines (by decide +kernel) (by decide +kernel)
  have framedShape : framed 1 good = withBinaryConstraints := by decide +kernel
  have phaseOnly : FloodClosure.solve 1 (framed 1 good) = none := by
    rw [framedShape]
    exact fixed_declines (by decide +kernel) (by decide +kernel)
  have seen : (framed 1 good).contains [(0,true),(1,true),(3,true)] = true := by rw [framedShape]; decide
  have empty : prepare 1 good = [] := by decide +kernel
  refine ⟨old,phaseOnly,seen,empty,?_⟩
  rw [solve,old,Option.orElse_none,empty]
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem signed_cycle_control : Probe.emptyRow (prepare 1 bad).unitPropagate = true := by
  decide +kernel

end CanonicalResidual.SemanticSupport.SignedFlood
