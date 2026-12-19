import ResidualBinaryTorsoScopedFlips

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.ScopedFlips

open Cslib.Logic.PL

private def zero : Word := (false,false,false)
private def one : Word := (true,true,true)

def connectedPairs : CNF Nat :=
  [row (0,1,2) zero,row (0,1,2) one,row (2,3,4) zero,row (2,3,4) one]

def changedPair : CNF Nat :=
  [row (0,1,2) zero,row (0,1,2) one,row (2,3,4) zero,row (2,3,4) (false,true,true)]

def independentPorts : CNF Nat :=
  [row (0,1,2) zero,row (0,1,2) (true,false,false),row (2,3,4) zero,row (2,3,4) (false,false,true)]

theorem same_support : connectedPairs.map (List.map Prod.fst) = changedPair.map (List.map Prod.fst) ∧
    changedPair.map (List.map Prod.fst) = independentPorts.map (List.map Prod.fst) := ⟨rfl,rfl⟩

private def phases (f : CNF Nat) : List Bool := TwoTerminal.bits.map (projected (f,(0,4)))

set_option maxHeartbeats 2800000 in
theorem compared_projections : phases connectedPairs = [true,false,false,true] ∧
    phases changedPair = [true,true,false,false] ∧ phases independentPorts = [true,true,true,true] := by
  exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 2800000 in
theorem full_control : Symmetric.closed independentPorts = false ∧ full (independentPorts,(0,4)) = true ∧
    full (connectedPairs,(0,4)) = false ∧ full (changedPair,(0,4)) = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 3500000 in
theorem full_replay : tryFull (independentPorts,(0,4)) = some true := rfl

end CanonicalResidual.BinaryTorsoPath.TwoCut.ScopedFlips
