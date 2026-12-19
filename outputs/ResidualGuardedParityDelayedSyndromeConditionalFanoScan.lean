import ResidualNAEClosureFixtures
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! Finite cardinalities for local Fano assignments with one fixed bit. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional

open Cslib.Logic.PL
open CanonicalResidual.NAE (fano)

abbrev Word := Fin 256

def bits (x : Word) : Nat → Bool := fun i => (BitVec.ofFin x : BitVec 8).getLsbD i

def neutral : Clause Nat := [(0,false),(0,true)]

def row (i : Fin 15) : Clause Nat := (fano ++ [neutral]).getD i.val neutral

def slice (v : Fin 8) (b : Bool) : Finset Word :=
  Finset.univ.filter fun x => bits x v.val = b

def good (i j : Fin 15) (v : Fin 8) (b : Bool) : Finset Word :=
  (slice v b).filter fun x => (row i).eval (bits x) = true ∧ (row j).eval (bits x) = true

theorem slice_card (v : Fin 8) (b : Bool) : (slice v b).card = 128 := by
  revert v b
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
theorem good_majority (i j : Fin 15) (v : Fin 8) (b : Bool) : 64 < (good i j v b).card := by
  revert i j v b
  decide +kernel

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional.good_majority
