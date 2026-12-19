import ResidualAffinePhaseMaskSignedParallelSolve
import ResidualAffinePhaseMaskSignedCoverControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Parallel.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (deny)
open SignedCoverStream.Controls (two paired branch absorbed_step)

set_option maxRecDepth 15000
set_option maxHeartbeats 2600000

def first : Table := [([],1),(deny (paired true),-1)]

def beforeFuse : Table := [([],1),(deny (paired true),-1),(deny (paired false),-1)]

theorem before_first : step (start []) (paired true) = first := by decide +kernel

theorem before_second : step first (paired false) = beforeFuse := by decide +kernel

theorem first_unchanged : polish 128 first = some first := by decide +kernel

theorem merge_prefix : polish 128 beforeFuse = some two := by decide +kernel

theorem two_unchanged : polish 128 two = some two := by decide +kernel

theorem eliminate_before_arbitrary_tail (indices : List Nat) :
    bounded 128 ([],paired true :: paired false :: indices.map branch) = some two := by
  have seed : clip 128 (start []) = some (start []) := by decide +kernel
  have tickOne : advance 128 (some (start [])) (paired true) = some first := by
    change polish 128 (step (start []) (paired true)) = _
    rw [before_first,first_unchanged]
  have tickTwo : advance 128 (some first) (paired false) = some two := by
    change polish 128 (step first (paired false)) = _
    rw [before_second,merge_prefix]
  have tickRest (i : Nat) : advance 128 (some two) (branch i) = some two := by
    change polish 128 (step two (branch i)) = _
    rw [absorbed_step,two_unchanged]
  change (paired true :: paired false :: indices.map branch).foldl (advance 128) (clip 128 (start [])) = _
  rw [List.foldl_cons,seed,tickOne,List.foldl_cons,tickTwo]
  induction indices with
  | nil => rfl
  | cons i is ih => simpa only [List.map_cons,List.foldl_cons,tickRest] using ih

theorem older_exceeds_same_cap (rest : CNF Nat) :
    SignedCoverStream.bounded 128 ([],paired true :: paired false :: rest) = none := by
  let p : CNF Nat := [paired true,paired false]
  let q : Query := ([],paired true :: paired false :: rest)
  cases hit : SignedCoverStream.bounded 128 q with
  | none => rfl
  | some out =>
    have exactRun := SignedCoverStream.bounded_exact hit
    have fits := SignedCoverStream.bounded_returns.mp (hit.trans (congrArg some exactRun)) p
      (show p.IsPrefix q.2 from ⟨rest,rfl⟩)
    have bound : ¬ (encTable beforeFuse).length ≤ 128 := by decide +kernel
    have size : run [] p = beforeFuse := by
      change step (step (start []) (paired true)) (paired false) = _
      rw [before_first,before_second]
    change (encTable (run [] p)).length ≤ 128 at fits
    rw [size] at fits
    exact (bound fits).elim

theorem positive_weight_matters :
    compatible ((deny (paired true),1),(deny (paired false),2)) = false := by decide +kernel

theorem disjointness_matters :
    compatible ((deny (paired true),1),(deny (paired true),1)) = false := by decide +kernel

/-- A perfect matching of the Boolean three-cube with four distinct directions. -/
def e01 : Equations := [⟨[1],false⟩,⟨[2],false⟩]
def e24 : Equations := [⟨[0],false⟩,⟨[1,2],true⟩]
def e36 : Equations := [⟨[1],true⟩,⟨[0,2],true⟩]
def e57 : Equations := [⟨[0],true⟩,⟨[2],true⟩]
def diagonalPartition : Table := [([],1),(e01,-1),(e24,-1),(e36,-1),(e57,-1)]

theorem partition_zero (a : Assignment) : value a diagonalPartition = 0 := by
  classical
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp [value,indicator,diagonalPartition,e01,e24,e36,e57,AffineSystem.Holds,AffineEquation.Holds,
      Bool.add_eq_xor,x,y,z]

theorem partition_stable : fuseOnce diagonalPartition = none := by decide +kernel

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Parallel.Controls
