import ResidualBinaryClauseMinimumEntry

namespace CanonicalResidual.BinaryClauseMinimum.Controls

open Cslib Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel

set_option maxRecDepth 15500
set_option maxHeartbeats 12000000

private def binaryRows (positive : Bool) : CNF Nat :=
  [[(0,false),(2,true)],[(1,false),(3,positive)],[(5,false),(2,false)],[(3,false),(6,true)]]

private def wide : Row := [(0,true),(1,true),(2,true),(3,true)]
private def tail : Row := [(5,true),(6,true),(7,true)]
private def firstPair : Row := [(2,true),(3,true)]
private def nextPair : Row := [(6,true),(7,true)]

def cascade (positive : Bool) : CNF Nat := binaryRows positive ++ [wide,tail]

theorem learned_pair_needed (positive : Bool) :
    pass (cascade positive) = binaryRows positive ++
      [if positive then firstPair else [(1,true),(2,true),(3,true)],tail] := by
  cases positive <;> decide +kernel

theorem learned_pair_opens_second (positive : Bool) :
    close (cascade positive) = binaryRows positive ++
      (if positive then [firstPair,nextPair] else [[(1,true),(2,true),(3,true)],tail]) := by
  cases positive <;> decide +kernel

theorem matched_minimum_width (positive : Bool) (s : Row) (same : Relative (binaryRows positive) wide s) :
    (if positive then 2 else 3) ≤ s.length := by
  have thin : ∀ r ∈ binaryRows positive,r.length ≤ 2 := by
    intro r used
    simp [binaryRows] at used
    rcases used with rfl | rfl | rfl | rfl <;> simp
  have fails : Falsifiable (binaryRows positive) wide := (falsifiable_iff _ _).mpr
    ⟨fun _ => false,by cases positive <;> decide +kernel,by decide +kernel⟩
  have size : (trim (build (binaryRows positive)) wide).length = (if positive then 2 else 3) := by
    cases positive <;> decide +kernel
  exact size ▸ trim_minimum thin fails same

theorem matched_binary_entry (positive : Bool) :
    Core.BinaryMinimum.finish (cascade positive) = (if positive then some true else none) := by
  cases positive <;> decide +kernel

def signedRaw : CNF Nat := [[(0,true),(2,true)],[(0,false),(2,true),(3,true)]]

theorem raw_three_sat_entry (cap : Nat) :
    Core.SignedCount.solveCNF cap signedRaw = none ∧ Core.BinaryMinimum.solveCNF cap signedRaw = some true := by
  have unrecognized : Entry.recognize signedRaw = none := by decide +kernel
  have decided : Core.BinaryMinimum.finish signedRaw = some true := by decide +kernel
  simp [Core.SignedCount.solveCNF,unrecognized,Core.BinaryMinimum.solveCNF,decided]

end CanonicalResidual.BinaryClauseMinimum.Controls
