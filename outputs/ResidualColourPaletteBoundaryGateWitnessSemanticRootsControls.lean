import ResidualColourPaletteBoundaryGateWitnessSemanticRootsSolver

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open Support (Scope)

set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

def first : Clause Nat := [(0,true),(1,true),(2,true)]
def second : Clause Nat := [(0,true),(1,true),(3,true)]
def left : Clause Nat := [(2,true),(4,true),(5,true)]
def right : Clause Nat := [(3,true),(6,true),(7,true)]

def rows : CNF Nat := [first,second,left,right]

def partner (swapped : Bool) (i : Nat) : Nat :=
  if swapped && Decidable.decide (i < 2) then 1-i else i

def source (swapped : Bool) : CNF Nat := rows ++ left.zipIdx.flatMap fun p =>
  (right.zipIdx.filter (fun q => q.2 != partner swapped p.2)).map fun q =>
    [Std.Sat.Literal.negate p.1,Std.Sat.Literal.negate q.1]

def scope (swapped : Bool) : Scope := Roots.preparedScope (WitnessSplit.prepare (source swapped))

def firstRow : Row := (first,0)
def secondRow : Row := (second,1)
def leftRow : Row := (left,2)

theorem no_topology_path : reaches (reachTable (scope false)) firstRow secondRow = false := by decide +kernel

theorem semantic_implication : entails (build (binary (scope false))) firstRow secondRow = true := by decide +kernel

theorem change_loses_implication : entails (build (binary (scope true))) firstRow secondRow = false := by decide +kernel

theorem topology_keeps_three : Roots.required (scope false) = [firstRow,secondRow,leftRow] := by decide +kernel

theorem semantic_keeps_two : required (scope false) = [firstRow,leftRow] := by decide +kernel

theorem change_keeps_three : required (scope true) = [firstRow,secondRow,leftRow] := by decide +kernel

theorem matched_source_sat (swapped : Bool) : (source swapped).Satisfiable := by
  cases swapped
  · exact ⟨fun v => v == 0 || v == 4 || v == 6,by decide +kernel⟩
  · exact ⟨fun v => v == 0 || v == 4 || v == 3,by decide +kernel⟩

theorem actual_entry : run (source false) = some true := by
  have size : (required (scope false)).length ≤ 2 := by simp [semantic_keeps_two]
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (attempt_total_of_requirements size)
  have yes := (attempt_exact hit).mpr (matched_source_sat false)
  simp [run,hit,yes]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.Controls
