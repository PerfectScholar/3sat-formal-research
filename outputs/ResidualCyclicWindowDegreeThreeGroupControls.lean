import ResidualCyclicWindowDegreeThreeGroupNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeThreeGroup

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open DegreeTwoBatch (extend settle settledBinary settledFirst)
open ProjectionWidth.RelativeBorder (Phase WidthTwo phases phaseOf hull)
open PairProjection.ThreeBoundary (assignment uncovered wide_count_lower)

set_option maxHeartbeats 4000000

def gadget (v : Nat) (sign : Bool) : Formula :=
  [[(0,true),(1,true),(v,true)],[(2,sign),(v,false)]]

def mixed : Formula := gadget 3 true ++ gadget 4 false ++ gadget 5 true ++ gadget 6 false

def aligned : Formula := gadget 3 true ++ gadget 4 true ++ gadget 5 true ++ gadget 6 true

def pins : Formula := [[(0,false)],[(1,false)]]

def mixedKey : List Nat := (degreeThreeKeys mixed).headD []

theorem unlike_signs_need_joint_test :
    (degreeThreeKeys mixed).length = 1 ∧ (bucket mixed mixedKey).length = 4 ∧
      ((bucket mixed mixedKey).all (fun v =>
        decide ((uncovered (border mixedKey) (localStates mixed mixedKey v)).length = 1))) = true ∧
      uncovered (border mixedKey) (states mixed mixedKey) = [] := by decide +kernel

theorem joint_strictly_stronger :
    (separateHulls mixed mixedKey).eval (fun _ => false) = true ∧
      (hull (border mixedKey) (states mixed mixedKey)).eval (fun _ => false) = false := by decide +kernel

theorem mixed_after_degree_two :
    settle mixed = mixed ∧ settledBinary mixed = none ∧ solve mixed = some true ∧
      settledBinary (mixed ++ pins) = none ∧ solve (mixed ++ pins) = some false := by decide +kernel

theorem aligned_control :
    next aligned = none ∧ solve aligned = none ∧ aligned.Satisfiable := by
  exact ⟨by decide +kernel,by decide +kernel,fun_sat⟩
where
  fun_sat : aligned.Satisfiable := ⟨fun _ => true,by decide +kernel⟩


/-- The three separate projections exclude 000, 011, and {100, 111}, respectively. -/
def threeOnly : Formula :=
  gadget 3 true ++
    [[(0,true),(1,false),(4,true)],[(2,false),(4,false)],
      [(0,false),(5,true)],[(0,true),(5,false)],[(5,false),(1,true),(2,true)],
      [(5,false),(1,false),(2,false)]]

def smallerGroups : List (List Nat) := [[3],[4],[5],[3,4],[3,5],[4,5]]

def subStates (vs : List Nat) : List Phase :=
  phases.filter fun s => vs.all fun v => extend threeOnly v (assignment (0,1,2) s)

theorem three_way_control :
    settle threeOnly = threeOnly ∧ degreeThreeKeys threeOnly = [[0,1,2]] ∧
      (states threeOnly [0,1,2]) = phases.filter (fun s => s.2.1 != s.2.2) ∧
      uncovered (0,1,2) (states threeOnly [0,1,2]) = [] ∧ solve threeOnly = some true := by decide +kernel

private theorem smaller_audit :
    (smallerGroups.all (fun vs => !(uncovered (0,1,2) (subStates vs)).isEmpty)) = true := by decide +kernel

theorem no_smaller_binary_representation {vs : List Nat} (used : vs ∈ smallerGroups) :
    ¬ ∃ rows,WidthTwo (0,1,2) rows ∧ ∀ a : Nat → Bool,rows.eval a = true ↔ phaseOf (0,1,2) a ∈ subStates vs := by
  rintro ⟨rows,width,exactly⟩
  have uncoveredCount := wide_count_lower (e := (0,1,2)) (by unfold ProjectionWidth.RelativeBorder.Distinct; decide)
    (fun r hr => (width r hr).2) exactly
  have noWide : PairProjection.ThreeBoundary.wide rows = [] := List.filter_eq_nil_iff.mpr
    (fun r hr => by simp [not_lt.mpr (width r hr).1])
  rw [noWide,List.length_nil] at uncoveredCount
  have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero uncoveredCount)
  have audit := List.all_eq_true.mp smaller_audit vs used
  simp [nil] at audit

#eval (settledFirst 0 (presentCopies mixed),groupFirst 0 (presentCopies mixed),
  settledFirst 0 (presentCopies (mixed ++ pins)),groupFirst 0 (presentCopies (mixed ++ pins)))

#print axioms unlike_signs_need_joint_test
#print axioms joint_strictly_stronger
#print axioms mixed_after_degree_two
#print axioms aligned_control
#print axioms three_way_control
#print axioms no_smaller_binary_representation

end CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeThreeGroup
