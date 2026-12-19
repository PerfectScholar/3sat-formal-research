import ResidualIncidenceSaturatedTwoSharedNative

namespace CanonicalResidual.WideAuxiliary.JointBoundary.TwoShared.Controls

open Cslib.Logic.PL
open IncidenceSaturated (Input)

def layout (first second : Bool) : Layout :=
  ((((2,true),(3,true)),((4,false),(5,true)),((6,true),(7,false))),first,second)

def exterior : CNF Nat := [[(2,false),(8,true)]]

def sample (first second : Bool) : Input := (exterior ++ two (layout first second) 0 1,0,1)

theorem aligned_compiles : compile (sample false false) = some (exterior ++ one (layout false false) 0) := by
  decide +kernel

theorem opposed_compiles : compile (sample true true) = some (exterior ++ one (layout true true) 0) := by
  decide +kernel

theorem one_sign_declines : compile (sample true false) = none ∧ compile (sample false true) = none := by
  decide +kernel

theorem opposed_scan : (reduce (sample true true).1).isSome = true := by
  decide +kernel

theorem matched_row_counts :
    (sample false false).1.length = 5 ∧ (sample true true).1.length = 5 ∧
    (exterior ++ one (layout false false) 0).length = 4 ∧
    (exterior ++ one (layout true true) 0).length = 5 := by
  decide +kernel

theorem mixed_optimum : optimum (layout true false) = 2 ∧ optimum (layout false true) = 2 := by
  decide +kernel

end CanonicalResidual.WideAuxiliary.JointBoundary.TwoShared.Controls
