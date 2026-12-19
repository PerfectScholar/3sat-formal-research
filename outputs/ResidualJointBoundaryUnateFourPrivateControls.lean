import ResidualJointBoundaryUnateFourPrivateNative
import ResidualJointBoundaryUnateFourControls

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

private abbrev a := UnateFour.Controls.a
private abbrev b := UnateFour.Controls.b
private abbrev c := UnateFour.Controls.c
private abbrev d := UnateFour.Controls.d

def twoRows (x : Nat) (l r : Clause Nat) : CNF Nat :=
  [[(x,true)] ++ l,[(x,false)] ++ r]

def ambient : CNF Nat := [[(0,false),(100,true)],[(3,false),(8,true)]]

def unrelated : CNF Nat :=
  twoRows 14 [(20,true),(21,true)] [(22,true),(23,true)]

def firstThree : CNF Nat := twoRows 10 a c ++ twoRows 11 a d ++ twoRows 12 b c

def complete : CNF Nat := ambient ++ firstThree ++ twoRows 13 b d ++ unrelated
def missing : CNF Nat := ambient ++ firstThree ++ unrelated
def captured : CNF Nat := complete ++ [[(10,true),(8,true)]]

def center : Packet := (10,a,c)

def eligible : Catalog := isolated (catalog complete)

theorem same_center_is_read : center ∈ eligible := by decide +kernel

theorem one_hop_has_three :
    (neighborhood ((join center).map Prod.fst) eligible).length = 3 := by
  decide +kernel

theorem two_hops_have_four : (around eligible center).length = 4 := by
  decide +kernel

theorem separate_split_does_not_pollute_batch :
    14 ∈ pivots eligible ∧ 14 ∉ pivots (around eligible center) := by
  decide +kernel

theorem full_catalog_declines : spliceBoard complete eligible = none := by
  decide +kernel

def outputSize (f : CNF Nat) : Nat × Nat := (f.length,f.distinctVars.length)

theorem compiled_smaller :
    outputSize complete = (12,19) ∧ (reduce complete).map outputSize = some (8,16) := by
  decide +kernel

theorem reordering_preserves_coverage :
    (reduce complete.reverse).map outputSize = some (8,16) := by
  decide +kernel

theorem missing_declines : reduce missing = none := by
  decide +kernel

theorem captured_declines : reduce captured = none := by
  decide +kernel

theorem selector_is_fresh_for_ambient :
    selectorName (board (around eligible center)) = 8 ∧ 8 ∈ ambient.vars ∧
    selectorName complete = 101 := by
  decide +kernel

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.Controls
