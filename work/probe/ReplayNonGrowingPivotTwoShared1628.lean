import ResidualNonGrowingPivotTwoSharedNative

namespace CanonicalResidual.NonGrowingPivot.Overlap.TwoShared.Replay

open Cslib.Logic.PL

set_option maxHeartbeats 1600000

def shape : Job := (((0,true),(1,true)),(((2,true),(3,true)),((4,true),(5,true))))

def full : CNF Nat := bank shape

def oneExternal : CNF Nat := full ++ [[(1,true)]]

def twoExternal : CNF Nat := full ++ [[(0,true)],[(1,true)]]

def reordered (f : CNF Nat) : CNF Nat :=
  CNF.relabel (fun v => 41 - v*3) (f.reverse.map List.reverse)

#eval (pick full, pick oneExternal, pick twoExternal)
#eval ((step full).length,(step oneExternal).length,(step twoExternal).length,
  (step (reordered full)).length)

theorem earlier_rules_decline :
    NonGrowingPivot.pick (normalize full) = none ∧ Overlap.pick (normalize full) = none := by
  decide +kernel

theorem both_hidden :
    full.length = 16 ∧ (pick full).map Prod.snd = some true ∧ (step full).length = 8 := by
  decide +kernel

theorem one_hidden :
    oneExternal.length = 17 ∧ (pick oneExternal).map Prod.snd = some false ∧
      (step oneExternal).length = 11 ∧
      (step oneExternal).any (fun r => sameLiterals r [(1,true)]) = true := by
  decide +kernel

theorem both_exposed :
    pick twoExternal = none ∧ step twoExternal = twoExternal := by
  decide +kernel

theorem one_hidden_needs_side :
    (equality shape).eval (fun _ => false) = true ∧
      (summary (shape,false)).eval (fun _ => false) = false := by
  decide +kernel

theorem renamed_reversed_finds_both :
    (pick (reordered full)).map Prod.snd = some true ∧
      (step (reordered full)).length = 8 := by
  decide +kernel

def signed : CNF Nat :=
  bank (((0,false),(1,true)),(((2,true),(3,false)),((4,false),(5,true))))

theorem signed_root_mirrors :
    (pick signed).map Prod.snd = some true ∧ (step signed).length = 8 := by
  decide +kernel

end CanonicalResidual.NonGrowingPivot.Overlap.TwoShared.Replay
