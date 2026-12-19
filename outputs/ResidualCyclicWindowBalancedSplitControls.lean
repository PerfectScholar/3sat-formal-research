import ResidualCyclicWindowBalancedSplit

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit

set_option maxRecDepth 35000
set_option maxHeartbeats 15000000

private def arms (hub : Nat) (side invert : Bool) (n : Nat) : Formula :=
  (List.range n).flatMap fun j =>
    let x := hub + 2*j + 1
    let y := hub + 2*j + 2
    [[(hub,side),(x,false),(y,!invert)],[(hub,side),(x,true),(y,invert)]]

private def wing (hub n : Nat) : Formula := arms hub true false n ++ arms hub false true n

private def doubleWing (n : Nat) : Formula :=
  wing 1 n ++ wing (2*n+2) n ++ [[(0,true),(1,true)],[(0,false),(2*n+2,true)]]

theorem two_split_levels :
    run 0 2 (doubleWing 2) = none ∧ run 0 3 (doubleWing 2) = some true := by decide +kernel

theorem recursive_copy_input :
    let q := presentForReduction (doubleWing 2)
    wireSolve 0 q = some true := by decide
#eval (wireHubFrontier 0 (presentForReduction (doubleWing 2)),
  wireSolve 0 (presentForReduction (doubleWing 2)))

private def dense (n : Nat) : Formula :=
  (List.range n).flatMap fun x =>
    ((List.range n).filter (· != x)).map fun y => [(x,true),(x,false),(y,true)]

theorem dense_control_has_no_balanced_pivot : locate (dense 4) = none := by decide +kernel

#print axioms two_split_levels
#print axioms recursive_copy_input
#print axioms dense_control_has_no_balanced_pivot

end CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit
