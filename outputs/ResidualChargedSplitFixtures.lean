import ResidualChargedSplitBarrier

/-! A nonbalanced split can be affordable after exact sharing. -/
namespace CanonicalResidual.ChargedSplits

open BatchSeparators (childMenu)

private def merged : Key := Example.backbone 1 ∪
  {{(0,true),(1,true),(2,true)},{(0,false),(1,true),(2,true)}}

#guard !(decide (BatchSeparators.Balanced merged {0}))
#guard (childMenu merged {0}).card = 1
#guard decide (Affordable (powerWeight 1) (fun _ => 1) merged {0})
#guard choose (powerWeight 1) (fun _ => 1) merged 1 = some ({0} : Finset Nat)
#guard totalCharge (powerWeight 1) (fun _ => 1) 1 1 merged = 2
#guard solvePiece (powerWeight 1) (fun _ => 1) 1 1 1 merged
#guard decide (Affordable (powerWeight 2) (fun f => (vars f).card+1) merged {0})

#guard (vars (Example.input 5)).card = 8
#guard (childMenu (Example.input 5) {0}).card = 2
#guard childMenu (Example.input 5) {0} = {Example.branch 5 false,Example.branch 5 true}
#guard !(decide (Affordable (powerWeight 3) (fun _ => 1) (Example.input 5) {0}))
#guard eliminate (Example.input 5) 0 = Example.backbone 5

end CanonicalResidual.ChargedSplits
