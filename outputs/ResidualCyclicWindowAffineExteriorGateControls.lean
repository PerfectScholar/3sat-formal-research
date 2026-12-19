import ResidualCyclicWindowAffineExteriorGateSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ExteriorGate.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open TernaryMixedRelation (Point points)

set_option maxHeartbeats 9200000
set_option maxRecDepth 20000

def leftSide : List Nat := [0,1,2,6,7,8]
def rightSide : List Nat := [3,4,5,9,10,11]

def frame (x y z start : Nat) : CNF Nat :=
  let a := start
  let b := start+1
  let c := start+2
  [[(a,true),(b,true)],[(b,true),(c,true)],[(x,true),(a,true)],[(x,true),(b,true)],[(x,true),(c,true)],
    [(y,false)],[(x,true),(z,true)],[(y,false),(x,true)]]

def guarded (bad : Bool) : State :=
  ([⟨[0,3],false⟩,⟨[1,4],false⟩,⟨[2,5],false⟩,⟨[6,7,8],!bad⟩,⟨[9,10,11],true⟩],
    frame 0 1 2 6 ++ frame 4 3 5 9)

def pinned (bad : Bool) : State :=
  let s := guarded bad
  (s.1,s.2 ++ [[(4,false)],[(5,true)]])

def originalComplete (s : State) (g : List Nat) : Option Bool :=
  (ThreeBitBranch.axes s.1 g).map fun p => ThreeBitBranch.Encoding.complete (ThreeBitBranch.replies 0 s g p)

def scanned (s : State) (g : List Nat) : Option (Nat × Bool × Nat × Nat × Nat) :=
  (ThreeBitBranch.axes s.1 g).map fun p =>
    let rs := report 0 s g p
    (rs.countP fun r => r.2.isSome,complete rs,(cells rs true).length,(cells rs false).length,(table rs).length)

theorem old_queries_incomplete :
    originalComplete (guarded false) leftSide = some false ∧
      originalComplete (guarded false) rightSide = some false := by
  decide +kernel

theorem four_left_queries_suffice :
    scanned (guarded false) leftSide = some (4,true,1,3,1) ∧
      scanned (guarded false) rightSide = some (4,true,1,3,1) := by
  decide +kernel

def excludedUnknowns (s : State) (g : List Nat) : Option (Nat × Nat) :=
  (ThreeBitBranch.axes s.1 g).map fun p =>
    let before := ThreeBitBranch.replies 0 s g p
    let after := report 0 s g p
    ((before.zip after).countP fun q => q.1.2.isNone && q.2.2.isNone,
      before.countP fun q => q.2.isNone)

theorem both_unknown_words_excluded :
    excludedUnknowns (guarded false) leftSide = some (2,2) ∧
      excludedUnknowns (guarded false) rightSide = some (2,2) := by
  decide +kernel

theorem one_live_word_covers_every_model :
    scanned (pinned false) leftSide = some (1,true,1,0,8) ∧
      ((offer 0 (pinned false) leftSide).map fun s => (s.1.length,s.2.length)) = some (1,10) := by
  decide +kernel

theorem one_live_word_refuted :
    scanned (pinned true) leftSide = some (1,true,0,1,0) := by
  decide +kernel

theorem pinned_decides (bad : Bool) : ExteriorGate.solveResidual 0 (pinned bad) = some (!bad) := by
  cases bad <;> decide +kernel

theorem binary_completion_admits_an_irrelevant_corner :
    let yes : List Point := [(false,false,true),(false,true,false),(true,false,false)]
    let no : List Point := [(true,true,true)]
    (false,false,false) ∈ completion yes no ∧ (true,true,true) ∉ completion yes no := by
  decide +kernel

#print axioms old_queries_incomplete
#print axioms four_left_queries_suffice
#print axioms both_unknown_words_excluded
#print axioms one_live_word_covers_every_model
#print axioms one_live_word_refuted
#print axioms pinned_decides
#print axioms binary_completion_admits_an_irrelevant_corner

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ExteriorGate.Controls
