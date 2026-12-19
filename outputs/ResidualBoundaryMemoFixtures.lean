import ResidualBoundaryMemo

/-! The selected singleton has two phases with the same connected keys. -/
namespace CanonicalResidual.BatchSeparators

open scoped BigOperators

private def commonWings (width : Nat) : Key :=
  (Finset.range width).biUnion fun v =>
    {{(v,false),(width,true)},{(v,true),(width,true)},
      {(v,false),(width+1,true)},{(v,true),(width+1,true)}}

#guard choose (commonWings 1) 1 = some ({0} : Finset Nat)
#guard (legalBoundaryPhases (commonWings 1) {0}).card = 2
#guard (childPlans (commonWings 1) {0}).card = 1
#guard (childMenu (commonWings 1) {0}).card = 2
#guard visits 1 3 (commonWings 1) = 5
#guard memoVisits 1 3 (commonWings 1) = 3
#guard solvePiece 1 1 3 (commonWings 1)
#guard memoSolvePiece 1 1 3 (commonWings 1)
#guard memoSolve 1 1 (commonWings 1)

private def inconsistent : Key := insert ({(1,false)} : Row) (commonWings 1)

#guard !(solvePiece 1 1 3 inconsistent)
#guard !(memoSolvePiece 1 1 3 inconsistent)
#guard !(memoSolve 1 1 inconsistent)

private def separateWings (width : Nat) : Key :=
  let center := 2*width
  let other := center+1
  let links := (Finset.range width).biUnion fun v =>
    {{(v,true),(v+width,true)},{(v,false),(v+width,false)},
      {(center,true),(v+width,true)}}
  insert ({(0,true),(other,true)} : Row) (insert ({(0,false),(other,true)} : Row) links)

private def explicitBoundary := Finset.range 4

#guard decide (Balanced (commonWings 4) explicitBoundary)
#guard (legalBoundaryPhases (commonWings 4) explicitBoundary).card = 16
#guard (childPlans (commonWings 4) explicitBoundary).card = 1
#guard (childMenu (commonWings 4) explicitBoundary).card = 2
#guard (∑ bits ∈ explicitBoundary.powerset,
  (Components.blocks (residual (commonWings 4) explicitBoundary bits)).card) = 32
#guard decide (Balanced (separateWings 4) explicitBoundary)
#guard (legalBoundaryPhases (separateWings 4) explicitBoundary).card = 16
#guard (childPlans (separateWings 4) explicitBoundary).card = 16
#guard (childMenu (separateWings 4) explicitBoundary).card = 17

end CanonicalResidual.BatchSeparators
