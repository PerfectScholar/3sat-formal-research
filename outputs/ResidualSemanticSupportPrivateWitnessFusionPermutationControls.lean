import ResidualSemanticSupportPrivateWitnessFusionPermutationNative
import ResidualSemanticSupportPrivateWitnessFusionPermutationCommute
import ResidualSemanticSupportPrivateWitnessFusionPeakControls

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Permutation.Controls

open Join (Board Factor)
open Sparse (Pair)

set_option maxHeartbeats 1900000
set_option maxRecDepth 19500

def left : Factor := ([1, 3], [[], [1]])
def right : Factor := ([1, 3], [[], [3]])
def middle : Factor := ([2, 4, 5], [[], [2], [4]])

def repeated : Board := [left, middle, right]

def counts (ts : Board) : Nat × Nat × Nat :=
  let legal := Peak.legal ts
  (legal.length, legal.dedup.length, (compact legal).length)

def shortPair : Pair := (left, right)

def longPair : Pair :=
  (([6, 7, 8, 9], [6, 7, 8, 9].sublists), ([6, 10, 11, 12], [6, 10, 11, 12].sublists))

def independent : Board :=
  [shortPair.1, longPair.1, shortPair.2, longPair.2, ([7, 8, 9], [[]]), ([10, 11, 12], [[]])]

private def twoSteps (p q : Pair) : Nat × Nat :=
  let first := Sparse.replace independent p
  (Peak.bits first, Peak.bits (Sparse.replace first q))

def overlappingLeft : Pair := (([1, 2], [[]]), ([1, 3], [[]]))

def overlappingRight : Pair := (([1], [[]]), ([1, 4], [[1], [1, 4]]))

def overlapping : Board :=
  [overlappingLeft.1, overlappingRight.1, overlappingLeft.2, overlappingRight.2]

theorem overlapping_fusion_alias :
    Sparse.fuse (Sparse.boundary overlapping overlappingLeft) overlappingLeft = overlappingRight.1 ∧
    (Sparse.replace (Sparse.replace overlapping overlappingLeft) overlappingRight).length = 1 ∧
    (Sparse.replace (Sparse.replace overlapping overlappingRight) overlappingLeft).length = 2 := by
  decide +kernel

theorem overlapping_moves_legal :
    let leftFirst := Sparse.replace overlapping overlappingLeft
    let rightFirst := Sparse.replace overlapping overlappingRight
    leftFirst ∈ Peak.legal overlapping ∧
      Sparse.replace leftFirst overlappingRight ∈ Peak.legal leftFirst ∧
      rightFirst ∈ Peak.legal overlapping ∧
      Sparse.replace rightFirst overlappingLeft ∈ Peak.legal rightFirst := by
  decide +kernel

/-- info: ((6, 4, 3), some 110) -/
#guard_msgs in
#eval (counts repeated, (start repeated).map Peak.price)

/-- info: (2774, (7323, 7218), 2669, 7218) -/
#guard_msgs in
#eval (Peak.bits independent, twoSteps longPair shortPair, twoSteps shortPair longPair)

/-- info: ((42, 42, 42), 30, 30, 30) -/
#guard_msgs in
#eval (counts Peak.Controls.full, counts Peak.Controls.missing)

/-- info: (some 3107, some 2332) -/
#guard_msgs in
#eval ((start Peak.Controls.full).map Peak.price, (start Peak.Controls.missing).map Peak.price)

/-- info: (some false, some true) -/
#guard_msgs in
#eval (raw NAE.fano, raw (NAE.fano.drop 2))

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Permutation.Controls
