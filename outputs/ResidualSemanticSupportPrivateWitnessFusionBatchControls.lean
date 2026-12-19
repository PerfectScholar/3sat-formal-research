import ResidualSemanticSupportPrivateWitnessFusionBatchNative
import ResidualSemanticSupportPrivateWitnessFusionPermutationControls

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Batch.Controls

open Join (Board Factor)
open Sparse (Pair)

set_option maxHeartbeats 2000000
set_option maxRecDepth 19500

def overlapSmall : Pair := (([6,1], [[],[6]]), ([6,2], [[],[6]]))
def overlapLarge : Pair := Permutation.Controls.longPair
def isolated : Pair := (([20,21], [[20]]), ([20,22], [[20]]))

def mixed : Board :=
  [overlapLarge.1, overlapSmall.1, overlapLarge.2, overlapSmall.2, isolated.1, isolated.2,
    ([7, 8, 9], [[]]), ([10, 11, 12], [[]])]

def proposed : List Pair := [overlapLarge, isolated, overlapSmall]

theorem shared_variables_admitted :
    6 ∈ overlapSmall.1.1 ∧ 6 ∈ overlapLarge.1.1 ∧ accepts mixed proposed = true := by
  decide +kernel

theorem collision_declined :
    accepts Permutation.Controls.overlapping
      [Permutation.Controls.overlappingLeft, Permutation.Controls.overlappingRight] = false := by
  decide +kernel

theorem repeated_pair_declined : accepts mixed [overlapLarge, overlapLarge] = false := by
  decide +kernel

def sameScopeDifferentRows : Pair := (([1], [[1]]), ([1, 4], [[1], [1, 4]]))

def scopeOnlyBarrier : Board :=
  [Permutation.Controls.overlappingLeft.1, sameScopeDifferentRows.1,
    Permutation.Controls.overlappingLeft.2, sameScopeDifferentRows.2]

theorem conservative_scope_rejection :
    let p := Permutation.Controls.overlappingLeft
    let q := sameScopeDifferentRows
    accepts scopeOnlyBarrier [p,q] = false ∧
      Permutation.sameBoards (run scopeOnlyBarrier [p,q]) (run scopeOnlyBarrier [q,p]) = true := by
  decide +kernel

def trace (ts : Board) (ps : List Pair) : List Nat := (prefixes ts ps).map Peak.bits

/-- info: [3096, 16249, 15980, 15885] -/
#guard_msgs in
#eval trace mixed proposed

/-- info: [3096, 2827, 2732, 15885] -/
#guard_msgs in
#eval trace mixed (ordered mixed proposed)

/-- info: some 15885 -/
#guard_msgs in
#eval (attempt mixed proposed).map Peak.bits

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Batch.Controls
