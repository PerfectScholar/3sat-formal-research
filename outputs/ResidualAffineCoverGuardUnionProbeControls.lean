import ResidualAffineCoverGuardUnionProbe
import ResidualAffineCoverGuardRankFourDirectControls

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.UnionControls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make)
open RankFourControls (oppositeLine sameLine)

set_option maxRecDepth 11800
set_option maxHeartbeats 2400000

def board : Equations :=
  [⟨[1,2],false⟩,⟨[5,3],true⟩,⟨[5,7],true⟩]

def original : UnionInput :=
  (board,(make (Path.rowAt 0 0),make (Path.rowAt 0 1)))

def flipped : UnionInput :=
  (board,(make (Path.rowAt 0 0),make (Path.changedPair.getD 1 [])))

theorem one_flip_keeps_both_pairs_eligible :
    readyUnion original = true ∧ readyUnion flipped = true := by
  decide +kernel

theorem fixed_guard_loses_activation_after_one_flip :
    findFour (Path.chain 0) = some oppositeLine ∧
    findFour Path.changedPair = some sameLine ∧
    XORSAT.solve (oppositeLine ++ board) = true ∧ XORSAT.solve (sameLine ++ board) = true ∧
    rank board oppositeLine = 1 ∧ rank board sameLine = 2 := by
  decide +kernel

theorem direct_union_finds_both_controls :
    (findUnion original).isSome = true ∧ (findUnion flipped).isSome = true := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.UnionControls

