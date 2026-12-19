import ResidualAffineFrameRankOneNative

namespace CanonicalResidual.AffineFrameRankOne.Examples

open Cslib.Logic.PL Cslib.Complexity

private def board (agree : Bool) : CNF Nat :=
  AffineCertificate.rows (0,1,2,true) ++ AffineCertificate.rows (0,3,4,agree) ++
    [[(1,false),(3,true)],[(3,false),(1,true)],
     [(2,false),(4,true)],[(4,false),(2,true)],[(0,false),(1,false)]]

set_option maxHeartbeats 1800000 in
theorem quotient_rank_one_in_raw_input :
    AffineFrameFeedback.decideCNF (board true) = none ∧
    rankSolve (prepare (board true)) = some true ∧ decideCNF (board true) = some true := by
  decide +kernel

theorem opposite_parity_is_incompatible :
    rankSolve (prepare (board false)) = some false ∧ decideCNF (board false) = some false := by
  decide +kernel

private def pairParity : XORSAT.System := [⟨[0,1,2],true⟩,⟨[3,4,5],true⟩]

private def cross : CNF Nat :=
  ([0,1,2] : List Nat).flatMap fun x => ([3,4,5] : List Nat).map fun y => [(x,false),(y,false)]

set_option maxHeartbeats 1600000 in
theorem independent_parities_remain_outside :
    rankSolve (pairParity,cross) = none ∧ rankSolve (pairParity,cross.take 8) = none := by
  decide +kernel

end CanonicalResidual.AffineFrameRankOne.Examples
