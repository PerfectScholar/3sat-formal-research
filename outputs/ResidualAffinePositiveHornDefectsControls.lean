import ResidualAffinePositiveHornDefectsNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.PositiveDefects.OrientedHorn

open Cslib.Logic.PL Cslib.Complexity
open Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate.BoundaryLower (encoded)
open CanonicalResidual.PinSummary.MomentBall (selections selections_count)

set_option maxHeartbeats 2600000
set_option maxRecDepth 20500

theorem candidates_count (cap : Nat) (s : State) :
    (selections cap (XORSAT.labels s.1)).length = ((XORSAT.labels s.1).length+1)^cap :=
  selections_count ..

private def gate (x y helper : Nat) : CNF Nat :=
  AffineCertificate.rows (x,y,helper,true) ++ [[(helper,false)]]

private def positiveChain : CNF Nat := encoded 2 ++ gate 0 1 9

private def blockedChain : CNF Nat := positiveChain ++ gate 2 3 10

private def shuffledChain : CNF Nat :=
  PolarityChange.formula (fun v => v % 3 == 0) (positiveChain.reverse.map List.reverse)

theorem raw_sat_controls :
    (prepare (extract positiveChain)).1.length = 1 ∧
    runCNF 0 positiveChain = none ∧ runCNF 1 positiveChain = some true ∧
    runCNF 1 shuffledChain = some true ∧
    Cofactor.HornBlock.Orientation.decideHorn positiveChain = none := by
  decide +kernel

theorem extraction_scope_controls :
    (XORSAT.labels (extractFrom positiveChain positiveChain).1).contains 4 = true ∧
    (privateNames (prepare (extract positiveChain))).contains 4 = true ∧
    runMixed 1 (extractFrom positiveChain positiveChain) = none := by
  decide +kernel

theorem raw_unsat_controls :
    (prepare (extract blockedChain)).1.length = 2 ∧
    runCNF 1 blockedChain = none ∧ runCNF 2 blockedChain = some false := by
  decide +kernel

private def signConflict : CNF Nat :=
  AffineCertificate.rows (0,1,2,true) ++
    [[(0,true),(20,true)],[(0,false),(20,false)],[(1,true),(21,true)],[(2,true),(22,true)]]

theorem signed_interface_limit :
    (prepare (extract signConflict)).1.length = 1 ∧
    TwoSAT.solve (orientation (prepare (extract signConflict))) = false ∧
    runCNF 1 signConflict = none ∧
    signConflict.eval (fun v => v == 0 || v == 21 || v == 22) = true := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.PositiveDefects.OrientedHorn
