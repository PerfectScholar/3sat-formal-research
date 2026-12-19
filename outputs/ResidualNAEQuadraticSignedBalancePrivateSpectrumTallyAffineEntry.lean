import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyAffineNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyAffine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def solveBank (s : State) : Option Bool := solveMask (Global.reduce s)

theorem solve_bank_exact (s : State) (b : Bool) (hit : solveBank s=some b) : b=true↔∃ a,Models s a :=
  (solve_mask_exact (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly : ComputableInPolyTime solveBank (encPair XORSAT.encoding encBalances) (encOption encBool) := by
  unfold solveBank
  exact solve_mask_poly.comp Global.reduce_poly

theorem original_cycle : solveBank ([],[[(0,true),(1,true)],[(1,true),(2,true)],[(0,true),(2,true)]])=some false := by decide +kernel

theorem original_path : solveBank ([],[[(0,true),(1,true)],[(1,true),(2,true)]])=some true := by decide +kernel

#print axioms solve_bank_exact
#print axioms solve_bank_poly
#print axioms original_cycle
#print axioms original_path

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyAffine
