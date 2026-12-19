import ResidualNAEQuadraticSignedBalanceWidePortParityBankNative
import ResidualNAEQuadraticSignedBalanceFourPortFixed

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.Bank.Entry

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

/-- Read a complete parity bank before enumerating candidate boundaries.
An unrecognized bank proceeds to the existing balance solver. -/
def solve (k : Nat) (s : Feedback.State) : Option Bool :=
  (Bank.solve (Gram.rows s)).orElse fun _=>FourPortProjection.Search.Fixed.solve k s

theorem solve_exact (k : Nat) (s : Feedback.State) (b : Bool) (hit : solve k s=some b) :
    b=true↔∃ a,Feedback.Models s a := by
  cases h : Bank.solve (Gram.rows s) with
  | none => exact FourPortProjection.Search.Fixed.solve_exact k s b (by simpa [solve,h] using hit)
  | some v =>
    have ok : Bank.solve (Gram.rows s)=some b := by simpa [solve,h] using hit
    exact (Bank.solve_exact _ _ ok).trans (exists_congr (Gram.models_rows s))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) Feedback.encState (encOption encBool) :=
  CliqueBalance.Recover.FourBoundary.or_else_poly (Bank.solve_poly.comp Gram.rows_poly)
    (FourPortProjection.Search.Fixed.solve_poly k)

#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.Bank.Entry
