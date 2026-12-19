import ResidualConditionalHornGroupedAffineQuotientRecursionFactored
import ResidualConditionalHornGroupedAffineQuotientRecursionSharedNative
import ResidualAffineBoundarySyndromeNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
  (parts parts_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev O := encOption B
private abbrev Os := encList O
private abbrev C := encCNF

theorem collect_poly : ComputableInPolyTime collect Os O := by
  let no := contains (id' (encIn := Os)) (const (encOut := O) (some false))
  let yes := allWithInput (test := fun (_ : List (Option Bool)) b => b == some true) id'
    (beq (snd Os O) (const (some true)))
  exact no.ite (const (some false)) (yes.ite (const (some true)) (const none))

attribute [local irreducible] parts collect Shared.attemptWith in
theorem splitStage_poly {ask : Rows → Option Bool} (native : ComputableInPolyTime ask C O) :
    ComputableInPolyTime (splitStage ask) C O :=
  (computableInPolyTime_all_length_le 3).ite
    (collect_poly.comp ((map (Shared.attemptWith_poly native)).comp parts_poly)) (const none)

attribute [local irreducible] splitStage in
theorem run_poly (n : Nat) : ComputableInPolyTime (run n) C O := by
  induction n with
  | zero => exact splitStage_poly (const none)
  | succ n ih => exact splitStage_poly ih

#print axioms collect_poly
#print axioms splitStage_poly
#print axioms run_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components
