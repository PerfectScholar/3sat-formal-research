import ResidualAffinePhaseMaskGramAlternationGuardedNative
import ResidualAffinePhaseMaskGramAlternationGuardedCycles

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Controls

open Cslib.Logic.PL
open AffineRows (Equations)

set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

#guard (Implication.decide (([] : Equations),Implication.Controls.guarded 8)).isNone
#guard ((infer (([] : Equations),Implication.Controls.guarded 8)).map List.length) == some 2
#guard ((infer (([] : Equations),GuardCycle.cycle 5)).map List.length) == some 1
#guard Guarded.decide (([] : Equations),Implication.Controls.guarded 8) == some true
#guard Guarded.decide (([⟨[8],true⟩,⟨[8],false⟩] : Equations),Implication.Controls.guarded 8) == some false

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Controls
