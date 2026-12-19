import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullQuotientNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def pinnedOr : TallyRow := ([(0,1),(1,1),(2,3)],[-3,-1])

theorem pinned_pair_no_remainder : (remainder 2 pinnedPair []).length=0 := by decide +kernel

theorem prior_gate : Period.QuotientRow.compile 2 5 pinnedOr=none := by decide +kernel

theorem pinned_or_ranks :
    (Period.Learn.close 5 pinnedOr).length=3 ∧
    (hull 5 pinnedOr [0]).length=1 ∧
    (remainder 5 pinnedOr [0]).length=2 := by decide +kernel

theorem pinned_or_packet : (packet 2 5 pinnedOr).2.isSome=true ∧
    ((packet 2 5 pinnedOr).2.getD []).length=1 ∧ (packet 2 5 pinnedOr).1.length=1 := by decide +kernel

theorem pinned_or_packet_exact (a : Nat→Bool) :
    ((packet 2 5 pinnedOr).1.Holds a ∧ ∀ d∈(packet 2 5 pinnedOr).2.getD [],¬d.Holds a)↔Direction.Holds a pinnedOr := by
  have valid : TallyProject.Valid 5 pinnedOr := by refine ⟨?_,?_⟩ <;> decide +kernel
  exact ⟨packet_complete 2 5 pinnedOr valid a pinned_or_packet.1,packet_sound 2 5 pinnedOr valid a⟩

#print axioms pinned_pair_no_remainder
#print axioms prior_gate
#print axioms pinned_or_ranks
#print axioms pinned_or_packet
#print axioms pinned_or_packet_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Controls
