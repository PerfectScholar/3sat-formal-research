import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSharedNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullQuotientControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Shared.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

open AffineHull.Controls (pinnedOr)

def pin0 : TallyRow := ([(0,1)],[-1])
def pin1 : TallyRow := ([(1,1)],[-1])
def pair : TallyState := ([],[pinnedOr,pin0])
def triple : TallyState := ([],[pinnedOr,pin0,pin1])

theorem prior_gate : (packet 1 5 pinnedOr).2=none := by decide +kernel

theorem local_rank : (summary 5 pinnedOr).2.length=2 := by decide +kernel

theorem shared_rank : (relative (background pair.1 (plans 5 pair)) (pinnedOr,summary 5 pinnedOr)).length=1 := by
  decide +kernel

theorem shared_ready : Period.QuotientBank.ready (reports 1 (background pair.1 (plans 5 pair)) (plans 5 pair))=true := by
  decide +kernel

theorem shared_positive : solveShared 1 5 pair=some true := by decide +kernel

theorem shared_negative : solveShared 1 5 triple=some false := by decide +kernel

def nae : TallyRow := ([(0,1),(1,1),(2,1)],[-1,1])

theorem nae_no_affine : (summary 3 nae).1=[] ∧ (summary 3 nae).2.length=2 := by decide +kernel

#print axioms prior_gate
#print axioms local_rank
#print axioms shared_rank
#print axioms shared_ready
#print axioms shared_positive
#print axioms shared_negative
#print axioms nae_no_affine

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Shared.Controls
