import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCenteredEnergyNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open Combined.Controls (fanoState)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def point : TallyRow := ([(0,1),(1,1)],[2])
def extremes : TallyRow := ([(0,1),(1,1)],[-2,2])
def middle : TallyRow := ([(0,1),(1,1)],[0])
def irregular : TallyRow := ([(0,1),(1,2),(2,4)],[-7,1,5])

theorem point_profile : negative (profile 2 point)=false ∧ center (profile 2 point)=4 ∧
    ceiling (profile 2 point)=0 ∧ tight (profile 2 point)=true := by decide +kernel

theorem extreme_profile : negative (profile 2 extremes)=true ∧ center (profile 2 extremes)=0 ∧
    ceiling (profile 2 extremes) = -16 ∧ tight (profile 2 extremes)=true := by decide +kernel

theorem signed_conflict : solveCentered 0 2 ([],[extremes,middle])=some false := by decide +kernel

theorem point_positive : solveCentered 0 2 ([],[point])=some true := by decide +kernel

theorem irregular_not_tight : tight (profile 7 irregular)=false := by decide +kernel

theorem fano_exact_profiles : (reports 3 fanoState).all (fun p=>tight p.2)=true := by decide +kernel

theorem fano_quadratic_rejects : CliqueBalance.fast (compiled (reports 3 fanoState))=some false := by decide +kernel

theorem fano_centered_decides : solveCentered 0 3 fanoState=some false := by
  unfold solveCentered decideReports energy
  dsimp only
  rw [fano_quadratic_rejects]
  decide +kernel

#print axioms point_profile
#print axioms extreme_profile
#print axioms signed_conflict
#print axioms point_positive
#print axioms irregular_not_tight
#print axioms fano_exact_profiles
#print axioms fano_quadratic_rejects
#print axioms fano_centered_decides

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered.Controls
