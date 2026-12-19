import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCenteredRestrictionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered.Restriction.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def loose : TallyRow := ([(0,1),(1,1)],[-2,0,2])
def middle : TallyRow := ([(0,1),(1,1)],[0])
def first : TallyRow := ([(0,1)],[1])
def second : TallyRow := ([(1,1)],[-1])
def bank : TallyState := ([],[loose,first,second])
def shrunk : TallyState := ([],[middle,first,second])

theorem initially_loose : tight (profile 2 loose)=false ∧ Centered.solveCentered 0 2 bank=none := by decide +kernel

theorem reject_ends : ask 0 (reports 2 bank) loose (-2)=some false ∧
    ask 0 (reports 2 bank) loose 2=some false := by decide +kernel

theorem shrinks : refine 0 2 bank=shrunk := by decide +kernel

theorem shrunk_tight : (reports 2 shrunk).all (fun p=>tight p.2)=true := by decide +kernel

theorem shrunk_positive : Centered.solveCentered 0 2 shrunk=some true := by decide +kernel

theorem fixed : refine 0 2 shrunk=shrunk := by decide +kernel

theorem closes : close 0 2 bank=shrunk := by
  unfold close
  have fuel : volume bank.2+1=6 := by decide +kernel
  rw [fuel]
  change ((refine 0 2)^[5+1] bank)=shrunk
  rw [Function.iterate_succ_apply,shrinks,Function.iterate_fixed fixed]

#print axioms initially_loose
#print axioms reject_ends
#print axioms shrinks
#print axioms shrunk_tight
#print axioms shrunk_positive
#print axioms fixed
#print axioms closes

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered.Restriction.Controls
