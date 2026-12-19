import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def oppositePair : TallyRow := ([(0,1),(1,1)],[0])
def pinnedPair : TallyRow := ([(0,1),(1,1)],[-2])

theorem opposite_board : close 2 oppositePair [0]=[Period.Learn.equation [1,0]] ∨
    close 2 oppositePair [0]=[Period.Learn.equation [0,1]] := by decide +kernel

theorem pinned_board : close 2 pinnedPair []=[] := by decide +kernel

theorem opposite_initial : (initial 2 oppositePair).isSome=true := by decide +kernel

theorem opposite_both_constant : Constant oppositePair [0] [0,1] := by
  have valid : TallyProject.Valid 2 oppositePair := by refine ⟨?_,?_⟩ <;> decide +kernel
  apply (close_exact 2 oppositePair [0] valid [0,1]).mp
  rcases opposite_board with h|h <;> rw [h] <;> exact fun e em=>by
    obtain rfl := List.mem_singleton.mp em
    rfl

theorem opposite_unit_free : ¬Constant oppositePair [0] [0] := by
  have valid : TallyProject.Valid 2 oppositePair := by refine ⟨?_,?_⟩ <;> decide +kernel
  exact (test_exact 2 oppositePair [0] [0] valid).mp (by decide +kernel)

#print axioms opposite_board
#print axioms pinned_board
#print axioms opposite_initial
#print axioms opposite_both_constant
#print axioms opposite_unit_free

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Controls
