import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodQuotientRowNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodLearnControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.QuotientRow.Controls

open Cslib.Logic.PL Cslib.Complexity
open Period.Controls (hiddenPeriod broken nae)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

theorem nae_one_denial : compile 2 3 nae=some [[Learn.equation [1,2],Learn.equation [0,2]]] := by
  unfold compile
  rw [Learn.Controls.nae_basis]
  decide +kernel

theorem hidden_count : (compile 3 15 hiddenPeriod).map List.length=some 7 := by
  unfold compile
  rw [Learn.Controls.hidden_basis]
  decide +kernel

theorem hidden_rank_gate : compile 2 15 hiddenPeriod=none := by
  unfold compile
  rw [Learn.Controls.hidden_basis]
  decide +kernel

theorem broken_rank_gate : compile 3 15 broken=none := by
  unfold compile
  rw [Learn.Controls.broken_basis]
  decide +kernel

theorem nae_denial_exact (a : Nat→Bool) :
    (¬ AffineSystem.Holds [Learn.equation [1,2],Learn.equation [0,2]] a)↔Direction.Holds a nae := by
  have valid : TallyProject.Valid 3 nae := by refine ⟨?_,?_⟩ <;> decide +kernel
  have eq := compile_exact 2 3 nae valid _ nae_one_denial a
  simpa only [List.forall_mem_singleton] using eq

#print axioms nae_one_denial
#print axioms hidden_count
#print axioms hidden_rank_gate
#print axioms broken_rank_gate
#print axioms nae_denial_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.QuotientRow.Controls

