import ResidualChainResourceTicketQuotientBarrierNative
import ResidualChainResourceLiveDemandSplitControls

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.Barrier.Controls

open Cslib.Logic.PL Cslib.Complexity
open LiveDemand

private abbrev source := Split.Controls.source

private theorem shape (b : Bool) : (source b).IsExactThreeDistinct := by
  apply (EUThreeSAT.syntaxCheck_iff _).mp
  cases b <;> decide +kernel

theorem both_padded_decline (cap : Nat) : declineCheck cap (raw cap (source false)) = true ∧
    declineCheck cap (raw cap (source true)) = true := ⟨raw_declines cap (shape false),raw_declines cap (shape true)⟩

theorem opposite_padded_answers (cap : Nat) : ¬ (raw cap (source false)).Satisfiable ∧
    (raw cap (source true)).Satisfiable := by
  rw [raw_sat,raw_sat]
  exact ⟨fun h => Split.Controls.opposite_answers.1 ((Split.encode_sat _).mpr h),
    (Split.encode_sat _).mp Split.Controls.opposite_answers.2⟩

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.Barrier.Controls
