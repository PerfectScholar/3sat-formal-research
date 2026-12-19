import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodFrequencyNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Frequency.Controls

open Period.Controls (hiddenPeriod broken nae)
set_option maxHeartbeats 9500000
set_option maxRecDepth 20000

theorem hidden_stabilizer_yields_no_separator : separate 15 hiddenPeriod [0,1,2]=none := by decide +kernel

theorem hidden_nonperiods_have_distinct_separators :
    separate 15 hiddenPeriod [0]=some [0,2] ∧ separate 15 hiddenPeriod [3]=some [3] := by decide +kernel

theorem separators_respect_every_period (m : Mask) (stable : Stable hiddenPeriod m) :
    parity [0,2] m=false ∧ parity [3] m=false := by
  have valid : TallyProject.Valid 15 hiddenPeriod := by
    refine ⟨?_,?_⟩ <;> decide +kernel
  exact ⟨(separates_all_periods 15 hiddenPeriod [0] [0,2] valid hidden_nonperiods_have_distinct_separators.1).2 m stable,
    (separates_all_periods 15 hiddenPeriod [3] [3] valid hidden_nonperiods_have_distinct_separators.2).2 m stable⟩

theorem changed_tally_exposes_destroyed_period : separate 15 broken [0,1,2]=some [2] := by decide +kernel

theorem nae_frequency_respects_complement :
    separate 3 nae [0]=some [0,2] ∧ separate 3 nae [0,1,2]=none := by decide +kernel

#print axioms hidden_stabilizer_yields_no_separator
#print axioms hidden_nonperiods_have_distinct_separators
#print axioms separators_respect_every_period
#print axioms changed_tally_exposes_destroyed_period
#print axioms nae_frequency_respects_complement

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Frequency.Controls

