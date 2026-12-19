import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Controls

open Direction (TallyRow)
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000

def nae : TallyRow := ([(0,1),(1,1),(2,1)],[-1,1])
def hiddenPeriod : TallyRow := ([(0,1),(1,2),(2,4),(3,8)],[-15,-1])
def broken : TallyRow := (hiddenPeriod.1,15::hiddenPeriod.2)

theorem nae_period : localPeriods 3 nae=[[0,1,2]] := by decide +kernel

theorem local_scan_misses_three_coordinate_period : localPeriods 15 hiddenPeriod=[] ∧
    splitCheck 15 hiddenPeriod [0,1,2]=true := by decide +kernel

theorem one_tally_breaks_period : splitCheck 15 broken [0,1,2]=false := by decide +kernel

theorem hidden_period_certified : Stable hiddenPeriod [0,1,2] :=
  (split_check_exact 15 hiddenPeriod [0,1,2] (by
    refine ⟨?_ ,?_⟩ <;> decide +kernel)).mp local_scan_misses_three_coordinate_period.2

theorem fano_local_periods : Combined.Controls.fanoState.2.all
    (fun r=>splitCheck 3 r (TallyProject.names r.1))=true := by decide +kernel

#print axioms nae_period
#print axioms local_scan_misses_three_coordinate_period
#print axioms one_tally_breaks_period
#print axioms hidden_period_certified
#print axioms fano_local_periods

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Controls

