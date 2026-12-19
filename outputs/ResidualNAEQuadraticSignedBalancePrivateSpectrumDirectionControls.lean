import ResidualNAEQuadraticSignedBalancePrivateSpectrumDirectionNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumGlobalControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Direction.Controls

open Global (MaskRow)
set_option maxHeartbeats 14000000
set_option maxRecDepth 25000

def core : Vertices := [(0,true),(1,true),(2,true),(3,true)]
def a : MaskRow := (core,[0,2,4])
def flippedDouble : Vertices := [(3,false),(2,false),(1,false),(0,false),
  (1,false),(0,false),(3,false),(2,false),(7,true),(7,false)]
def b : MaskRow := (flippedDouble,[3,5,7])

theorem proportional_keys : (normalize a).1=(normalize b).1 := by decide +kernel
theorem common_only_zero : fuse [normalize a,normalize b]=[((normalize a).1,[0])] := by decide +kernel

theorem merged_original_bank : (reduce (Global.reduce Global.Controls.input)).2=
    [((normalize a).1,[0])] := by decide +kernel

theorem conflicting_domains : fuse [normalize a,normalize (core,[1,3])]=[((normalize a).1,[])] := by decide +kernel

theorem distinct_directions_kept : (fuse [normalize a,normalize ([(0,true),(1,false)],[1])]).length=2 := by decide +kernel

#print axioms proportional_keys
#print axioms common_only_zero
#print axioms merged_original_bank
#print axioms conflicting_domains
#print axioms distinct_directions_kept

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Direction.Controls
