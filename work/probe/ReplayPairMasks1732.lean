import ResidualScopeGuardStarTriangleFreePacketPairMasks
import ModThreePairMasksWidthThreeHard

namespace CanonicalResidual.ModThreeDense.PairMasks.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Gadget)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

set_option maxHeartbeats 2400000
set_option maxRecDepth 19000

/-- x0=x2+x3+1 allows equal Boolean inputs.
x1=x2-x3+2 allows unequal Boolean inputs. -/
def incompatiblePairs : Input := ⟨4,[⟨[1,0,2,2],1⟩,⟨[0,1,2,1],2⟩]⟩

def threeFree : Input := ⟨4,[⟨[1,2,2,2],0⟩]⟩

def exactOne : CNF Nat := [[(0,true),(1,true),(2,true)]]

theorem affine_compatible : ModThreeDense.decide incompatiblePairs = true := by decide +kernel

theorem unary_open : CoordinateMasks.solve incompatiblePairs = none := by decide +kernel

theorem joint_pair_rejects : PairMasks.solve incompatiblePairs = some false := by decide +kernel

theorem wider_signature_open : PairMasks.solve threeFree = none := by decide +kernel

theorem previous_exactOne_open : Packet.vote exactOne = none := by decide +kernel

theorem pair_exactOne_sat : Packet.Pairs.vote exactOne = some true := by decide +kernel

theorem raw_packet_sat (g : Gadget) (k cap : Nat) :
    Packet.Pairs.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack exactOne))) = some true := by
  have shape : exactOne.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)
  have positive : ∀ r ∈ exactOne,Packet.positiveRow r = true :=
    List.all_eq_true.mp (by decide +kernel)
  simp [Packet.Pairs.decide,Packet.Pairs.tryPairs_on_padded_pack g shape positive,pair_exactOne_sat]

#eval (ModThreeDense.decide incompatiblePairs, CoordinateMasks.solve incompatiblePairs,
  PairMasks.solve incompatiblePairs, PairMasks.solve threeFree,
  Packet.vote exactOne, Packet.Pairs.vote exactOne)

end CanonicalResidual.ModThreeDense.PairMasks.Replay

