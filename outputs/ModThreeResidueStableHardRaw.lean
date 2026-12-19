import ModThreeResidueStableHardNative
import ResidualScopeGuardStarTriangleFreePacketHorn

/-! The positive instances associated with the stalled family can be
recovered from the existing raw CNF entry packaging. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.StableHard

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open Encoding.SharedPads (compress compress_poly)
open Encoding.SharedPads.Raw.Packet (pack pack_poly recover recover_exact positiveRow)
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open DenseCode (width)

set_option maxHeartbeats 1450000
set_option maxRecDepth 21400
attribute [local irreducible] ComputableInPolyTime

def positiveGraph (g : Graph) : CNF Nat := assemble (width (Hard.encode g)+3) (paddedGraph g)

def rawGraph (p : Padding.Gadget) (g : Graph) : CNF Nat :=
  FeedbackPadding.pad (compress p (pack (positiveGraph g)))

theorem positive_graph_shape (g : Graph) :
    (positiveGraph g).IsExactThreeDistinct ∧ ∀ r ∈ positiveGraph g,positiveRow r = true := by
  have shape := assemble_shape (padded_valid (DenseCode.graph_supported g))
  refine ⟨shape.1,fun r hr => ?_⟩
  apply List.all_eq_true.mpr
  exact (OneSAT.positiveCheck_iff _).mp shape.2 r hr

theorem raw_graph_recovers (p : Padding.Gadget) (g : Graph) :
    recover p (rawGraph p g) = some (positiveGraph g) :=
  Encoding.SharedPads.Raw.Packet.Pairs.recover_padded_pack p
    (positive_graph_shape g).1 (positive_graph_shape g).2

theorem raw_graph_exact (p : Padding.Gadget) (g : Graph) :
    (rawGraph p g).Satisfiable ↔ g ∈ ThreeColoring :=
  (recover_exact (raw_graph_recovers p g)).symm.trans (padded_graph_assembled g)

theorem raw_graph_routes (p : Padding.Gadget) (g : Graph) :
    Encoding.SharedPads.Raw.Packet.Horn.tryHorn p (rawGraph p g) =
      Encoding.SharedPads.Raw.Packet.Horn.vote (positiveGraph g) := by
  simp only [Encoding.SharedPads.Raw.Packet.Horn.tryHorn,raw_graph_recovers,Option.elim_some]

private theorem outer_pad_poly :
    ComputableInPolyTime FeedbackPadding.pad encCNF encCNF := by
  have home : ComputableInPolyTime FeedbackPadding.home encNat encNat :=
    binary_mul' (const 32) id'
  let rerender := CNF.computableInPolyTime_relabel home
  exact listAppend' rerender (const FeedbackPadding.padding)

theorem raw_graph_poly (p : Padding.Gadget) :
    ComputableInPolyTime (rawGraph p) encGraph encCNF :=
  outer_pad_poly.comp ((compress_poly p).comp (pack_poly.comp assembled_graph_poly))

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.StableHard
