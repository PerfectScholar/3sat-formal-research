import ResidualScopeGuardStarTriangleFreePacketMasksNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

/-- In the field the rows imply b=d=e and a=b+1. -/
def shift (a b d e : Nat) : CNF Nat :=
  [[(a,true),(b,true),(d,true)],[(a,true),(b,true),(e,true)],[(a,true),(d,true),(e,true)]]

def satCase : CNF Nat := shift 0 1 3 4
def unsatCase : CNF Nat := shift 0 1 3 4 ++ shift 1 2 5 6
def openCase : CNF Nat := [[(0,true),(1,true),(2,true)]]

theorem sat_mask : vote satCase = some true := by decide +kernel

theorem unsat_affine_feasible : Periods.Counting.compatible (triples unsatCase) = true := by decide +kernel

theorem unsat_mask : vote unsatCase = some false := by decide +kernel

theorem multi_coordinate_open : vote openCase = none := by decide +kernel

theorem wire_check_detects_tampering : read (bare (pack satCase) |>.dropLast) = none := by decide +kernel

private theorem sat_shape : satCase.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem unsat_shape : unsatCase.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem sat_positive : ∀ r ∈ satCase,positiveRow r = true :=
  List.all_eq_true.mp (by decide +kernel)

private theorem unsat_positive : ∀ r ∈ unsatCase,positiveRow r = true :=
  List.all_eq_true.mp (by decide +kernel)

theorem raw_two_results (g : Padding.Gadget) (k cap : Nat) :
    Packet.decide g k cap (FeedbackPadding.pad (compress g (pack satCase))) = some true ∧
      Packet.decide g k cap (FeedbackPadding.pad (compress g (pack unsatCase))) = some false := by
  constructor
  · simp [Packet.decide,tryMasks_on_padded_pack g sat_shape sat_positive,sat_mask]
  · simp [Packet.decide,tryMasks_on_padded_pack g unsat_shape unsat_positive,unsat_mask]

#eval (vote satCase,Periods.Counting.compatible (triples unsatCase),vote unsatCase,vote openCase)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet.Replay

