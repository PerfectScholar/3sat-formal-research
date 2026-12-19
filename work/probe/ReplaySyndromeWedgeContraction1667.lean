import ResidualLinearPacketSyndromeWedgeContraction
import ReplaySyndromePartialCut1666

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.Replay

def square : List Wedge := [(0,2,3),(1,2,3),(0,1,4),(2,3,4)]

def even : Query := (PartialCut.Replay.left ++ PartialCut.Replay.evenRight,square)
def odd : Query := (PartialCut.Replay.left ++ PartialCut.Replay.oddRight,square)

def conflict : Query :=
  ([((0,1),false),((3,4),false),((0,3),true)],[(0,1,2),(3,4,2),(10,11,12)])

theorem square_contracts : attempt ([],square) = none ∧
    openRows (signatures even) = [] ∧ attempt even = some true ∧ attempt odd = some false := by
  decide +kernel

theorem affine_conflict_before_remaining_search :
    check conflict.1 = true ∧ (openRows (signatures conflict)).length = 1 ∧
      check (forced (signatures conflict)) = false ∧ attempt conflict = some false := by
  decide +kernel

#eval ((openRows (signatures even)).length,attempt even,attempt odd,
  (openRows (signatures conflict)).length,attempt conflict)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.Replay
