import ResidualLinearPacketSyndromeWedgePairFusion

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion.Replay

set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

def paired (flip : Bool) : Query :=
  ([((0,3),false),((1,4),false),((2,5),flip)],[(0,1,2),(3,4,5)])

def allFour : Query :=
  ((paired true).1 ++
    [((0,6),false),((1,7),true),((2,8),false),((0,9),false),((1,10),true),((2,11),true)],
    (paired true).2 ++ [(6,7,8),(9,10,11)])

theorem compare_two_fixed_points :
    Feedback.step (paired false) = paired false ∧ Feedback.step (paired true) = paired true ∧
      learn (paired false) = [] ∧ learn (paired true) = [((0,1),true)] ∧
      solve (paired false) = none ∧ Feedback.solve (paired true) = none ∧ solve (paired true) = some true := by
  decide +kernel

theorem all_four_excluded :
    Feedback.step allFour = allFour ∧ check allFour.1 = true ∧
      check (learn allFour) = false ∧ Feedback.solve allFour = none ∧ solve allFour = some false := by
  decide +kernel

#eval (learn (paired false),learn (paired true),solve (paired true),learn allFour,solve allFour)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion.Replay
