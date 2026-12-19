import ResidualLinearPacketSyndromeWedgeJointClosure

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion.Joint.Replay

set_option maxHeartbeats 2000000
set_option maxRecDepth 12500

def twoRounds : Query :=
  ([((0,10),false),((1,11),false),((2,12),true),
    ((0,20),false),((2,21),false),((3,22),false),
    ((1,30),false),((2,31),false),((3,32),false)],
    [(0,1,2),(10,11,12),(20,21,22),(30,31,32)])

theorem a_new_pair_after_merging :
    let start := Feedback.close twoRounds
    Feedback.step start = start ∧ start.2.length = 4 ∧
      select start = some ((0,1),true) ∧ (advance start).2.length = 2 ∧
      select (advance start) = some ((2,3),true) ∧
      (advance (advance start)).2.length = 0 ∧
      PairFusion.solve twoRounds = none ∧ solve twoRounds = some true := by
  decide +kernel

#eval
  let q := Feedback.close twoRounds
  let rounds := [q,advance q,advance (advance q)]
  (rounds.map (fun s => (s.2.length,select s)),PairFusion.solve twoRounds,solve twoRounds)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion.Joint.Replay
