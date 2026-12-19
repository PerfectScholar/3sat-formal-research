import ResidualLinearPacketSyndromeWedgeClosure

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.Feedback.Replay

set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

def chain (n : Nat) : Query :=
  ([((0,1),true),((0,2),false)],(List.range n).map (fun i => (i % 2,i+2,i+3)))

theorem four_active_rounds :
    let q := chain 4
    (List.range 6).map (fun n => ((step^[n]) q).2.length) = [4,3,2,1,0,0] ∧
      (close q).1.length = 6 ∧ WedgeContraction.attempt q = none ∧ solve q = some true := by
  decide +kernel

def clash : Query :=
  let q := chain 4
  (q.1 ++ [((0,7),false)],q.2 ++ [(0,6,7)])

theorem delayed_conflict :
    WedgeContraction.attempt clash = none ∧ check (close clash).1 = false ∧ solve clash = some false := by
  decide +kernel

#eval ((List.range 6).map (fun n => ((step^[n]) (chain 4)).2.length),
  WedgeContraction.attempt (chain 4),solve (chain 4),solve clash)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.Feedback.Replay
