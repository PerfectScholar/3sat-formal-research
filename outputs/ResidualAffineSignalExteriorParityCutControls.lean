import ResidualAffineSignalExteriorParityCutAdvance

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut.Controls

open Cslib Cslib.Logic.PL PhaseJoin
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scaffold)

set_option maxRecDepth 14500
set_option maxHeartbeats 8500000

private def equalWire (x v : Nat) : CNF Nat := [[(x,true),(v,false)],[(x,false),(v,true)]]

private def fiveBase : CNF Nat := [[(10,false),(12,false)],[(11,false),(12,false)]]
private def fourBase : CNF Nat := [(10,false),(11,false)] :: fiveBase

private def wired (base : CNF Nat) : State :=
  ([⟨[13,14,15,16],false⟩],equalWire 13 10 ++ equalWire 14 11 ++ equalWire 15 12 ++ [[(13,true),(16,true)]] ++ base)

private def size (s : State) : Nat × Nat × Nat := ((scaffold s).distinctVars.length,s.1.length,s.2.length)

theorem four_same_labels_suffice :
    (MixedSummary.advance 1 (wired fourBase)).map size = some (3,1,3) := by decide +kernel

theorem five_same_labels_stall :
    (MixedSummary.advance 1 (wired fiveBase)).isNone = true ∧
      MixedSummary.solve 1 1 (wired fiveBase) = none := by decide +kernel

theorem five_carries_one_label :
    size (wired fiveBase) = (7,1,9) ∧ (advance 1 (wired fiveBase)).map size = some (4,1,3) := by decide +kernel

theorem five_decided : solve 1 1 (wired fiveBase) = some true := by decide +kernel

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut.Controls
