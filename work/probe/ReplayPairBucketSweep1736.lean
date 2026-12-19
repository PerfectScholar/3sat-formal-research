import ResidualScopeGuardStarTriangleFreePacketBucketSweep
import ReplayPairBucket1735

namespace CanonicalResidual.ModThreeDense.PairMasks.Bucket.Sweep.Replay

open Cslib.Logic.PL Cslib.Complexity
open CoordinateMasks (active coordinates)
open Signatures (trace)
open Bucket.Replay (islands conflict)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Gadget)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

set_option maxHeartbeats 4500000
set_option maxRecDepth 28000

private def residual (f : CNF Nat) : System :=
  let q := Packet.board f
  let forms := coordinates q.width (trace q.width q.rows)
  Peel.trim q.width (Contract.reduce q.width forms (GuardImplicationTable.build (Contract.core forms)))

private def widths (rs : System) : List Nat := rs.map fun r => (active r.coeffs 0).length

def coreCase : CNF Nat :=
  [[(5,true),(6,true),(4,true)],[(5,true),(0,true),(1,true)],[(6,true),(3,true),(2,true)]]

theorem islands_residual :
    widths (residual islands) = [3,2,2,3,2,2] ∧
      choose 12 (residual islands) = some 2 ∧ run 12 (residual islands) = [] := by decide +kernel

theorem islands_solved : Packet.Bucket.vote islands = none ∧ Packet.Sweep.vote islands = some true := by
  decide +kernel

theorem new_constraint_used :
    let new := row 3 [(1,false),(2,false)]
    choose 3 conflict = some 0 ∧ new ∈ image 3 conflict 0 ∧
      choose 3 (step 3 conflict) = some 1 ∧ new ∈ Peel.owners (step 3 conflict) 1 := by
  decide +kernel

theorem chained_conflict :
    run 3 conflict = [⟨[0,0,0],1⟩] ∧ PairMasks.verdict (run 3 conflict) = some false := by
  decide +kernel

theorem wider_core_stops :
    widths (residual coreCase) = [4,2,2] ∧
      [(2 : Nat),3,5,6].all (fun i => (boundary 7 i (Peel.owners (residual coreCase) i)).length == 3) = true ∧
      choose 7 (residual coreCase) = none ∧ Packet.Sweep.vote coreCase = none := by decide +kernel

theorem wider_core_satisfiable : coreCase.OneSatisfiable := by
  exact ⟨fun i => (i == 5) || (i == 2),by decide +kernel⟩

theorem raw_islands_solved (g : Gadget) (k cap : Nat) :
    Packet.Sweep.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack islands))) = some true := by
  have well : PositiveOneInExactThreeSAT.syntaxCheck islands = true := by decide +kernel
  obtain ⟨shape,positive⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mp well
  have rowsPositive : ∀ r ∈ islands,Packet.positiveRow r = true :=
    List.all_eq_true.mp (show islands.all Packet.positiveRow = true from positive)
  simp [Packet.Sweep.decide,Packet.Sweep.trySweep_on_padded_pack g shape rowsPositive,islands_solved.2]

#eval (widths (residual islands),widths (run 12 (residual islands)),
  Packet.Sweep.vote islands,PairMasks.verdict (run 3 conflict),widths (residual coreCase),
  Packet.Sweep.vote coreCase)

end CanonicalResidual.ModThreeDense.PairMasks.Bucket.Sweep.Replay
