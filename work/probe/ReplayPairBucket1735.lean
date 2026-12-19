import ResidualScopeGuardStarTriangleFreePacketBucket
import ReplayPairPeel1734

namespace CanonicalResidual.ModThreeDense.PairMasks.Bucket.Replay

open Cslib.Logic.PL Cslib.Complexity
open CoordinateMasks (active coordinates)
open Signatures (trace)
open Peel.Replay (sharedCase)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Gadget)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

set_option maxHeartbeats 3750000
set_option maxRecDepth 24000

private def residual (f : CNF Nat) : System :=
  let q := Packet.board f
  let forms := coordinates q.width (trace q.width q.rows)
  Peel.trim q.width (Contract.reduce q.width forms (GuardImplicationTable.build (Contract.core forms)))

def islands : CNF Nat := sharedCase ++ sharedCase.relabel (· + 10)

def conflict : System :=
  [⟨[1,1,1],0⟩,⟨[1,0,0],2⟩,⟨[0,1,0],1⟩,⟨[0,0,1],1⟩]

theorem selected_scope :
    choose 6 (residual sharedCase) = some 2 ∧
    boundary 6 2 (Peel.owners (residual sharedCase) 2) = [4,5] := by decide +kernel

theorem selected_relation :
    compile 6 (residual sharedCase) 2 = some [[(4,false),(5,false)]] := by decide +kernel

theorem both_phases_used :
    let rs := Peel.owners (residual sharedCase) 2
    arm rs 2 false [(4,false),(5,true)] = true ∧ arm rs 2 true [(4,false),(5,true)] = false ∧
    arm rs 2 false [(4,true),(5,false)] = false ∧ arm rs 2 true [(4,true),(5,false)] = true := by
  decide +kernel

theorem shared_solved : Packet.Peel.vote sharedCase = none ∧ Packet.Bucket.vote sharedCase = some true := by
  decide +kernel

theorem projected_conflict : choose 3 conflict = some 0 ∧ resolve 3 conflict = some false := by
  decide +kernel

theorem islands_open : choose (Packet.board islands).width (residual islands) = none ∧
    Packet.Bucket.vote islands = none := by decide +kernel

theorem islands_satisfiable : islands.OneSatisfiable := by
  exact ⟨fun i => (i == 0) || (i == 3) || (i == 10) || (i == 13),by decide +kernel⟩

theorem raw_shared_solved (g : Gadget) (k cap : Nat) :
    Packet.Bucket.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack sharedCase))) = some true := by
  have well : PositiveOneInExactThreeSAT.syntaxCheck sharedCase = true := by decide +kernel
  obtain ⟨shape,positive⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mp well
  have rowsPositive : ∀ r ∈ sharedCase,Packet.positiveRow r = true :=
    List.all_eq_true.mp (show sharedCase.all Packet.positiveRow = true from positive)
  simp [Packet.Bucket.decide,Packet.Bucket.tryBucket_on_padded_pack g shape rowsPositive,shared_solved.2]

#eval (choose 6 (residual sharedCase), compile 6 (residual sharedCase) 2,
  Packet.Bucket.vote sharedCase, resolve 3 conflict, Packet.Bucket.vote islands)

end CanonicalResidual.ModThreeDense.PairMasks.Bucket.Replay
