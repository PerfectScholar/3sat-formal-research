import ResidualScopeGuardStarTriangleFreePacketPeel
import ReplayPairContract1733

namespace CanonicalResidual.ModThreeDense.PairMasks.Peel.Replay

open Cslib.Logic.PL Cslib.Complexity
open CoordinateMasks (active coordinates)
open Signatures (trace)
open Contract.Replay (escapeCase escape_satisfiable)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Gadget)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

private def rows (rs : List (Nat × Nat × Nat)) : CNF Nat :=
  rs.map fun (x,y,z) => [(x,true),(y,true),(z,true)]

def cascadeCase : CNF Nat := rows [(5,0,2),(3,4,1),(2,4,1)]
def sharedCase : CNF Nat := rows [(2,1,0),(0,4,5),(3,1,4)]

private def contracted (f : CNF Nat) : System :=
  let q := Packet.board f
  let forms := coordinates q.width (trace q.width q.rows)
  Contract.reduce q.width forms (GuardImplicationTable.build (Contract.core forms))

private def widths (rs : System) : List Nat := rs.map fun r => (active r.coeffs 0).length

theorem previous_escape_solved : Packet.Contract.vote escapeCase = none ∧
    Packet.Peel.vote escapeCase = some true := by decide +kernel

theorem cascade_discards_duplicates :
    ((contracted cascadeCase).filter matters).length = 3 ∧ (live (contracted cascadeCase)).length = 2 := by
  decide +kernel

theorem cascade_two_steps :
    let base := live (contracted cascadeCase)
    findPrivate 6 base = some 1 ∧ findPrivate 6 (step 6 base) = some 4 ∧
      trim 6 (contracted cascadeCase) = [] := by decide +kernel

theorem cascade_solved : Packet.Contract.vote cascadeCase = none ∧ Packet.Peel.vote cascadeCase = some true := by
  decide +kernel

theorem shared_fixed :
    widths (live (contracted sharedCase)) = [3,2,2] ∧
      findPrivate 6 (live (contracted sharedCase)) = none ∧
      trim 6 (contracted sharedCase) = live (contracted sharedCase) := by decide +kernel

theorem shared_open : Packet.Peel.vote sharedCase = none := by decide +kernel

theorem shared_satisfiable : sharedCase.OneSatisfiable := by
  exact ⟨fun i => (i == 0) || (i == 3),by decide +kernel⟩

private theorem raw_wins (g : Gadget) (k cap : Nat) {f : CNF Nat}
    (well : PositiveOneInExactThreeSAT.syntaxCheck f = true) (result : Packet.Peel.vote f = some true) :
    Packet.Peel.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack f))) = some true := by
  obtain ⟨shape,positive⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mp well
  have rowsPositive : ∀ r ∈ f,Packet.positiveRow r = true :=
    List.all_eq_true.mp (show f.all Packet.positiveRow = true from positive)
  simp [Packet.Peel.decide,Packet.Peel.tryPeel_on_padded_pack g shape rowsPositive,result]

theorem raw_results (g : Gadget) (k cap : Nat) :
    Packet.Peel.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack escapeCase))) = some true ∧
    Packet.Peel.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack cascadeCase))) = some true := by
  exact ⟨raw_wins g k cap (by decide +kernel) previous_escape_solved.2,
    raw_wins g k cap (by decide +kernel) cascade_solved.2⟩

#eval [escapeCase,cascadeCase,sharedCase].map fun f =>
  (Packet.Contract.vote f,Packet.Peel.vote f,widths (live (contracted f)),
    widths (trim (Packet.board f).width (contracted f)))

end CanonicalResidual.ModThreeDense.PairMasks.Peel.Replay
