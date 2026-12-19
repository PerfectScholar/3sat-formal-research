import ResidualScopeGuardStarTriangleFreePacketContract

namespace CanonicalResidual.ModThreeDense.PairMasks.Contract.Replay

open Cslib.Logic.PL Cslib.Complexity
open CoordinateMasks (active coordinates)
open Signatures (trace)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Gadget)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

set_option maxHeartbeats 3900000
set_option maxRecDepth 28000

private def rows (rs : List (Nat × Nat × Nat)) : CNF Nat :=
  rs.map fun (x,y,z) => [(x,true),(y,true),(z,true)]

def fixedCase : CNF Nat := rows [(3,2,0),(6,0,5),(3,6,5),(2,4,1)]
def aliasCase : CNF Nat := rows [(5,0,6),(1,4,2),(0,3,2),(3,5,6)]
def escapeCase : CNF Nat := rows [(3,4,1),(1,2,0)]
def conflictCase : CNF Nat := rows [(8,5,4),(4,1,8),(4,3,6),(1,0,5),(0,7,2),(5,1,7)]

private def forms (f : CNF Nat) : System :=
  let q := Packet.board f
  coordinates q.width (trace q.width q.rows)

private def oracle (f : CNF Nat) : GuardImplicationTable.Oracle :=
  GuardImplicationTable.build (core (forms f))

private def after (f : CNF Nat) : System := reduce (Packet.board f).width (forms f) (oracle f)

private def widths (rs : System) : List Nat := rs.map (fun r => (active r.coeffs 0).length)

theorem fixed_widths : widths (forms fixedCase) = [2,2,3,1,2,1,1] ∧
    widths (after fixedCase) = [0,0,1,1,0,0,0] := by decide +kernel

theorem alias_widths : widths (forms aliasCase) = [3,1,2,2,2,1,1] ∧
    widths (after aliasCase) = [1,1,0,0,0,1,1] := by decide +kernel

theorem alias_link :
    Backbone.lookup (Backbone.entries (oracle aliasCase,List.range 7),6) = (none,(5,false)) := by
  decide +kernel

theorem fixed_coordinates :
    (Backbone.lookup (Backbone.entries (oracle fixedCase,List.range 7),5)).1 = some false ∧
    (Backbone.lookup (Backbone.entries (oracle fixedCase,List.range 7),6)).1 = some false := by
  decide +kernel

theorem escape_widths :
    widths (forms escapeCase) = [3,1,2,1,1] ∧ widths (after escapeCase) = [3,1,2,1,1] := by
  decide +kernel

theorem fixed_result : Packet.Pairs.vote fixedCase = none ∧
    Packet.Contract.vote fixedCase = some true := by decide +kernel

theorem alias_result : Packet.Pairs.vote aliasCase = none ∧
    Packet.Contract.vote aliasCase = some true := by decide +kernel

theorem conflict_result : ModThreeDense.decide (Packet.board conflictCase) = true ∧
    Packet.Pairs.vote conflictCase = none ∧ (oracle conflictCase).1 = true ∧
    Packet.Contract.vote conflictCase = some false := by decide +kernel

theorem escape_result : Packet.Contract.vote escapeCase = none := by decide +kernel

theorem escape_satisfiable : escapeCase.OneSatisfiable := by
  exact ⟨fun i => i == 1,by decide +kernel⟩

private theorem raw_wins (g : Gadget) (k cap : Nat) {f : CNF Nat} {b : Bool}
    (well : PositiveOneInExactThreeSAT.syntaxCheck f = true) (win : Packet.Contract.vote f = some b) :
    Packet.Contract.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack f))) = some b := by
  obtain ⟨shape,positive⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mp well
  have rowsPositive : ∀ r ∈ f,Packet.positiveRow r = true :=
    List.all_eq_true.mp (show f.all Packet.positiveRow = true from positive)
  simp [Packet.Contract.decide,Packet.Contract.tryContract_on_padded_pack g shape rowsPositive,win]

theorem raw_results (g : Gadget) (k cap : Nat) :
    Packet.Contract.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack fixedCase))) = some true ∧
    Packet.Contract.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack aliasCase))) = some true ∧
    Packet.Contract.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack conflictCase))) = some false := by
  exact ⟨raw_wins g k cap (by decide +kernel) fixed_result.2,
    raw_wins g k cap (by decide +kernel) alias_result.2,
    raw_wins g k cap (by decide +kernel) conflict_result.2.2.2⟩

#eval [fixedCase,aliasCase,conflictCase,escapeCase].map fun f =>
  (Packet.Pairs.vote f,Packet.Contract.vote f,widths (forms f),widths (after f))

end CanonicalResidual.ModThreeDense.PairMasks.Contract.Replay
