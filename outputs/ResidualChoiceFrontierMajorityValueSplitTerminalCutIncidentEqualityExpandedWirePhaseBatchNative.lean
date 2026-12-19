import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWirePhaseBatch
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.PhaseBatch

open SignedSharing (encForm)
open Ports (Ends)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev Q := encPair encForm E
private abbrev P := encPair Q E
private abbrev G := encList E

theorem orderedPairs_poly : ComputableInPolyTime orderedPairs Q G :=
  (filter (binary_lt' (fst N N) (snd N N))).comp Ports.BoundedFree.portPairs_poly

theorem blockedAt_poly (limit : Nat) :
    ComputableInPolyTime (fun p : Query × Ends => blockedAt limit p.1 p.2) P encBool :=
  Ports.BoundedPhase.blocked_poly.comp ((Ports.BoundedPhase.assess_poly limit).comp
    (id'.prod Ports.Bundle.withinPins_poly))

theorem edges_poly (limit : Nat) : ComputableInPolyTime (edges limit) Q G :=
  filterWithInput (test := blockedAt limit) orderedPairs_poly (blockedAt_poly limit)

set_option maxHeartbeats 650000 in
theorem contract_poly (limit : Nat) : ComputableInPolyTime (contract limit) Q Q := by
  have packed : ComputableInPolyTime (fun q : Query => (q,Batch.aliases (edges limit q))) Q (encPair Q G) :=
    id'.prod (Batch.aliases_poly.comp (edges_poly limit))
  exact (Batch.renameQuery_poly.comp packed).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.PhaseBatch
