import ModThreeResidueBooleanHull

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Replay

open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting
  (columns)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet
  (triples)

set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

theorem packet_witness_family (pole : F) :
    WitnessFamily (positivePacket pole) pole
      (boundaryName pole 0) (boundaryName pole 1) (boundaryName pole 2) (packetWitness pole) := by
  intro p allowed
  exact packet_witness_exact allowed

private def firstChange (pole : F) : Option (Nat × Nat × F) :=
  (List.range (circuits pole).length).findSome? fun k =>
    let c := (circuits pole).getD k []
    let d := direction (packetWitness pole) c
    ((columns (triples (positivePacket pole))).find? (fun i => d i != 0)).map
      (fun i => (k,i,d i))

theorem packet_circuit_replay : ∀ pole : F,
    let c := (circuits pole).getD 0 []
    1 ∈ columns (triples (positivePacket pole)) ∧ c ∈ circuits pole ∧
      c.length = (if pole = 0 then 4 else 5) ∧
      direction (packetWitness pole) c 1 = 1 := by
  decide +kernel

#eval ([0,1,2] : List F).map firstChange

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Replay
