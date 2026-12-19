import ResidualWideRelativeComponentsNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNetworkCoverage

namespace CanonicalResidual.WideRelativeCompletion.Components.SourceControl

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank

def gadget (o : Nat) : AffineAbsorption.State :=
  ([⟨[o,o+4,o+5],true⟩,⟨[o+1,o+2,o+4,o+5,o+6],false⟩],
  [[(o+4,false),(o+1,true)],[(o+5,false),(o+2,true)],
   [(o,false),(o+1,false)],[(o,false),(o+2,false)],
   [(o,true),(o+3,true)],[(o+1,true),(o+3,true)],[(o+2,true),(o+3,true)]])

def raw : AffineAbsorption.State := ((gadget 0).1 ++ (gadget 10).1,(gadget 0).2 ++ (gadget 10).2)

set_option maxHeartbeats 2100000

theorem raw_layout_counts :
    ((LocalRank.layout raw).1.map fun b =>
      (b.length,(boundary (LocalRank.layout raw).2.distinctVars b).length)) = [(6,3),(6,3)] := by
  decide +kernel

theorem raw_collects : ∃ batch, Entry.Exterior.collect 2 16 raw = some batch := by
  have thin : ProjectedPins.Binary raw.2 := by
    have h : raw.2.all (fun c => Decidable.decide (c.length ≤ 2)) = true := by decide +kernel
    exact fun _ used => of_decide_eq_true (List.all_eq_true.mp h _ used)
  apply LocalRank.Tables.collect_complete (w := 3) thin (by decide)
  · have h : (LocalRank.layout raw).1.all (fun b => Decidable.decide ((LocalRank.piece raw b).1.length ≤ 2)) = true := by
      decide +kernel
    exact fun _ used => of_decide_eq_true (List.all_eq_true.mp h _ used)
  · have h : (LocalRank.layout raw).1.all (fun b =>
          Decidable.decide ((boundary (LocalRank.layout raw).2.distinctVars b).length ≤ 3)) = true := by
      decide +kernel
    exact fun _ used => of_decide_eq_true (List.all_eq_true.mp h _ used)

end CanonicalResidual.WideRelativeCompletion.Components.SourceControl
