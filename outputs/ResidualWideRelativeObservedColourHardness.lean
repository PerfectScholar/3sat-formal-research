import ResidualWideRelativeObservedColourClosure

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open ColourApexFold (Graph adjacent Proper Colourable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open RelativePositiveBoundary.Barrier.ReadyImage (mutex mutexRow)

set_option maxHeartbeats 1900000

private theorem state_models {g : Graph} (good : Frame g) :
    PhaseJoin.AffineClauseVolume.Satisfiable (state g) ↔ Colourable g 3 :=
  scoped_state_models good.edges_scoped

theorem observed_model_exact {g : Graph} (good : Frame g) {batch : Entry.Exterior.Batch}
    (hit : LocalRank.Tables.collect 1 8 (state g) = some batch) :
    (∃ a,Entry.Exterior.Model batch a) ↔ Colourable g 3 :=
  (LocalRank.Tables.collect_spec hit).2.trans (state_models good)

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
