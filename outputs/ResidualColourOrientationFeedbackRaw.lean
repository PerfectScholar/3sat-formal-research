import ResidualColourOrientationFeedbackNative

namespace CanonicalResidual.ColourApexFold.OrientationFeedback.RawControls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 12500000
set_option maxRecDepth 16000

def opposed : CNF Nat := [[(0,true)],[(0,false)]]
def compatible : CNF Nat := [[(0,true)],[(0,true)]]

theorem opposed_square_only_survives : SquareParity.rejects (compile opposed) = false := by
  decide +kernel

theorem opposed_original_graph_missing : readGraph (Raw.decode opposed) = none := by
  apply beq_iff_eq.mp
  decide +kernel

theorem opposed_translated_rejected : translated opposed = some false := by
  apply beq_iff_eq.mp
  decide +kernel

theorem opposed_raw_rejected (rank cap held width : Nat) :
    solveCNF rank cap held width opposed = some false := by
  simp only [solveCNF,direct,opposed_original_graph_missing,Option.orElse_none,
    opposed_translated_rejected,Option.orElse_some]

theorem compatible_sat : compatible.Satisfiable := by
  refine ⟨fun _ => true,?_⟩
  decide +kernel

theorem compatible_compiled_survives : translated compatible = none := by
  unfold translated
  split
  · rename_i bad
    exact (rejects_sound bad ((compile_exact _).mpr compatible_sat)).elim
  · rfl

end CanonicalResidual.ColourApexFold.OrientationFeedback.RawControls
