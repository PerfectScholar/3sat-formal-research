import ResidualSignedStarOmission

namespace CanonicalResidual.SeedAutarky.OmissionGraph

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups (pinOK)

set_option maxHeartbeats 900000

def mirrored (flip : Bool) : CNF Nat :=
  [[(0,false),(1,true),(2,true)],[(0,false),(1,flip),(2,false)],
    [(0,true),(1,true),(2,false)],[(0,true),(1,false),(2,true)]]

theorem mirrored_same_support :
    (mirrored false).map (List.map Prod.fst) = (mirrored true).map (List.map Prod.fst) := rfl

theorem consensus_unstarted : Consensus.step (mirrored false) = mirrored false := by
  let g := setup (mirrored false)
  have initial : Consensus.grow g (Consensus.rounds g 0) = Consensus.rounds g 0 := by decide +kernel
  have ends := Consensus.close_of_fixed (Nat.zero_le _) initial
  unfold Consensus.step Consensus.domain Consensus.table
  rw [show Consensus.close (setup (mirrored false)) = Consensus.rounds g 0 from ends]
  decide +kernel

theorem mirrored_omission :
    allows (starReport (mirrored false) (0,true)) [] = true ∧
    allows (starReport (mirrored false) (0,true)) [1] = false ∧
    allows (starReport (mirrored false) (0,true)) [2] = false ∧
    allows (starReport (mirrored true) (0,true)) [1] = false ∧
    allows (starReport (mirrored true) (0,true)) [2] = true := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem mirrored_no_signed_choice :
    let o := build (star (mirrored false) (0,true))
    pinOK (o,[(1,false)]) = true ∧ pinOK (o,[(1,true)]) = true ∧
    pinOK (o,[(2,false)]) = true ∧ pinOK (o,[(2,true)]) = true := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

def mediated (flip : Bool) : CNF Nat :=
  [[(0,true),(2,true)],[(1,true),(3,true)],[(2,false),(3,flip)]]

theorem mediated_same_support :
    (mediated false).map (List.map Prod.fst) = (mediated true).map (List.map Prod.fst) := rfl

theorem pair_obstruction :
    uncovered (mediated false) [0,1] = false ∧
      allows (summarize (mediated false)) [0] = true ∧
      allows (summarize (mediated false)) [1] = true ∧
      allows (summarize (mediated false)) [0,1] = false ∧
      allows (summarize (mediated true)) [0,1] = true := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

end CanonicalResidual.SeedAutarky.OmissionGraph
