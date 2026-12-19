import ResidualProbeSharedSeedPairDoubleCoverBranchNative
import ResidualProbeSharedSeedPairCoverComponentBandBankClosure

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch

open Pivot (drop neighbors)

private def triangle : Edges := [(0,1),(0,2),(1,2)]
private def cliqueFour : Edges := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

theorem triangle_margin_sharp : Tie.pick triangle = none ∧
    marginCheck triangle 1 = true ∧ marginCheck triangle 2 = false ∧
    paidRelaxation triangle (neighbors triangle 0) = relaxation triangle+1 := by
  have one : marginCheck triangle 1 = true := by decide +kernel
  have fixed := (checked_one_iff_fixed triangle).mp one
  refine ⟨fixed,one,by decide +kernel,?_⟩
  rw [relaxation_at_fixed fixed]
  decide +kernel

theorem two_margin_can_disappear : Tie.pick cliqueFour = none ∧
    marginCheck cliqueFour 2 = true ∧ marginCheck cliqueFour 3 = false ∧
    paidRelaxation cliqueFour (neighbors cliqueFour 0) = relaxation cliqueFour+2 ∧
    marginCheck (drop cliqueFour [0]) 2 = false := by
  have fixed := (checked_one_iff_fixed cliqueFour).mp (by decide +kernel)
  refine ⟨fixed,by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  rw [relaxation_at_fixed fixed]
  decide +kernel

private def bowTie : Edges := [(0,1),(0,2),(0,3),(0,4),(1,4),(2,3)]

theorem pivot_margins_can_differ : Tie.pick bowTie = none ∧
    marginCheck bowTie 2 = false ∧
    paidRelaxation bowTie (neighbors bowTie 0) = relaxation bowTie+3 ∧
    paidRelaxation bowTie (neighbors bowTie 1) = relaxation bowTie+1 := by
  have fixed := (checked_one_iff_fixed bowTie).mp (by decide +kernel)
  refine ⟨fixed,by decide +kernel,?_,?_⟩ <;> rw [relaxation_at_fixed fixed] <;> decide +kernel

theorem chooses_stronger_local_branch : choosePivot bowTie 3 = some 0 ∧
    choosePivot bowTie 4 = none ∧
    slack (drop bowTie (neighbors bowTie 0),4-(neighbors bowTie 0).length)+3 ≤ slack (bowTie,4) := by
  have chosen : choosePivot bowTie 3 = some 0 := by decide +kernel
  have fixed := pivot_margins_can_differ.1
  exact ⟨chosen,by decide +kernel,chosen_omission_decreases fixed chosen (by decide +kernel) (by decide +kernel)⟩

theorem hard_padding_has_linear_slack {g : Edges} (safe : Tie.FixedPoint.Loopless g) (k : Nat) :
    slack (Tie.FixedPoint.shifted (g,k)) = (vertices g).toFinset.card+2*k := by
  let padded := Tie.FixedPoint.pad g
  have stopped := Tie.FixedPoint.pad_fixed safe
  have noPin := FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition.no_pin_at_global_fixed_point stopped
  have count : (vertices padded).toFinset.card = (vertices padded).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  change 2*(4*(vertices g).toFinset.card+k)-relaxation padded = _
  rw [relaxation_at_fixed noPin,← count,Tie.FixedPoint.Coverage.padded_order]
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch
