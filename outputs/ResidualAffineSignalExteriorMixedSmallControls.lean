import ResidualAffineSignalExteriorMixed

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.Small.Controls

open Cslib Cslib.Logic.PL
open PhaseJoin
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (Phases)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (prepare replies positives)

set_option maxRecDepth 11500
set_option maxHeartbeats 5200000

private def names : List Nat := [10,11,12]
private def point (a b c : Bool) : Pins := [(10,a),(11,b),(12,c)]
private def allFalse : Pins := point false false false
private def singles : Phases := [point false false true,point false true false,point true false false]
private def extra : Pins := point true true false
private def four : Phases := allFalse :: singles
private def five : Phases := allFalse :: (singles ++ [extra])

private def fiveBase : CNF Nat := [[(10,false),(12,false)],[(11,false),(12,false)]]
private def fourBase : CNF Nat := [(10,false),(11,false)] :: fiveBase
private def body : State := ([⟨[10,11,12,13],false⟩], [[(10,true),(13,true)]])

theorem adjacent_exteriors :
    ProjectedPins.run (fourBase,4) names = some four ∧
      ProjectedPins.run (fiveBase,5) names = some five := by decide +kernel

theorem four_inspect_affine :
    (inspect 1 fourBase body names).map (fun q => (q.1.length,q.2.length)) = some (1,0) := by decide +kernel

theorem five_all_answered :
    let answered := replies 1 (prepare body names) five
    answered.all (fun r => r.2.isSome) = true ∧ positives answered = singles ++ [extra] := by decide +kernel

theorem five_summary_missing : summarize (names,five,singles ++ [extra]) = none := by decide +kernel

theorem five_no_summary :
    ¬ ∃ g : State, Scoped g names ∧ ∀ p ∈ five, Admits g p ↔ p ∈ singles ++ [extra] := by
  have included : singles ++ [extra] ⊆ five := fun _ used => List.mem_cons_of_mem _ used
  intro existsSummary
  have found := (summarize_iff included).mpr existsSummary
  simp [five_summary_missing] at found

theorem fifth_phase_is_a_representation_failure : fromPhases 1 (body,names,five) = none := by
  obtain ⟨all,accepted⟩ := five_all_answered
  rw [fromPhases,ite_eq_left all,accepted,five_summary_missing]

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.Small.Controls
