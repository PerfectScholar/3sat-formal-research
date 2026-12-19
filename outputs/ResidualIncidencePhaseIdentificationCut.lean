import ResidualIncidencePhaseIdentificationClosure

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase (Hits leaf_decides_iff)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1550000

theorem identify_keeps_cut {f : Rows} {x y : Nat} {b : Bool} {v : Nat} (hit : Hits f v) :
    Hits (identify f x y b) ((substitution x y b v).1) := by
  intro r hr long
  obtain ⟨source,used,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  have substantial : 2 < source.length := by simpa only [List.length_map] using long
  obtain ⟨l,inRow,same⟩ := List.mem_map.mp (hit source used substantial)
  exact List.mem_map.mpr ⟨SignedPropagationSubstitution.rename (substitution x y b) l,
    List.mem_map_of_mem inRow,by simp only [SignedPropagationSubstitution.rename,same]⟩

private theorem step_keeps_cut {f : Rows} (hit : ∃ p, Hits f p) : ∃ p, Hits (step f) p := by
  cases again : next f with
  | none => simpa only [step,again,Option.getD_none] using hit
  | some g =>
    have found := List.findSome?_eq_some_iff.mp again
    obtain ⟨_,⟨x,y⟩,_,_,used,_⟩ := found
    obtain ⟨b,eq,_⟩ := offer_spec used
    have bound : ∃ p, Hits g p := by
      obtain ⟨v,cut⟩ := hit
      rw [eq]
      exact ⟨_,identify_keeps_cut cut⟩
    simpa only [step,again,Option.getD_some] using bound

theorem iterate_keeps_cut (k : Nat) {f : Rows} (hit : ∃ p, Hits f p) : ∃ p, Hits (step^[k] f) p := by
  induction k generalizing f with
  | zero => exact hit
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (step_keeps_cut hit)

theorem solve_decides_after_first_cut {f g : Rows} (first : next f = some g)
    (thin : ∀ r ∈ f,r.length ≤ 3) (hit : ∃ v, Hits g v) :
    (solve f).isSome = true := by
  have coupled : ∃ p, Hits (close f) p := by
    cases size : (pivots f).length with
    | zero =>
      have no : pivots f = [] := List.length_eq_zero_iff.mp size
      have empty : next f = none := by simp [next,CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.pairs,no]
      rw [empty] at first
      cases first
    | succ k =>
      unfold close
      rw [size,Function.iterate_succ_apply,step,first,Option.getD_some]
      exact iterate_keeps_cut _ hit
  have conforms := (iterate_invariants (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.pivots f).length f).2.2.2
  have bound : CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow (close f) = true := by
    rcases conforms with same | yes
    · change close f = f at same
      rw [same]; exact (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow_exact f).mpr thin
    · exact yes
  have leaf : (cutLeaf (close f)).isSome = true :=
    (leaf_decides_iff ((CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow_exact _).mp bound)).mpr coupled
  unfold solve
  cases old : WidthDescent.solve f with
  | some b => rfl
  | none =>
    rw [ite_eq_left ((CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow_exact f).mpr thin)]
    unfold finish
    cases WidthDescent.solve (close f)
    · exact leaf
    · rfl

#print axioms identify_keeps_cut
#print axioms iterate_keeps_cut
#print axioms solve_decides_after_first_cut

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification
