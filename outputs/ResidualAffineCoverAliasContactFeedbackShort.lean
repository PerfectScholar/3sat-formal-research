import ResidualAffineCoverAliasContactFeedback

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

set_option maxRecDepth 9000
set_option maxHeartbeats 1050000

private theorem row_size {t : Backbone.Table} {parent r : Clause Nat}
    (written : Backbone.row (t,parent) = some r) : r.length ≤ parent.length := by
  let views := parent.map fun l => Backbone.view (t,l)
  change Backbone.residual views = some r at written
  unfold Backbone.residual at written
  split at written
  · contradiction
  · obtain rfl := Option.some.inj written
    exact (List.dedup_sublist _).length_le.trans
      (by simpa only [List.length_map,views] using List.length_filter_le _ views)

private theorem short_image_subset (f : CNF Nat) :
    Backbone.rewrite (table f,SourceTorso.binaryRows f) ⊆ SourceTorso.binaryRows (quotient f) := by
  intro r printed
  obtain ⟨seen,clean⟩ := List.mem_filter.mp printed
  obtain ⟨parent,short,written⟩ := List.mem_filterMap.mp seen
  obtain ⟨source,small⟩ := SourceTorso.mem_binary.mp short
  exact SourceTorso.mem_binary.mpr
    ⟨List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨parent,source,written⟩,clean⟩,
      (row_size written).trans small⟩

theorem binary_unsat_after_quotient {f : CNF Nat}
    (bad : ¬ (SourceTorso.binaryRows f).Satisfiable) :
    ¬ (SourceTorso.binaryRows (quotient f)).Satisfiable := by
  rintro ⟨a,model⟩
  have image : (Backbone.rewrite (table f,SourceTorso.binaryRows f)).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (short_image_subset f hr)
  exact bad ⟨Backbone.restore (table f) a,(Backbone.rewrite_exact _ _ _).symm.trans image⟩

theorem trial_of_binary_unsat {q : Query} (bad : ¬ (SourceTorso.binaryRows (q.1.restrictList q.2)).Satisfiable) :
    trial q = true := by
  have persists (n : Nat) : ¬ (SourceTorso.binaryRows (quotient^[n] (q.1.restrictList q.2))).Satisfiable := by
    induction n with
    | zero => exact bad
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact binary_unsat_after_quotient ih
  have closed : ¬ (SourceTorso.binaryRows (LinearFuel.close (q.1.restrictList q.2))).Satisfiable := by
    rw [LinearFuel.close,(rounds (q.1.restrictList q.2) _).2]
    exact persists _
  have notTrue : TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close (q.1.restrictList q.2))) ≠ true :=
    fun yes => closed ((TwoSAT.solve_eq_true_iff _).mp yes).2
  simp [trial,Bool.eq_false_iff.mpr notTrue]

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback
