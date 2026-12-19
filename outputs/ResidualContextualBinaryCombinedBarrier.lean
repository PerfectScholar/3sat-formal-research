import ResidualContextualBinaryPacking

namespace CanonicalResidual.ContextualBinaryPivot.Padding

open Cslib.Logic.PL Cslib.Complexity DistinctSupports Turing.MultiTapeTM
open GuardSupport (prepare prepareThree alternatives)

private theorem prepared_for_width {f : CNF Nat} (shape : DistinctThree f) : prepareThree f = prepare f := by
  have checks : f.all (fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true ((shape.1 r hr).1.le))
  simp [prepareThree,checks]

private theorem no_empty_clause {f : CNF Nat} (shape : DistinctThree f) : [] ∉ (prepare f).1 := by
  intro yes
  rcases List.mem_append.mp yes with anchor | raw
  · obtain ⟨v,_,eq⟩ := List.mem_map.mp anchor
    simp [alternatives] at eq
  · have len := (shape.1 [] raw).1
    simp at len

private theorem no_fold {f : CNF Nat} (shape : DistinctThree f) :
    GuardSupport.Folding.chooseDirect (prepare f).1 = none := by
  have refuses := GuardSupport.SourceProjection.distinct_no_projection shape
  cases result : GuardSupport.Folding.chooseDirect (prepare f).1 with
  | none => rfl
  | some _ => simp [GuardSupport.SourceProjection.choose,result] at refuses

theorem earlier_probes_stop {f : CNF Nat} (shape : DistinctThree f) (nonempty : f ≠ [])
    (noBatch : GuardSupport.Packing.choose (prepare f).1 = none) :
    GuardSupport.Packing.probeThree f = none ∧ GuardSupport.Folding.probeThree f = none := by
  have packed : (prepare f).1 ≠ [] := by
    change f.distinctVars.map alternatives ++ f ≠ []
    simp [nonempty]
  have noEmpty := no_empty_clause shape
  have emptyTest : (prepare f).1.isEmpty = false := by
    cases h : (prepare f).1 with
    | nil => exact (packed h).elim
    | cons => rfl
  have stayP : GuardSupport.Packing.advance (GuardSupport.Packing.start (prepare f).1) =
      GuardSupport.Packing.start (prepare f).1 := by
    simp [GuardSupport.Packing.advance,GuardSupport.Packing.start,noBatch]
  have noPair : GuardSupport.Packing.probeThree f = none := by
    rw [GuardSupport.Packing.probeThree,prepared_for_width shape,GuardSupport.Packing.solve,
      GuardSupport.Packing.reduce,GuardSupport.Packing.rounds,Function.iterate_fixed stayP]
    simp [GuardSupport.Packing.answer,GuardSupport.Packing.start,noEmpty,emptyTest]
  have stayF : GuardSupport.Folding.advance (GuardSupport.Folding.start (prepare f).1) =
      GuardSupport.Folding.start (prepare f).1 := by
    simp [GuardSupport.Folding.advance,GuardSupport.Folding.start,GuardSupport.Folding.pickStep,no_fold shape,noBatch]
  refine ⟨noPair,?_⟩
  rw [GuardSupport.Folding.probeThree,noPair,prepared_for_width shape,GuardSupport.Folding.solve,
    GuardSupport.Folding.reduce,GuardSupport.Folding.rounds,Function.iterate_fixed stayF]
  simp [GuardSupport.Folding.answer,GuardSupport.Folding.start,noEmpty,packed]

theorem combined_stops {f : CNF Nat} (hard : HardResidual f)
    (noBatch : GuardSupport.Packing.choose (prepare f).1 = none) : probeThree f = none := by
  obtain ⟨_,noFold⟩ := earlier_probes_stop hard.1 hard.2.1 noBatch
  obtain ⟨fresh,source⟩ := residual_unknown hard
  simp [probeThree,GuardSupport.SourceProjection.probeThree,noFold,source,fresh]

theorem reduce_combined_stops (f : CNF Nat) : probeThree (reduce f) = none :=
  combined_stops (reduce_image f) (packing_stops (SupportBlindReduction.reduceThreeSAT_shape f))

def UnresolvedSAT : Set (CNF Nat) := {f | probeThree f = none ∧ f ∈ ThreeSAT}

theorem unresolvedSAT_hard : NPHard encCNF UnresolvedSAT := by
  apply ThreeSAT_npHard.trans ⟨reduce,reduce_poly,?_⟩
  intro f
  have width : ∀ r ∈ reduce f, r.length ≤ 3 := fun r hr => ((reduce_distinct f).1 r hr).1.le
  change f ∈ ThreeSAT ↔ probeThree (reduce f) = none ∧
    (∀ r ∈ reduce f, r.length ≤ 3) ∧ (reduce f).Satisfiable
  rw [and_iff_right (reduce_combined_stops f),and_iff_right width]
  exact reduce_exact f

theorem P_eq_NP_of_unresolved_decider (solve : CNF Nat → Bool)
    (poly : ComputableInPolyTime solve encCNF encBool)
    (correct : ∀ f, (∀ r ∈ f, r.length ≤ 3) →
      probeThree f = none → (solve f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solve ∘ reduce) (poly.comp reduce_poly)
    (fun f => (correct (reduce f) (fun r hr => ((reduce_distinct f).1 r hr).1.le)
      (reduce_combined_stops f)).trans (reduce_exact f).symm) enc

end CanonicalResidual.ContextualBinaryPivot.Padding

#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.reduce_combined_stops
#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.unresolvedSAT_hard
#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.P_eq_NP_of_unresolved_decider
