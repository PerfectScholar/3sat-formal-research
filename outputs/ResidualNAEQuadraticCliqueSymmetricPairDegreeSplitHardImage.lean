import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitObstruction
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitControls
import ResidualNAEQuadraticTwoSumForestAutoEntry
import ResidualNAEQuadraticTwoSumSparseEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)
open ClassCounts

set_option maxHeartbeats 1800000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

def UncoveredFrame (q : Energy × List Key) : Prop :=
  SparseFrame q ∧ RootDebit.symmetricBias q.1.2 q.2 = true ∧
    (∀ l, ¬ TwoSum.Forest.HasForest q.1.2 q.2 l) ∧
    (∀ l, ¬ TwoSum.Sparse.BoundedDegree 2 q.1.2 q.2 l)

def hardInstance (xs : List Nat) : Energy × List Key := instanceOf (padInput xs)

theorem hard_instance_poly : ComputableInPolyTime hardInstance (encList encNat) Activation.encFrame :=
  instance_poly.comp (listAppend' (const (encOut := encList encNat) [0,0,0,0,0]) id')

theorem hard_image_uncovered (xs : List Nat) : UncoveredFrame (hardInstance xs) :=
  ⟨partition_output_sparse _,split_symmetric _ (partition_proper _),padded_outside_forest xs,padded_outside_degree_two xs⟩

theorem hard_instance_exact (xs : List Nat) : Feasible (hardInstance xs).1 ↔ xs ∈ Partition :=
  (output_partition _).trans (pad_partition xs)

theorem threeSAT_reduction_image : ∃ red : _ → Energy × List Key,
    ComputableInPolyTime red encCNF Activation.encFrame ∧
      ∀ f, UncoveredFrame (red f) ∧ (f ∈ ThreeSAT ↔ Feasible (red f).1) := by
  obtain ⟨red,cost,exactly⟩ := Partition_npHard encCNF ThreeSAT ThreeSAT_npComplete.1
  exact ⟨hardInstance ∘ red,hard_instance_poly.comp cost,fun f =>
    ⟨hard_image_uncovered (red f),(exactly f).trans (hard_instance_exact (red f)).symm⟩⟩

theorem fixed_threshold_hard_on_uncovered : coNPHard Activation.encFrame {q | UncoveredFrame q ∧ PreservesThreshold q} := by
  apply Partition_npHard.compl.trans
  refine ⟨hardInstance,hard_instance_poly,fun xs => ?_⟩
  have iff := (output_fixed_threshold_iff (fromPartition_positive (padInput xs))).trans
    (not_congr (hard_instance_exact xs))
  exact iff.symm.trans ⟨fun h => ⟨hard_image_uncovered xs,h⟩,And.right⟩

theorem P_eq_NP_of_uncovered_solver (solve : (Energy × List Key) → Bool)
    (cost : ComputableInPolyTime solve Activation.encFrame encBool)
    (exactly : ∀ q, UncoveredFrame q → (solve q = true ↔ Feasible q.1))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply Partition_npComplete.P_eq_NP_of_mem_P _ enc
  exact ⟨solve ∘ hardInstance,cost.comp hard_instance_poly,fun xs =>
    ((exactly _ (hard_image_uncovered xs)).trans (hard_instance_exact xs)).symm⟩

theorem hard_image_declined (xs : List Nat) (t : Int) :
    TwoSum.Forest.autoSolve (hardInstance xs).1.2 (hardInstance xs).2 t = none ∧
    TwoSum.Sparse.solve (hardInstance xs).1.2 (hardInstance xs).2 t = none := by
  let q := hardInstance xs
  obtain ⟨_,sym,forest,degree⟩ := hard_image_uncovered xs
  have nodes : q.2 ≠ [] := by
    have hi : 0 < (items (padInput xs)).length := by simp [items,indexed]
    have used := keySite_in hi (show (0,0) ∈ witnessSites by decide)
    intro empty
    have h : keySite (padInput xs) 0 (0,0) ∈ q.2 := used
    simp [empty] at h
  have f : TwoSum.Forest.discover q.1.2 q.2 = none := by
    cases hit : TwoSum.Forest.discover q.1.2 q.2 with
    | none => rfl
    | some p =>
      obtain ⟨perm,peels⟩ := TwoSum.Forest.discover_sound hit
      exact (forest p.1 ⟨p.2,perm,peels⟩).elim
  have s : TwoSum.Sparse.discover 2 q.1.2 q.2 = none := by
    cases hit : TwoSum.Sparse.discover 2 q.1.2 q.2 with
    | none => rfl
    | some l => exact (degree l (TwoSum.Sparse.discover_sound hit)).elim
  have live : q.2.isEmpty = false := by simpa using nodes
  change TwoSum.Forest.autoSolve q.1.2 q.2 t = none ∧ TwoSum.Sparse.solve q.1.2 q.2 t = none
  simp [TwoSum.Forest.autoSolve,TwoSum.Sparse.solve,f,s,live]

theorem hard_image_opposite_controls :
    Feasible (hardInstance [1,1]).1 ∧ ¬Feasible (hardInstance [1]).1 ∧
      UncoveredFrame (hardInstance [1,1]) ∧ UncoveredFrame (hardInstance [1]) := by
  obtain ⟨_,_,yes,no⟩ := split_opposite_controls
  exact ⟨(hard_instance_exact _).mpr ((output_partition _).mp yes),
    fun h => no ((output_partition _).mpr ((hard_instance_exact _).mp h)),
    hard_image_uncovered _,hard_image_uncovered _⟩

#eval ((hardInstance [1,1]).2.length,(hardInstance [1]).2.length,
  (hardInstance [1,1]).1.2.length,(hardInstance [1]).1.2.length)

#print axioms hard_instance_poly
#print axioms hard_image_uncovered
#print axioms hard_instance_exact
#print axioms threeSAT_reduction_image
#print axioms fixed_threshold_hard_on_uncovered
#print axioms P_eq_NP_of_uncovered_solver
#print axioms hard_image_declined
#print axioms hard_image_opposite_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
