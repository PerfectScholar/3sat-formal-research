import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCycleWitness
import ResidualNAEQuadraticTwoSumSparseResilienceBarrier

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open Cslib Cslib.Complexity
open ClassCounts

set_option maxHeartbeats 1900000

def padInput (xs : List Nat) : List Nat := [0,0,0,0,0] ++ xs

theorem pad_partition (xs : List Nat) : padInput xs ∈ Partition ↔ xs ∈ Partition := by
  simp only [padInput,List.cons_append,List.nil_append,zero_cons_partition]

theorem seven_items (xs : List Nat) : 7 ≤ (items (padInput xs)).length := by
  simp only [items,indexed,padInput,List.length_map,List.length_zipIdx,List.length_cons,List.length_append,List.length_nil]
  omega

def blockOwner (xs : List Nat) (q : Key) : Nat :=
  let width := span (fromPartition xs)
  let name := q.1/2
  let v := name/width
  if v = 0 then (name%width-2*(pairs (items xs)).length)/8 else (v-1)/3

theorem key_site_owner {xs : List Nat} {i : Nat} (hi : i < (items xs).length) {a : Site}
    (ha : a ∈ witnessSites) : blockOwner xs (keySite xs i a) = i := by
  have small := site_bound ha
  have slot := slot_bound hi small
  have name : (keySite xs i a).1/2 = wireSite xs i a := by
    change (2*wireSite xs i a)/2 = wireSite xs i a
    omega
  unfold blockOwner
  dsimp only
  rw [name]
  unfold wireSite
  rw [copy_div slot,copy_mod slot]
  unfold role
  split
  · change (2*blockStart (items xs) i+a.2-2*(pairs (items xs)).length)/8 = i
    unfold blockStart
    omega
  · rename_i nz
    have positive : 0 < a.1.val := Nat.pos_of_ne_zero (fun eq => nz (Fin.ext eq))
    have below := a.1.isLt
    rw [ite_eq_right (by omega : 3*i + a.1.val ≠ 0)]
    omega

theorem block_keys_subset {xs : List Nat} {i : Nat} (hi : i < (items xs).length) : blockKeys xs i ⊆ keys (fromPartition xs) := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  exact keySite_in hi ha

private theorem roster_large (xs : List Nat) {ps : List Key} (keeps : ∀ i < 7, blockKeys (padInput xs) i ⊆ ps) : 12 < ps.length := by
  have zero : 0 < (items (padInput xs)).length := (by omega : 0 < 7).trans_le (seven_items xs)
  have lower := (block_keys_nodup zero).length_le_of_subset (keeps 0 (by decide))
  have size : (blockKeys (padInput xs) 0).length = 17 := by simp [blockKeys,witnessSites,ringSites]
  omega

private theorem untouched (xs : List Nat) {ps : List Key} (keeps : ∀ i < 7, blockKeys (padInput xs) i ⊆ ps)
    (removed : List Key) (cap : removed.length ≤ 6) :
    ∃ i, i < (items (padInput xs)).length ∧
      blockKeys (padInput xs) i ⊆ ps.filter (fun p => !(removed.contains p)) := by
  let owners := removed.map (blockOwner (padInput xs))
  have free : ∃ i, i ∈ List.range 7 ∧ i ∉ owners := by
    by_contra absent
    have covered : List.range 7 ⊆ owners := by
      intro i hi
      by_contra lost
      exact absent ⟨i,hi,lost⟩
    have count := (List.nodup_range (n := 7)).length_le_of_subset covered
    simp only [List.length_range,List.length_map,owners] at count
    omega
  obtain ⟨i,hi,free⟩ := free
  have valid := (List.mem_range.mp hi).trans_le (seven_items xs)
  refine ⟨i,valid,fun p hp => ?_⟩
  have present := keeps i (List.mem_range.mp hi) hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  refine List.mem_filter.mpr ⟨present,?_⟩
  have absent : keySite (padInput xs) i a ∉ removed := by
    intro found
    apply free
    have owner : blockOwner (padInput xs) (keySite (padInput xs) i a) ∈ owners := List.mem_map_of_mem found
    rwa [key_site_owner valid ha] at owner
  simpa using absent

theorem retained_blocks_outside_forest (xs : List Nat) {ps : List Key} (nd : ps.Nodup)
    (sub : ps ⊆ keys (fromPartition (padInput xs))) (keeps : ∀ i < 7, blockKeys (padInput xs) i ⊆ ps) (l : TwoSum.Layout) :
    ¬ TwoSum.Forest.HasForest (output (fromPartition (padInput xs))).1.2 ps l := by
  let m := fromPartition (padInput xs)
  apply TwoSum.Forest.no_forest_after_resilient_cycles (d := 3) (TwoSum.Sparse.degree_restrict (output_subcubic m) nd sub) nd
    ((by decide : 2*(3+2) ≤ 12).trans_lt (roster_large xs keeps))
  intro removed cap shape
  obtain ⟨i,hi,kept⟩ := untouched xs keeps removed (by omega)
  have inc : cycleKeys (padInput xs) i ⊆ ps.filter (fun p => !(removed.contains p)) :=
    fun _ h => kept (List.mem_cons_of_mem _ h)
  exact cycle_outside_forest hi (TwoSum.Forest.peelable_subset (cycle_keys_nodup hi) (nd.filter _) inc shape)

theorem retained_blocks_outside_degree_two (xs : List Nat) {ps : List Key} (nd : ps.Nodup)
    (sub : ps ⊆ keys (fromPartition (padInput xs))) (keeps : ∀ i < 7, blockKeys (padInput xs) i ⊆ ps) (l : TwoSum.Layout) :
    ¬ TwoSum.Sparse.BoundedDegree 2 (output (fromPartition (padInput xs))).1.2 ps l := by
  let m := fromPartition (padInput xs)
  apply TwoSum.Sparse.no_bounded_degree_after_resilient_core (d := 3) (TwoSum.Sparse.degree_restrict (output_subcubic m) nd sub)
    nd (roster_large xs keeps)
  intro removed cap shape
  obtain ⟨i,hi,kept⟩ := untouched xs keeps removed cap
  exact block_degree_three hi (TwoSum.Sparse.degree_restrict shape (block_keys_nodup hi) kept)

theorem padded_outside_forest (xs : List Nat) (l : TwoSum.Layout) :
    ¬ TwoSum.Forest.HasForest (output (fromPartition (padInput xs))).1.2 (output (fromPartition (padInput xs))).2 l :=
  retained_blocks_outside_forest xs (roster_nodup (endpoint_unique _)) (fun _ h => h)
    (fun _ hi => block_keys_subset (hi.trans_le (seven_items xs))) l

theorem padded_outside_degree_two (xs : List Nat) (l : TwoSum.Layout) :
    ¬ TwoSum.Sparse.BoundedDegree 2 (output (fromPartition (padInput xs))).1.2 (output (fromPartition (padInput xs))).2 l :=
  retained_blocks_outside_degree_two xs (roster_nodup (endpoint_unique _)) (fun _ h => h)
    (fun _ hi => block_keys_subset (hi.trans_le (seven_items xs))) l

#print axioms pad_partition
#print axioms key_site_owner
#print axioms padded_outside_forest
#print axioms padded_outside_degree_two
#print axioms retained_blocks_outside_forest
#print axioms retained_blocks_outside_degree_two

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
