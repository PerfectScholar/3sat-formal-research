import ResidualSemanticSupportPrivateWitnessFusionFamilyDoubledInput
import ResidualSemanticSupportPrivateWitnessFusionFamilySlots

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Doubled

open Turing.MultiTapeTM
open TwoTerminal (Names)
open Join (encFactor)

set_option maxHeartbeats 2900000
set_option maxRecDepth 23000

def root (n : Nat) : State := initial (Sparse.run (Join.fromCNF
  (SinglePairPivot.prepare (PureSweep.sweep (input n)))))

def cell (n r : Nat) : Cell := (Join.rowFactor (clause n r),r)
def job (n : Nat) (i : Fin n) : Job := (cell n (40*i.val+2),cell n (40*i.val+3))

theorem root_indexed (n : Nat) : root n = (List.range (40*n)).map (cell n) := by
  rw [root,pure_fixed,resolution_fixed,source_fixed]
  simp only [initial,Join.fromCNF,input,List.map_map]
  refine List.ext_getElem (by simp) ?_
  intro k _ _
  simp [List.getElem_zipIdx,cell,Function.comp_def]

theorem cell_scope (n r : Nat) : (cell n r).1.1 = names (clause n r) :=
  row_scope (clause_nodup n r)

private theorem root_has {n r : Nat} (h : r < 40*n) : cell n r ∈ root n := by
  rw [root_indexed]
  exact List.mem_map_of_mem (List.mem_range.mpr h)

private theorem root_find {n : Nat} {c : Cell} (h : c ∈ root n) :
    c.2 < 40*n ∧ c = cell n c.2 := by
  rw [root_indexed] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨List.mem_range.mp hi,rfl⟩

private theorem cell_coords (n : Nat) (i : Fin n) :
    (job n i).1.1.1 = ([2,4,6] : Names).map (name n i.val) ∧
      (job n i).2.1.1 = ([3,5,6] : Names).map (name n i.val) := by
  change (cell n (40*i.val+2)).1.1 = _ ∧ (cell n (40*i.val+3)).1.1 = _
  rw [cell_scope,cell_scope,row_names_at n i.val 2 (by decide),row_names_at n i.val 3 (by decide),
    pair_names.1,pair_names.2]
  exact ⟨rfl,rfl⟩

theorem disjoint_offers (n : Nat) : DisjointOffers (root n) (job n) := by
  refine ⟨initial_keyed _,?_,?_,?_⟩
  · intro i
    have bound := i.isLt
    exact ⟨root_has (by omega),root_has (by omega),(by change 40*i.val+2 ≠ 40*i.val+3; omega)⟩
  · intro i j distinct
    have ne : i.val ≠ j.val := fun h => distinct (Fin.ext h)
    change (40*j.val+2 ≠ 40*i.val+2) ∧ (40*j.val+2 ≠ 40*i.val+3) ∧
      (40*j.val+3 ≠ 40*i.val+2) ∧ (40*j.val+3 ≠ 40*i.val+3)
    omega
  · intro i
    have common : name n i.val 6 ∈ Sparse.shared (job n i).1.1 (job n i).2.1 := by
      apply Sparse.mem_shared.mpr
      rw [(cell_coords n i).1,(cell_coords n i).2]
      exact ⟨List.mem_map_of_mem (by simp),List.mem_map_of_mem (by simp)⟩
    have notEmpty : (Sparse.shared (job n i).1.1 (job n i).2.1).isEmpty = false := by
      cases he : Sparse.shared (job n i).1.1 (job n i).2.1
      · simp [he] at common
      · rfl
    have increasing : (job n i).1.2 < (job n i).2.2 := by change 40*i.val+2 < 40*i.val+3; omega
    simp [candidate,notEmpty,increasing]

theorem five_ports (n : Nat) (i : Fin n) : (frontier (root n) (job n i)).length ≤ 5 := by
  let ports := ([2,4,6,3,5] : Names).map (name n i.val)
  have hs : frontier (root n) (job n i) ⊆ ports := by
    intro v hv
    have inside := (mem_frontier.mp hv).1
    rw [(cell_coords n i).1,(cell_coords n i).2] at inside
    have lift {s : Names} (sub : s ⊆ [2,4,6,3,5]) :
        s.map (name n i.val) ⊆ ports := by
      intro y hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
      exact List.mem_map_of_mem (sub hu)
    rcases inside with onL | onR
    · exact lift (by intro y hy; simp at hy ⊢; tauto) onL
    · exact lift (by intro y hy; simp at hy ⊢; tauto) onR
  have unique : (frontier (root n) (job n i)).Nodup := (summary_clean (root n) (job n i)).1
  exact (unique.length_le_of_subset hs).trans (by simp [ports])

private def floorWeight (n : Nat) : Nat := 96*(2*width (5*n+1)+1)+35

private theorem job_weight (n : Nat) (i : Fin n) :
    weight (summary (root n) (job n i)) ≤ 40*floorWeight n := by
  have uniformNames : uniform (width (5*n+1)) (frontier (root n) (job n i)) := by
    intro v hv
    have lt := i.isLt
    rcases (mem_frontier.mp hv).1 with l | r
    · change v ∈ (cell n (40*i.val+2)).1.1 at l
      rw [cell_scope] at l
      exact clause_uniform (by omega) v l
    · change v ∈ (cell n (40*i.val+3)).1.1 at r
      rw [cell_scope] at r
      exact clause_uniform (by omega) v r
  have bound := bounded_frontier_cost (five_ports n i) uniformNames
  change (encFactor (summary (root n) (job n i)).1).length ≤
    2*((2*width (5*n+1)+1)*5)+1+(5*(2*width (5*n+1)+1)+1)*32 at bound
  have index : (summary (root n) (job n i)).2 = 40*i.val+2 := rfl
  have less := i.isLt
  rw [weight,length_encPair,index,encUnary_apply,List.length_replicate]
  unfold floorWeight width exponent at *
  omega

private theorem root_min_bits (n : Nat) : 40*n*floorWeight n ≤ bits (root n) := by
  rw [bits,length_encList]
  calc
    _ = ((root n).map fun _ => floorWeight n).sum := by
      simp [List.map_const',List.sum_replicate,root_indexed,Function.comp_def]
    _ ≤ _ := by
      apply List.sum_le_sum
      intro c hc
      change floorWeight n ≤ weight c
      obtain ⟨limit,eq⟩ := root_find hc
      calc
        _ ≤ weight (cell n c.2) := by
          have bound := (row_cost (clause_size n c.2) (clause_nodup n c.2) (clause_uniform limit)).1
          change _ ≤ (encFactor (cell n c.2).1).length at bound
          rw [weight,length_encPair]
          unfold floorWeight
          omega
        _ = weight c := (congrArg weight eq).symm

theorem all_prefixes_default {n : Nat} (flags : Fin n → Bool) {t : State}
    (h : t ∈ prefixes (root n) (DisjointOffers.select (job n) flags)) : bits t ≤ 2*bits (root n) := by
  have funded : n*(40*floorWeight n) ≤ bits (root n) := by
    calc
      _ = 40*n*floorWeight n := by ac_rfl
      _ ≤ _ := root_min_bits n
  refine batch_fits_double ((disjoint_offers n).ready flags) (DisjointOffers.size (job n) flags)
    (fun p hp => ?_) funded h
  obtain ⟨i,_,rfl⟩ := DisjointOffers.named hp
  exact job_weight n i

theorem default_at_least_two_pow {n : Nat} (pool : List Layout)
    (represents : ∀ es, ReachedWithin (root n) (2*bits (root n)) es →
      ∃ fs ∈ pool, SamePartition es fs) : 2^n ≤ pool.length :=
  (disjoint_offers n).lower (fun flags _ => all_prefixes_default flags) pool represents

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Doubled
