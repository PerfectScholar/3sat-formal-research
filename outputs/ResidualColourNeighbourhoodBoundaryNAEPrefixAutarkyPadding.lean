import ResidualColourNeighbourhoodBoundaryNAEPrefixAutarkyCoverage
import ResidualColourNeighbourhoodBoundaryNAEJointFixedExact

namespace CanonicalResidual.NAE.LowOccurrence.PrefixAutarky

open Cslib.Logic.PL
open JointFixed (atSite home pattern patch padded extra)

set_option maxRecDepth 18000
set_option maxHeartbeats 2050000

private def bank (name : Nat → Nat) (x : Nat) : List Nat :=
  [1,2,3,4,5,6].map (fun i => name (atSite x i))

private def phase (name : Nat → Nat) (x : Nat) (v : Nat) : Bool :=
  ([4,5,6].map (fun i => name (atSite x i))).contains v

private theorem bank_bounds {name : Nat → Nat} {x v : Nat} (used : v ∈ bank name x) :
    ∃ i, 0 < i ∧ i < 9 ∧ name (atSite x i) = v := by
  obtain ⟨i,used,eq⟩ := List.mem_map.mp used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  have small : 0 < i ∧ i < 9 := by rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨i,small.1,small.2,eq⟩

private theorem head_pattern : ∀ r ∈ pattern,
    ∃ i ∈ [1,2,3], ∃ j ∈ [4,5,6], ∃ k ∈ [0,7,8], r = [(i,true),(j,true),(k,true)] := by
  unfold pattern
  decide +kernel

private theorem patch_parts (name : Nat → Nat) (x : Nat) {r : Row} (used : r ∈ patch x) :
    ∃ i ∈ [1,2,3], ∃ j ∈ [4,5,6], ∃ t : Row,
      r.relabel name = (name (atSite x i),true) :: (name (atSite x j),true) :: t := by
  obtain ⟨src,listed,rfl⟩ := List.mem_map.mp used
  obtain ⟨i,hi,j,hj,k,_,rfl⟩ := head_pattern src listed
  exact ⟨i,hi,j,hj,[(name (atSite x k),true)],rfl⟩

private theorem hit_patch_owner {name : Nat → Nat} (inject : Function.Injective name)
    {x owner : Nat} {r : Row} (listed : r ∈ patch owner)
    (hit : TwoTerminal.touches (bank name x) (r.relabel name) = true) : x = owner := by
  obtain ⟨l,used,inBank⟩ := touches_iff.mp hit
  obtain ⟨src,belongs,rfl⟩ := List.mem_map.mp used
  obtain ⟨i,_,hi,bankEq⟩ := bank_bounds inBank
  obtain ⟨j,hj,ofOwner⟩ := JointFixed.patch_owns_name listed
    (List.mem_map_of_mem (f := Prod.fst) belongs)
  have eq : atSite x i = src.1 := inject bankEq
  exact (JointFixed.sites_disjoint hi hj (eq.trans ofOwner)).1

private theorem hit_no_source {name : Nat → Nat} (inject : Function.Injective name) {x : Nat} (r : Row) :
    TwoTerminal.touches (bank name x) ((r.relabel home).relabel name) ≠ true := by
  intro hit
  obtain ⟨l,used,inBank⟩ := touches_iff.mp hit
  obtain ⟨middle,midUsed,rfl⟩ := List.mem_map.mp used
  obtain ⟨src,_,rfl⟩ := List.mem_map.mp midUsed
  obtain ⟨i,positive,small,eq⟩ := bank_bounds inBank
  have names : atSite x i = atSite src.1 0 := inject eq
  have bad := (JointFixed.sites_disjoint small (by decide : 0 < 9) names).2
  omega

private theorem prefix_witness_padded {name : Nat → Nat} (inject : Function.Injective name)
    (f : Formula) (x : Nat) : PrefixWitness ((padded f).relabel name) (bank name x) (phase name x) := by
  intro r used
  obtain ⟨listed,hit⟩ := List.mem_filter.mp used
  obtain ⟨old,src,rfl⟩ := List.mem_map.mp listed
  rcases List.mem_append.mp src with main | added
  · obtain ⟨before,_,rfl⟩ := List.mem_map.mp main
    exact (hit_no_source inject before hit).elim
  · obtain ⟨owner,_,block⟩ := List.mem_flatMap.mp added
    have same := hit_patch_owner inject block hit
    subst owner
    obtain ⟨i,hi,j,hj,t,eq⟩ := patch_parts name x block
    have first : phase name x (name (atSite x i)) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨k,near,matchName⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
      have equal := JointFixed.indices_left x (inject matchName)
      subst k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi near
      omega
    have second : phase name x (name (atSite x j)) = true := List.contains_iff_mem.mpr (List.mem_map_of_mem hj)
    refine ⟨(name (atSite x i),true),(name (atSite x j),true),t,eq,?_,?_,?_⟩
    · exact List.mem_map_of_mem (List.mem_append_left [4,5,6] hi)
    · exact List.mem_map_of_mem (List.mem_append_right [1,2,3] hj)
    · simp [Mix,Clause.eval_cons,Clause.eval_nil,Literal.eval,first,second]

theorem renamed_padding_removed {name : Nat → Nat} (inject : Function.Injective name) (f : Formula) :
    (reduce ((padded f).relabel name)).Sublist ((f.relabel home).relabel name) := by
  have fresh : ((CNF.relabel name (extra f.distinctVars)).filter
      (fun r => !TwoTerminal.touches (mask ((padded f).relabel name)) r)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r listed keep
    obtain ⟨ownerRow,src,rfl⟩ := List.mem_map.mp listed
    obtain ⟨x,live,block⟩ := List.mem_flatMap.mp src
    have source : ownerRow.relabel name ∈ (padded f).relabel name :=
      List.mem_map_of_mem (f := Clause.relabel name) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,live,block⟩))
    obtain ⟨i,hi,j,hj,t,shape⟩ := patch_parts name x block
    have bankI : name (atSite x i) ∈ bank name x := by
      apply List.mem_map_of_mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
      tauto
    have atBank : ownerRow.relabel name ∈ TwoTerminal.localRows ((padded f).relabel name) (bank name x) :=
      TwoTerminal.mem_local.mpr ⟨source,(name (atSite x i),true),by simp [shape],bankI⟩
    exact witness_rows_erased (prefix_witness_padded inject f x) atBank (List.mem_filter.mpr ⟨source,keep⟩)
  change ((List.map (Clause.relabel name) (f.relabel home ++ extra f.distinctVars)).filter
    (fun r => !TwoTerminal.touches (mask ((padded f).relabel name)) r)).Sublist _
  rw [List.map_append,List.filter_append]
  change ((_ ++ (CNF.relabel name (extra f.distinctVars)).filter _)).Sublist _
  rw [fresh,List.append_nil]
  exact List.filter_sublist

private def linked : Formula := [[(0,true),(1,true),(2,true)],[(2,true),(3,true),(4,true)]]

theorem directed_link_control : accepts linked [2,3] = false ∧
    accepts linked (seedScope linked 2) = true ∧ reduce linked = [] := by decide +kernel

private def conflicting : Formula := [[(0,true),(1,true),(2,true)],[(0,true),(1,false),(2,true)]]

theorem prefix_conflict_control : reduce conflicting = conflicting ∧ conflicting.NAESatisfiable := by
  refine ⟨by decide +kernel,fun x => x == 2,?_⟩
  decide +kernel

private def renamedControl : Formula := (padded conflicting).relabel (· + 1)

theorem beyond_arithmetic_layout : JointFixed.checkedStrip renamedControl = none ∧
    (reduce renamedControl).length ≤ 2 ∧ 2 < renamedControl.length := by
  have inject : Function.Injective (fun v : Nat => v + 1) := fun _ _ eq => Nat.add_right_cancel eq
  exact ⟨by decide +kernel,(renamed_padding_removed inject conflicting).length_le,by decide +kernel⟩

#print axioms renamed_padding_removed
#print axioms directed_link_control
#print axioms prefix_conflict_control
#print axioms beyond_arithmetic_layout

end CanonicalResidual.NAE.LowOccurrence.PrefixAutarky
