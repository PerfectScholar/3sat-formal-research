import ResidualAnchoredChainMinimum
import ResidualScopeGuardStarLinearEncoding

namespace CanonicalResidual.LinearTwoPinMinimum.AnchoredChain

open Cslib.Logic.PL Finset DistinctSupports
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (relabel_linear)

set_option maxHeartbeats 900000

private theorem one_site {s : Finset Nat} {x : Nat} (sub : s ⊆ {x}) : s.card ≤ 1 := by
  simpa using Finset.card_le_card sub

private def block (i : Nat) : Finset Nat := {root i,root i+1,root i+2,root i+3}

private theorem block_site {i v : Nat} (used : v ∈ block i) : ∃ j ≤ 3,v = root i+j := by
  simp [block] at used
  rcases used with h | h | h | h
  · exact ⟨0,by decide,by simpa using h⟩
  · exact ⟨1,by decide,h⟩
  · exact ⟨2,by decide,h⟩
  · exact ⟨3,by decide,h⟩

private theorem cycle_sites {i : Nat} {r : Row} (used : r ∈ cycle (root i)) :
    ∃ p < 3,support r ⊆ insert p (block i) := by
  simp only [cycle,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl
  · exact ⟨2,by decide,by simp [support,block,Finset.insert_subset_iff]⟩
  · exact ⟨1,by decide,by simp [support,block,Finset.insert_subset_iff]⟩
  · exact ⟨0,by decide,by simp [support,block,Finset.insert_subset_iff]⟩
  · exact ⟨1,by decide,by simp [support,block,Finset.insert_subset_iff]⟩

private def shift (x v : Nat) : Nat := if v < 3 then v else v+x-3

private theorem shift_inj {x : Nat} (hx : 3 ≤ x) : Function.Injective (shift x) := by
  intro u v eq
  unfold shift at eq
  split at eq <;> split at eq <;> omega

private theorem cycle_reference : HornPair.LinearThree (cycle 3) := by
  let f := cycle 3
  have width : f.all (fun r => decide (r.length = 3 ∧ (support r).card = 3)) = true := by decide +kernel
  have linear : f.all (fun r => f.all (fun t => decide (r = t ∨ ((support r) ∩ support t).card ≤ 1))) = true := by
    decide +kernel
  exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp width r hr),fun r hr s hs ne =>
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp linear r hr) s hs)).resolve_left ne⟩

theorem cycle_linear {x : Nat} (hx : 3 ≤ x) : HornPair.LinearThree (cycle x) := by
  have eq : CNF.relabel (shift x) (cycle 3) = cycle x := by
    simp [CNF.relabel,Clause.relabel,cycle,shift]
    omega
  exact eq ▸ relabel_linear cycle_reference (shift_inj hx)

private def owner (n j : Nat) : Nat :=
  if j ≤ 1 then 0 else if n+2 ≤ j then n+1 else j-1

private theorem payload_sites {n i v : Nat} (hi : i < n+2) (used : v ∈ support (payload n i)) :
    (∃ j,v = name j ∧ j ≤ i ∧ i ≤ j+1) ∨ (∃ j,v = root j ∧ owner n j = i) := by
  by_cases first : i = 0
  · subst i
    simp [payload,projected,padding,support] at used
    rcases used with h | h | h
    · exact .inl ⟨0,h,by omega,by omega⟩
    · exact .inr ⟨0,h,by simp [owner]⟩
    · exact .inr ⟨1,h,by simp [owner]⟩
  · by_cases last : i = n+1
    · subst i
      simp [payload,projected,padding,support] at used
      rcases used with h | h | h
      · exact .inl ⟨n,h,by omega,by omega⟩
      · exact .inr ⟨n+2,h,by simp [owner,show ¬ n+2 ≤ 1 by omega]⟩
      · exact .inr ⟨n+3,h,by
          simp [owner,show ¬ n+3 ≤ 1 by omega,show n+2 ≤ n+3 by omega]⟩
    · simp [payload,projected,padding,support,first,last] at used
      rcases used with h | h | h
      · exact .inl ⟨i-1,h,by omega,by omega⟩
      · exact .inl ⟨i,h,by omega,by omega⟩
      · exact .inr ⟨i+1,h,by
          simp [owner,show ¬ i+1 ≤ 1 by omega,show ¬ n+2 ≤ i+1 by omega]⟩

private theorem chain_ne_root (i j : Nat) : name i ≠ root j := by
  unfold name root
  omega

private theorem name_inj : Function.Injective name := by
  intro i j e
  unfold name at e
  omega

private theorem root_inj : Function.Injective root := by
  intro i j e
  unfold root at e
  omega

theorem payload_names (n i : Nat) : (support (payload n i)).card = 3 := by
  by_cases first : i = 0
  · subst i
    simp [payload,projected,padding,support,chain_ne_root,show root 0 ≠ root 1 from
      fun e => (by decide : (0 : Nat) ≠ 1) (root_inj e)]
  · by_cases last : i = n+1
    · have diff : root (n+2) ≠ root (n+3) := fun e => by have := root_inj e; omega
      simp [payload,projected,padding,support,last,chain_ne_root,diff]
    · have diff : name (i-1) ≠ name i := fun e => by have := name_inj e; omega
      simp [payload,projected,padding,support,first,last,chain_ne_root,diff]

theorem payload_large {n i v : Nat} (hi : i < n+2) (hv : v ∈ support (payload n i)) : 3 ≤ v := by
  rcases payload_sites hi hv with ⟨j,rfl,_,_⟩ | ⟨j,rfl,_⟩
  · unfold name; omega
  · unfold root; omega

private theorem payload_overlap {n i j : Nat} (hi : i < n+2) (hj : j < n+2) (different : i ≠ j) :
    ((support (payload n i)) ∩ support (payload n j)).card ≤ 1 := by
  apply one_site (x := name (min i j))
  intro v hv
  obtain ⟨left,right⟩ := Finset.mem_inter.mp hv
  rcases payload_sites hi left with ⟨u,he,low,high⟩ | ⟨u,he,atU⟩ <;>
    rcases payload_sites hj right with ⟨w,hf,lo,hi⟩ | ⟨w,hf,atW⟩
  · have eq := name_inj (he.symm.trans hf)
    have same : u = min i j := by omega
    exact Finset.mem_singleton.mpr (he.trans (congrArg name same))
  · exact (chain_ne_root _ _ (he.symm.trans hf)).elim
  · exact (chain_ne_root _ _ (hf.symm.trans he)).elim
  · have eq := root_inj (he.symm.trans hf)
    exact (different (atU.symm.trans (eq ▸ atW))).elim

private theorem guard_overlap {i j : Nat} {r s : Row} (hr : r ∈ cycle (root i)) (hs : s ∈ cycle (root j))
    (different : r ≠ s) : ((support r) ∩ support s).card ≤ 1 := by
  by_cases same : i = j
  · subst j
    exact (cycle_linear (x := root i) (by unfold root; omega)).2 r hr s hs different
  · obtain ⟨g,hg,A⟩ := cycle_sites hr
    obtain ⟨p,hp,B⟩ := cycle_sites hs
    apply one_site (x := g)
    intro v hv
    obtain ⟨left,right⟩ := Finset.mem_inter.mp hv
    rcases Finset.mem_insert.mp (A left) with rfl | a
    · exact Finset.mem_singleton.mpr rfl
    · obtain ⟨x,hx,ex⟩ := block_site a
      rcases Finset.mem_insert.mp (B right) with rfl | b
      · unfold root at ex; omega
      · obtain ⟨y,hy,ey⟩ := block_site b
        unfold root at ex ey
        omega

private theorem mixed_overlap {n i j : Nat} {r : Row} (hr : r ∈ cycle (root i)) (hj : j < n+2) :
    ((support r) ∩ support (payload n j)).card ≤ 1 := by
  obtain ⟨g,hg,A⟩ := cycle_sites hr
  apply one_site (x := root i)
  intro v hv
  obtain ⟨left,right⟩ := Finset.mem_inter.mp hv
  rcases Finset.mem_insert.mp (A left) with rfl | sites
  · have := payload_large hj right
    omega
  · obtain ⟨x,hx,ex⟩ := block_site sites
    rcases payload_sites hj right with ⟨y,ey,_,_⟩ | ⟨y,ey,_⟩
    · unfold name at ey
      unfold root at ex
      omega
    · apply Finset.mem_singleton.mpr
      have same : y = i := by unfold root at ex ey; omega
      exact ey.trans (congrArg root same)

private theorem anchor_near_guard {i : Nat} {r : Row} (hr : r ∈ cycle (root i)) :
    ((support anchor) ∩ support r).card ≤ 1 := by
  obtain ⟨g,_,A⟩ := cycle_sites hr
  apply one_site (x := g)
  intro v hv
  obtain ⟨first,last⟩ := Finset.mem_inter.mp hv
  rcases Finset.mem_insert.mp (A last) with rfl | over
  · exact Finset.mem_singleton.mpr rfl
  · obtain ⟨x,_,ex⟩ := block_site over
    simp [anchor,support] at first
    unfold root at ex
    omega

private theorem anchor_near_wide {n i : Nat} (hi : i < n+2) :
    ((support anchor) ∩ support (payload n i)).card ≤ 1 := by
  apply one_site (x := 0)
  intro v hv
  obtain ⟨l,r⟩ := Finset.mem_inter.mp hv
  have := payload_large hi r
  simp [anchor,support] at l
  omega

private theorem input_sites {n : Nat} {r : Row} (hr : r ∈ input n) :
    r = anchor ∨ (∃ i < n+4,r ∈ cycle (root i)) ∨ ∃ j < n+2,r = payload n j := by
  rcases List.mem_append.mp hr with first | third
  · rcases List.mem_append.mp first with a | b
    · exact .inl (List.mem_singleton.mp a)
    · obtain ⟨i,used,w⟩ := List.mem_flatMap.mp b
      exact .inr (.inl ⟨i,List.mem_range.mp used,w⟩)
  · obtain ⟨j,used,h⟩ := List.mem_map.mp third
    exact .inr (.inr ⟨j,List.mem_range.mp used,h.symm⟩)

theorem input_linear (n : Nat) : HornPair.LinearThree (input n) := by
  constructor
  · intro r hr
    rcases input_sites hr with rfl | ⟨i,_,used⟩ | ⟨j,_,rfl⟩
    · decide +kernel
    · exact (cycle_linear (x := root i) (by unfold root; omega)).1 r used
    · exact ⟨payload_length n j,payload_names n j⟩
  · intro r hr s hs different
    rcases input_sites hr with rfl | ⟨i,_,lr⟩ | ⟨i,hi,rfl⟩ <;>
      rcases input_sites hs with rfl | ⟨j,_,rr⟩ | ⟨j,hj,rfl⟩
    · contradiction
    · exact anchor_near_guard rr
    · exact anchor_near_wide hj
    · rw [Finset.inter_comm]; exact anchor_near_guard lr
    · exact guard_overlap lr rr different
    · exact mixed_overlap lr hj
    · rw [Finset.inter_comm]; exact anchor_near_wide hi
    · rw [Finset.inter_comm]; exact mixed_overlap rr hi
    · exact payload_overlap hi hj (fun eq => different (congrArg (payload n) eq))

end CanonicalResidual.LinearTwoPinMinimum.AnchoredChain
