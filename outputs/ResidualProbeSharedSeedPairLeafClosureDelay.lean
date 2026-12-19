import ResidualProbeSharedSeedPairLeafClosureCoverage

/-! A triangle with a long tail requires arbitrarily many successive leaf rounds. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Delay

open Cslib.Logic.PL Cslib.Complexity
open Pivot (neighbors neighbors_iff drop)
open Function

def tip (n : Nat) : Nat := 2+2*n

def tailGraph : Nat → Edges
  | 0 => [(0,1),(1,2),(2,0)]
  | n+1 => tailGraph n ++ [(tip n,tip n+1),(tip n+1,tip n+2)]

private theorem tip_succ (n : Nat) : tip (n+1) = tip n+2 := by simp [tip]; omega

theorem edge_bound {n : Nat} {e : Nat × Nat} (m : e ∈ tailGraph n) : e.1 ≤ tip n ∧ e.2 ≤ tip n := by
  induction n with
  | zero =>
    have finite : ∀ e ∈ tailGraph 0,e.1 ≤ tip 0 ∧ e.2 ≤ tip 0 := by decide
    exact finite e m
  | succ n ih =>
    rw [tailGraph,List.mem_append] at m
    rw [tip_succ]
    rcases m with old | added
    · obtain ⟨a,b⟩ := ih old
      exact ⟨by omega,by omega⟩
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at added
      rcases added with rfl | rfl <;> simp

private theorem edge_from_tip (n : Nat) :
    ∃ u < tip n,u ∈ neighbors (tailGraph n) (tip n) := by
  cases n with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ n =>
    refine ⟨tip n+1,by rw [tip_succ]; omega,neighbors_iff.mpr (Or.inr ?_)⟩
    rw [tailGraph,tip_succ]
    exact List.mem_append_right _ (by simp)

private theorem lift_neighbor {n v x : Nat} (m : x ∈ neighbors (tailGraph n) v) :
    x ∈ neighbors (tailGraph (n+1)) v :=
  neighbors_iff.mpr ((neighbors_iff.mp m).imp
    (List.mem_append_left _) (List.mem_append_left _))

private theorem interior_two {n v : Nat} (active : v ∈ vertices (tailGraph n)) (short : v < tip n) :
    ∃ a b : Nat,a ≠ b ∧ a ∈ neighbors (tailGraph n) v ∧ b ∈ neighbors (tailGraph n) v := by
  induction n generalizing v with
  | zero =>
    change v < 2 at short
    interval_cases v
    · exact ⟨1,2,by decide,by decide,by decide⟩
    · exact ⟨0,2,by decide,by decide,by decide⟩
  | succ n ih =>
    by_cases old : v < tip n
    · obtain ⟨e,m,endp⟩ := vertices_iff.mp active
      rw [tailGraph,List.mem_append] at m
      rcases m with earlier | added
      · obtain ⟨a,b,diff,l,r⟩ := ih (vertices_iff.mpr ⟨e,earlier,endp⟩) old
        exact ⟨a,b,diff,lift_neighbor l,lift_neighbor r⟩
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at added
        rcases added with rfl | rfl <;> rcases endp with eq | eq <;> simp at eq <;> omega
    · rw [tip_succ] at short
      have two : v = tip n ∨ v = tip n+1 := by omega
      have first : (tip n,tip n+1) ∈ tailGraph (n+1) := List.mem_append_right _ (by simp)
      have second : (tip n+1,tip n+2) ∈ tailGraph (n+1) := List.mem_append_right _ (by simp)
      rcases two with rfl | rfl
      · obtain ⟨a,earlier,seen⟩ := edge_from_tip n
        exact ⟨a,tip n+1,by omega,lift_neighbor seen,neighbors_iff.mpr (Or.inl first)⟩
      · exact ⟨tip n,tip n+2,by omega,neighbors_iff.mpr (Or.inr first),neighbors_iff.mpr (Or.inl second)⟩

private theorem mate_interior {n v : Nat} (active : v ∈ vertices (tailGraph n)) (short : v < tip n) :
    mate (tailGraph n) v = none := by
  cases read : mate (tailGraph n) v with
  | none => rfl
  | some u =>
    obtain ⟨a,b,diff,left,right⟩ := interior_two active short
    rw [(mate_some.mp read).1] at left right
    exact (diff ((List.mem_singleton.mp left).trans (List.mem_singleton.mp right).symm)).elim

private theorem tip_mate (n : Nat) : mate (tailGraph (n+1)) (tip n+2) = some (tip n+1) := by
  have lastEdge : (tip n+1,tip n+2) ∈ tailGraph (n+1) := List.mem_append_right _ (by simp)
  have member : tip n+1 ∈ neighbors (tailGraph (n+1)) (tip n+2) := neighbors_iff.mpr (Or.inr lastEdge)
  have only (x : Nat) (m : x ∈ neighbors (tailGraph (n+1)) (tip n+2)) : x = tip n+1 := by
    have near (e : Nat × Nat) (present : e ∈ tailGraph (n+1))
        (endp : e.1 = tip n+2 ∨ e.2 = tip n+2) : e = (tip n+1,tip n+2) := by
      rw [tailGraph,List.mem_append] at present
      rcases present with earlier | added
      · obtain ⟨a,b⟩ := edge_bound earlier
        rcases endp with eq | eq <;> omega
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at added
        rcases added with rfl | right
        · rcases endp with eq | eq <;> simp at eq
        · exact right
    rcases neighbors_iff.mp m with forward | reverse
    · have eq := congrArg Prod.fst (near _ forward (Or.inl rfl))
      dsimp only at eq
      omega
    · exact congrArg Prod.fst (near _ reverse (Or.inr rfl))
  refine mate_some.mpr ⟨?_,by omega⟩
  exact List.Perm.eq_singleton ((List.perm_ext_iff_of_nodup (Pivot.neighbors_nodup _ _) (by simp)).mpr
    (fun x => ⟨fun h => List.mem_singleton.mpr (only x h),fun h =>
      (List.mem_singleton.mp h).symm ▸ member⟩))

theorem tail_hubs (n : Nat) : hubs (tailGraph (n+1)) = [tip n+1] := by
  have lastEdge : (tip n+1,tip n+2) ∈ tailGraph (n+1) := List.mem_append_right _ (by simp)
  have selected : tip n+1 ∈ hubs (tailGraph (n+1)) := by
    have middle : tip n+1 ∈ vertices (tailGraph (n+1)) := vertices_iff.mpr ⟨_,lastEdge,Or.inl rfl⟩
    have no := mate_interior middle (by rw [tip_succ]; omega)
    exact hub_iff.mpr ⟨tip n+2,vertices_iff.mpr ⟨_,lastEdge,Or.inr rfl⟩,
      by simp [offer,tip_mate n,no]⟩
  have other (u : Nat) (h : u ∈ hubs (tailGraph (n+1))) : u = tip n+1 := by
    obtain ⟨v,active,used⟩ := hub_iff.mp h
    obtain ⟨e,present,endp⟩ := vertices_iff.mp active
    obtain ⟨l,r⟩ := edge_bound present
    have cap : v ≤ tip (n+1) := endp.elim (fun eq => eq.symm ▸ l) (fun eq => eq.symm ▸ r)
    have read := (offer_some used).1
    by_cases endAt : v = tip n+2
    · rw [endAt,tip_mate n] at read
      exact (Option.some.inj read).symm
    · have short : v < tip (n+1) := by rw [tip_succ] at cap ⊢; omega
      rw [mate_interior active short] at read
      cases read
  exact List.Perm.eq_singleton ((List.perm_ext_iff_of_nodup (List.nodup_dedup _) (by simp)).mpr
    (fun u => ⟨fun h => List.mem_singleton.mpr (other u h),fun h =>
      (List.mem_singleton.mp h).symm ▸ selected⟩))

theorem tail_step (n paid : Nat) :
    advance ((tailGraph (n+1),paid),false) = ((tailGraph n,paid+1),false) := by
  have res : drop (tailGraph (n+1)) [tip n+1] = tailGraph n := by
    rw [tailGraph,drop,List.filter_append]
    have all : (tailGraph n).filter (fun e => !([tip n+1].contains e.1 || [tip n+1].contains e.2)) = tailGraph n := by
      refine List.filter_eq_self.mpr fun e he => ?_
      obtain ⟨a,b⟩ := edge_bound he
      have left : e.1 ≠ tip n+1 := by omega
      have right : e.2 ≠ tip n+1 := by omega
      simp [left,right]
    rw [all]
    simp
  simp [advance,reduced,tail_hubs,res]

theorem tail_prefix {i n : Nat} (within : i ≤ n) (paid : Nat) :
    (advance^[i]) ((tailGraph n,paid),false) = ((tailGraph (n-i),paid+i),false) := by
  induction i generalizing n paid with
  | zero => simp
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iterate_succ_apply,tail_step,ih (by omega) (paid+1)]
      rw [show n.succ-i.succ = n-i from by omega,
        show paid+1+i = paid+i.succ from by omega]

theorem tail_rounds (n paid : Nat) :
    (advance^[n]) ((tailGraph n,paid),false) = ((tailGraph 0,paid+n),false) := by
  simpa using tail_prefix (i := n) (n := n) le_rfl paid

theorem tail_needs_next_check (n : Nat) :
    (advance^[n+1]) ((tailGraph n,0),false) = ((tailGraph 0,n),true) := by
  have no : hubs (tailGraph 0) = [] := by decide
  rw [iterate_succ_apply',tail_rounds]
  simp [advance,reduced,no,drop]

theorem tail_length (n : Nat) : (tailGraph n).length = 3+2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tailGraph,ih]; omega

theorem tail_closed (n : Nat) : close (tailGraph n) = (tailGraph 0,n) := by
  unfold close
  rw [tail_length,show 3+2*n+1 = (n+3)+(n+1) from by omega,
    iterate_add_apply,tail_needs_next_check]
  have unchanged : advance ((tailGraph 0,n),true) = ((tailGraph 0,n),true) := rfl
  rw [iterate_fixed unchanged]

theorem tail_minimum (n : Nat) : minimum (tailGraph n) = some (n+2) := by
  have tri : Star.minimum (tailGraph 0) = some 2 := by decide +kernel
  cases n with
  | zero =>
    have old : Leaves.minimum (tailGraph 0) = some 2 := Leaves.minimum_preserves tri
    simp [minimum,tail_closed,old]
  | succ n => simp [minimum,tail_closed,tri]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Delay
