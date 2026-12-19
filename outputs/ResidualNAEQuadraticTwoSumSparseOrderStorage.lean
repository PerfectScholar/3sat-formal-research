import ResidualNAEQuadraticTwoSumSparseOrder
import ResidualNAEQuadraticTwoSumMatchSidesNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse

open Cslib Turing.MultiTapeTM

set_option maxHeartbeats 920000

abbrev scanCode := encPair Match.rosterCode (encPair Match.rosterCode Match.sidesCode)

def storageCap (n : Nat) : Nat :=
  4*(n*(2*n+1))+2+n*(2*(n*(2*n+1))+1)

private theorem selected_mem {g : Adjacency} {pending : List Key} {endKey : Option Key} {q : Key}
    (h : pick g pending endKey = some q) : q ∈ pending := by
  cases endKey with
  | none => simp [pick] at h
  | some p =>
    have found : pending.find? (g p) = some q := h
    exact List.mem_of_find?_eq_some found

private theorem step_keeps (g : Adjacency) (s : Scan) : (represented (step g s)).Perm (represented s) := by
  obtain ⟨a,pending,cs⟩ := s
  cases pending with
  | nil => exact .refl _
  | cons p ps =>
    let left := pick g (p::ps) a.head?
    let right := pick g (p::ps) a.getLast?
    cases l : left with
    | some q =>
      have seen := selected_mem l
      have same : ((q::a)++(p::ps).erase q).Perm (a++p::ps) :=
        List.perm_middle.symm.trans ((List.perm_cons_erase seen).symm.append_left _)
      simpa only [step,represented,Prod.fst,Prod.snd,show pick g (p::ps) a.head? = some q from l]
        using same.append_right cs.flatten
    | none =>
      cases r : right with
      | some q =>
        have seen := selected_mem r
        have same : ((a++[q])++(p::ps).erase q).Perm (a++p::ps) := by
          rw [List.append_assoc,List.singleton_append]
          exact (List.perm_cons_erase seen).symm.append_left _
        simpa only [step,represented,Prod.fst,Prod.snd,show pick g (p::ps) a.head? = none from l,
          show pick g (p::ps) a.getLast? = some q from r] using same.append_right cs.flatten
      | none =>
        have same : ((p::ps)++(a++cs.flatten)).Perm ((a++p::ps)++cs.flatten) := by
          rw [← List.append_assoc]
          exact List.perm_append_comm.append_right _
        simpa only [step,represented,Prod.fst,Prod.snd,List.singleton_append,List.flatten_cons,
          show pick g (p::ps) a.head? = none from l,
          show pick g (p::ps) a.getLast? = none from r] using same

private theorem step_count (g : Adjacency) (s : Scan) : (step g s).2.2.length ≤ s.2.2.length+1 := by
  unfold step
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem scan_storage (g : Adjacency) (ps : List Key) (i n : Nat) (round : i ≤ n)
    (src : (Match.rosterCode ps).length ≤ n) :
    (scanCode ((step g)^[i] (start ps))).length ≤ storageCap n := by
  let s := (step g)^[i] (start ps)
  have same (j : Nat) : (represented ((step g)^[j] (start ps))).Perm ps := by
    induction j with
    | zero => cases ps <;> simp [start,represented]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (step_keeps g _).trans ih
  have count (j : Nat) : (((step g)^[j] (start ps)).2.2).length ≤ j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (step_count ..).trans (Nat.succ_le_succ ih)
  have perm := same i
  have total : (represented s).length ≤ n :=
    perm.length_eq.le.trans ((SizedListEncoding.length_le (encA := Match.keyCode) ps).trans src)
  have aCount : s.1.length ≤ n := by simp only [represented,List.length_append] at total; omega
  have pCount : s.2.1.length ≤ n := by simp only [represented,List.length_append] at total; omega
  have flatCount : s.2.2.flatten.length ≤ n := by simp only [represented,List.length_append] at total; omega
  have row (xs : List Key) (size : xs.length ≤ n) (sub : xs ⊆ represented s) :
      (Match.rosterCode xs).length ≤ n*(2*n+1) := by
    exact (length_encList_le Match.keyCode xs (fun _ hp =>
      (length_le_encList_of_mem Match.keyCode (perm.subset (sub hp))).trans src)).trans
      (Nat.mul_le_mul_right _ size)
  have aBits := row s.1 aCount (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
  have pBits := row s.2.1 pCount (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
  have each (xs : List Key) (hx : xs ∈ s.2.2) : (Match.rosterCode xs).length ≤ n*(2*n+1) := by
    have sub := List.sublist_flatten_of_mem hx
    exact row xs (sub.length_le.trans flatCount) (fun _ h => List.mem_append_right _ (sub.subset h))
  have doneBits : (Match.sidesCode s.2.2).length ≤ n*(2*(n*(2*n+1))+1) :=
    (length_encList_le Match.rosterCode _ each).trans
      (Nat.mul_le_mul_right _ ((count i).trans round))
  change (scanCode s).length ≤ storageCap n
  rw [scanCode,length_encPair,length_encPair,storageCap]
  omega

#print axioms scan_storage

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse
