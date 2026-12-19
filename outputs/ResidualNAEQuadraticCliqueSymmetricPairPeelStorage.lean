import ResidualNAEQuadraticCliqueSymmetricPairPeel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit.Peel

open Cslib Turing.MultiTapeTM

set_option maxHeartbeats 2100000

abbrev encState := encPair (encList encCoupling) (encList encKey)

def storageCap (n : Nat) : Nat :=
  2*(2*n)*(2*(7*n+4)+1)+1+n*(2*n+1)

private def RowFits (n : Nat) (r : Coupling) : Prop :=
  (encNat r.1.1).length ≤ n ∧ (encNat r.1.2).length ≤ n ∧ (encIntBin r.2).length ≤ n+1

private structure Bounds (initial current : State) (round : Nat) : Prop where
  subset : current.2 ⊆ initial.2
  pair_count : current.2.length ≤ initial.2.length
  row_count : current.1.length ≤ initial.1.length + round
  row_fit : ∀ r ∈ current.1, RowFits (encState initial).length r

private theorem row_key_width (s : State) {r : Coupling} (h : r ∈ s.1) :
    (encKey r.1).length ≤ (encState s).length :=
  (length_le_encPair_left encKey encIntBin r).trans
    ((length_le_encList_of_mem encCoupling h).trans (length_le_encPair_left ..))

private theorem roster_key_width (s : State) {p : Key} (h : p ∈ s.2) :
    (encKey p).length ≤ (encState s).length :=
  (length_le_encList_of_mem encKey h).trans (length_le_encPair_right ..)

private theorem initial_bounds (s : State) : Bounds s s 0 where
  subset := fun _ h => h
  pair_count := le_rfl
  row_count := le_rfl
  row_fit := fun r h => by
    have key := row_key_width s h
    have weight : (encIntBin r.2).length ≤ (encState s).length :=
      (length_le_encPair_right encKey encIntBin r).trans
        ((length_le_encList_of_mem encCoupling h).trans (length_le_encPair_left ..))
    exact ⟨(length_le_encPair_left encNat encNat r.1).trans key,
      (length_le_encPair_right encNat encNat r.1).trans key,weight.trans (Nat.le_succ _)⟩

private theorem lookup_width {initial s : State} {j : Nat} (bound : Bounds initial s j) (p : Key) :
    (encIntBin (lock s.1 p)).length ≤ (encState initial).length + 1 := by
  unfold lock TwoClasses.lookupWeight
  cases found : s.1.find? (fun r => r.1 == edge p.1 p.2) with
  | none =>
    simp only [Option.map_none,Option.getD_none,length_encIntBin,Int.natAbs_zero,Nat.size_zero,zero_add]
    omega
  | some r => exact (bound.row_fit r (List.mem_of_find?_eq_some found)).2.2

private theorem shrink_weight {old new : Int} (more : old ≤ new) (below : new ≤ 0) :
    (encIntBin new).length ≤ (encIntBin old).length := by
  have old_neg : old ≤ 0 := more.trans below
  have cmp : (new.natAbs : Int) ≤ old.natAbs := by
    rw [Int.ofNat_natAbs_of_nonpos below,Int.ofNat_natAbs_of_nonpos old_neg]
    omega
  rw [length_encIntBin,length_encIntBin]
  exact Nat.add_le_add_right (Nat.size_le_size (by exact_mod_cast cmp)) 1

private theorem next_bounds {initial s out : State} {j : Nat} (bound : Bounds initial s j)
    (hit : next s = some out) : Bounds initial out (j+1) := by
  obtain ⟨root,seen,branch,_,m,_,_,_,nonneg,paid,rfl⟩ := next_data hit
  let new := lock s.1 root+m/2
  let n := (encState initial).length
  have names := roster_key_width initial (bound.subset seen)
  have left := (length_le_encPair_left encNat encNat root).trans names
  have right := (length_le_encPair_right encNat encNat root).trans names
  have width : (encIntBin new).length ≤ n+1 :=
    (shrink_weight (by omega) paid).trans
      (lookup_width bound root)
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact bound.subset seen
    · exact bound.subset (List.erase_subset ((List.mem_filter.mp h).1))
  · have sub : List.Sublist (root :: without (s.2.erase root) branch) (root :: s.2.erase root) :=
      List.Sublist.cons_cons root List.filter_sublist
    exact sub.length_le.trans ((List.perm_cons_erase seen).length_eq.symm.le.trans bound.pair_count)
  · change s.1.length+1 ≤ initial.1.length+(j+1)
    have count := bound.row_count
    omega
  · intro r hr
    rcases List.mem_cons.mp hr with same | old
    · subst r
      unfold RowFits uniformRow
      change (encNat (edge root.1 root.2).1).length ≤ n ∧
        (encNat (edge root.1 root.2).2).length ≤ n ∧ (encIntBin new).length ≤ n+1
      unfold edge
      split
      · exact ⟨left,right,width⟩
      · exact ⟨right,left,width⟩
    · exact bound.row_fit r old

private theorem iterate_bounds (s : State) (i : Nat) : Bounds s (step^[i] s) i := by
  induction i with
  | zero => exact initial_bounds s
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    cases h : next (step^[i] s) with
    | none =>
      simp only [step,h,Option.getD_none]
      exact ⟨ih.subset,ih.pair_count,ih.row_count.trans (by omega),ih.row_fit⟩
    | some out => simpa only [step,h,Option.getD_some] using next_bounds ih h

theorem storage_reachable (s : State) (i : Nat) (hi : i ≤ s.2.length) :
    (encState (step^[i] s)).length ≤ storageCap (encState s).length := by
  let cur := step^[i] s
  let n := (encState s).length
  have inv := iterate_bounds s i
  have pairs_count : s.2.length ≤ n := (SizedListEncoding.length_le (encA := encKey) s.2).trans
    (length_le_encPair_right ..)
  have rows_count : s.1.length ≤ n := (SizedListEncoding.length_le (encA := encCoupling) s.1).trans
    (length_le_encPair_left ..)
  have rn : cur.1.length ≤ 2*n :=
    inv.row_count.trans (by have h := hi.trans pairs_count; omega)
  have pn : cur.2.length ≤ n := inv.pair_count.trans pairs_count
  have fit (r : Coupling) (h : r ∈ cur.1) : (encCoupling r).length ≤ 7*n+4 := by
    have ⟨l,rgt,w⟩ := inv.row_fit r h
    rw [encCoupling,length_encPair,encKey,length_encPair]
    omega
  have fitKey (p : Key) (h : p ∈ cur.2) : (encKey p).length ≤ n :=
    roster_key_width s (inv.subset h)
  have rs := (length_encList_le encCoupling cur.1 fit).trans (Nat.mul_le_mul_right _ rn)
  have ps := (length_encList_le encKey cur.2 fitKey).trans (Nat.mul_le_mul_right _ pn)
  change (encPair (encList encCoupling) (encList encKey) cur).length ≤ storageCap n
  rw [length_encPair,storageCap]
  simp only [Nat.mul_assoc] at rs ps ⊢
  omega

theorem next_shrinks {s out : State} (hit : next s = some out) : out.2.length < s.2.length := by
  obtain ⟨root,seen,branch,chosen,m,_,_,nonempty,_,_,rfl⟩ := next_data hit
  have someVertex : ∃ p ∈ branch, p ∈ s.2.erase root := by
    cases branch with
    | nil => exact (nonempty rfl).elim
    | cons p tail =>
      refine ⟨p,List.mem_cons_self,?_⟩
      obtain ⟨k,_,eq⟩ := List.mem_map.mp chosen
      have inside : p ∈ p :: tail := List.mem_cons_self
      rw [← eq] at inside
      exact (List.mem_filter.mp inside).1
  obtain ⟨p,inside,seenTail⟩ := someVertex
  have shorter : (without (s.2.erase root) branch).length < (s.2.erase root).length := by
    have weak : (without (s.2.erase root) branch).length ≤ (s.2.erase root).length :=
      List.filter_sublist.length_le
    by_contra h
    have same : ((s.2.erase root).filter (fun p => !branch.contains p)).length =
        (s.2.erase root).length := by
      change (without (s.2.erase root) branch).length = _
      omega
    have kept := (List.length_filter_eq_length_iff.mp same) p seenTail
    rw [List.contains_iff_mem.mpr inside] at kept
    cases kept
  have length := (List.perm_cons_erase seen).length_eq
  change (without (s.2.erase root) branch).length + 1 < s.2.length
  simp only [List.length_cons] at length
  omega

theorem close_fixed (s : State) : next (close s) = none := by
  have stops (n : Nat) (s : State) (size : s.2.length ≤ n) : next (step^[n] s) = none := by
    induction n generalizing s with
    | zero =>
      change next s = none
      cases h : next s with
      | none => rfl
      | some out => exact (by have small := next_shrinks h; omega : False).elim
    | succ n ih =>
      cases h : next s with
      | none =>
        rw [Function.iterate_fixed (show step s = s from by simp [step,h])]
        exact h
      | some out =>
        rw [Function.iterate_succ_apply,show step s = out from by simp [step,h]]
        exact ih out (by have small := next_shrinks h; omega)
  exact stops _ s le_rfl

#print axioms storage_reachable
#print axioms next_shrinks
#print axioms close_fixed

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit.Peel
