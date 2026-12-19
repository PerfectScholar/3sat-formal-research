import ResidualNAEQuadraticCliqueSymmetricPairExceptionPacking

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet

open Cslib Turing.MultiTapeTM

set_option maxHeartbeats 700000

abbrev encKeys := encList encKey
abbrev encState := encPair encKeys (encList encKeys)

def packingCap (n : Nat) : Nat :=
  2*(n*(2*n+1))+1 + n*(2*(6*(2*n+1))+1)

private structure Storage (xs : List Key) (s : State) (round : Nat) : Prop where
  left_subset : s.1 ⊆ xs
  left_count : s.1.length ≤ xs.length
  blocks : ∀ b ∈ s.2, b ⊆ xs ∧ b.length ≤ 6
  count : s.2.length ≤ round

private theorem storage_step {es : List Coupling} {xs : List Key} {s : State} {n : Nat}
    (old : Storage xs s n) : Storage xs (harvest es s) (n+1) := by
  cases h : obstruction es s.1 with
  | none =>
    simp only [harvest,h,Option.elim_none]
    exact ⟨old.left_subset,old.left_count,old.blocks,old.count.trans (Nat.le_succ _)⟩
  | some b =>
    obtain ⟨sub,bad⟩ := obstruction_sound h
    simp only [harvest,h,Option.elim_some]
    refine ⟨fun _ h => old.left_subset (remain_mem.mp h).1,
      List.filter_sublist.length_le.trans old.left_count,?_,Nat.add_le_add_right old.count 1⟩
    intro c h
    rcases List.mem_cons.mp h with rfl | hb
    · exact ⟨fun _ mem => old.left_subset (sub mem),bad.size⟩
    · exact old.blocks c hb

private theorem reached (es : List Coupling) (xs : List Key) (i : Nat) :
    Storage xs ((harvest es)^[i] (xs,[])) i := by
  induction i with
  | zero => exact ⟨fun _ h => h,le_rfl,by simp,le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact storage_step ih

theorem storage_reachable (es : List Coupling) (xs : List Key) (i n : Nat)
    (hi : i ≤ xs.length) (width : (encKeys xs).length ≤ n) :
    (encState ((harvest es)^[i] (xs,[]))).length ≤ packingCap n := by
  let s := (harvest es)^[i] (xs,[])
  have stores := reached es xs i
  have lengthInput : xs.length ≤ n := (SizedListEncoding.length_le (encA := encKey) xs).trans width
  have rowBits (p : Key) (hp : p ∈ xs) : (encKey p).length ≤ n :=
    (length_le_encList_of_mem encKey hp).trans width
  have l : (encKeys s.1).length ≤ n*(2*n+1) :=
    (length_encList_le encKey s.1 (fun p hp => rowBits p (stores.left_subset hp))).trans
      (Nat.mul_le_mul_right _ (stores.left_count.trans lengthInput))
  have a (b : List Key) (h : b ∈ s.2) : (encKeys b).length ≤ 6*(2*n+1) := by
    obtain ⟨sub,size⟩ := stores.blocks b h
    exact (length_encList_le encKey b (fun p hp => rowBits p (sub hp))).trans (Nat.mul_le_mul_right _ size)
  have rs : (encList encKeys s.2).length ≤ n*(2*(6*(2*n+1))+1) :=
    (length_encList_le encKeys s.2 a).trans (Nat.mul_le_mul_right _ (stores.count.trans (hi.trans lengthInput)))
  change (encState s).length ≤ packingCap n
  rw [encState,length_encPair,packingCap]
  omega

#print axioms storage_reachable

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet
