import ResidualNAEQuadraticCliqueSymmetricPairUniformFrontier
import ResidualNAEQuadraticCliqueSymmetricPairExceptionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform

open Cslib Turing.MultiTapeTM

set_option maxHeartbeats 950000

abbrev encLayer := encList encKeys
abbrev encFrontier := encPair (encOption encKeys) encLayer

def frontierCap (n : Nat) : Nat :=
  2*(n*(2*n+1)+1)+1 + n*(2*(n*(2*n+1))+1)

private def Row (ps ds : List Key) : Prop :=
  ds ⊆ ps ∧ ds.length ≤ ps.length

private structure Stored (cap : Nat) (ps : List Key) (s : Frontier) : Prop where
  width : s.2.length ≤ max 1 cap
  queued : ∀ ds ∈ s.2, Row ps ds
  done : ∀ ds, s.1 = some ds → Row ps ds

private theorem row_extend (ps ds : List Key) (p : Key) : Row ps (extend ps ds p) :=
  ⟨List.filter_sublist.subset,List.filter_sublist.length_le⟩

private theorem stored_next {cap : Nat} {es : List Coupling} {ps : List Key} {s : Frontier}
    (h : Stored cap ps s) : Stored cap ps (advance cap es ps s) := by
  cases old : s.1 with
  | some d => rwa [advance_fixed old]
  | none =>
    have width := advance_within_cap cap es ps s h.width
    cases ans : found (review es ps s.2) with
    | some d =>
      refine ⟨width,?_,?_⟩
      · simp [advance,old,ans]
      · intro q seen
        have eq : some d = some q := by simpa [advance,old,ans] using seen
        obtain rfl := Option.some.inj eq
        exact h.queued d (found_sound ans).1
    | none =>
      refine ⟨width,?_,?_⟩
      · intro d seen
        have pick : d ∈ keep cap (grow ps (review es ps s.2)) := by
          simpa [advance,old,ans] using seen
        have inGrow : d ∈ grow ps (review es ps s.2) := by
          unfold keep at pick
          split at pick
          · exact pick
          · cases pick
        obtain ⟨p,_,b,_,q,_,rfl⟩ := grow_mem.mp inGrow
        exact row_extend ps p q
      · intro d hit
        simp [advance,old,ans] at hit

private theorem stored_iterate (cap : Nat) (es : List Coupling) (ps : List Key) (i : Nat) :
    Stored cap ps ((advance cap es ps)^[i] start) := by
  induction i with
  | zero => exact ⟨Nat.le_max_left ..,by simp [start,Row],by simp [start]⟩
  | succ i h =>
    rw [Function.iterate_succ_apply']
    exact stored_next h

theorem frontier_storage (cap : Nat) (es : List Coupling) (ps : List Key) (i n : Nat)
    (hc : cap ≤ n) (hn : 1 ≤ n) (size : (encKeys ps).length ≤ n) :
    (encFrontier ((advance cap es ps)^[i] start)).length ≤ frontierCap n := by
  let s := (advance cap es ps)^[i] start
  have inv := stored_iterate cap es ps i
  have ct : ps.length ≤ n := (SizedListEncoding.length_le (encA := encKey) ps).trans size
  have row {ds : List Key} (h : Row ps ds) : (encKeys ds).length ≤ n*(2*n+1) := by
    exact (length_encList_le encKey ds (fun p hp =>
      (length_le_encList_of_mem encKey (h.1 hp)).trans size)).trans (Nat.mul_le_mul_right _ (h.2.trans ct))
  have lengthQueue : (encLayer s.2).length ≤ n*(2*(n*(2*n+1))+1) :=
    (length_encList_le encKeys s.2 (fun d hd => row (inv.queued d hd))).trans
      (Nat.mul_le_mul_right _ (inv.width.trans (max_le hn hc)))
  have lengthDone : ((encOption encKeys) s.1).length ≤ n*(2*n+1)+1 := by
    cases h : s.1 with
    | none => simp [encOption_none]
    | some ds =>
      rw [encOption_some,List.length_cons]
      exact Nat.add_le_add_right (row (inv.done ds h)) 1
  change (encFrontier s).length ≤ frontierCap n
  rw [encFrontier,length_encPair,frontierCap]
  omega

#print axioms frontier_storage

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform
