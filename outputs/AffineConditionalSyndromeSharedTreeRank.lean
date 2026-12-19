import AffineConditionalSyndromeSharedTreeNative
import AffineConditionalSyndromeSharedCutAdmissionNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree

open Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1000000

def Tree.cuts (target : Bits) (outside : Blocks) : Tree → List SharedCut.Cut
  | .leaf row => [(target,[row],outside)]
  | .fork left right =>
    left.cuts target (right.blocks ++ outside) ++
      right.cuts target (left.blocks ++ outside) ++
      [(target,left.blocks ++ right.blocks,outside)]

def checkRanks (k : Nat) (cuts : List SharedCut.Cut) : Bool :=
  cuts.all (fun q => decide (SharedCut.overlap q ≤ k))

theorem Tree.checkRanks_exact {target : Bits} {outside : Blocks} {tree : Tree} (k : Nat)
    (wide : SharedCut.Width (target,tree.blocks,outside)) :
    checkRanks k (tree.cuts target outside) = true ↔ tree.bounded k target.length outside := by
  induction tree generalizing outside with
  | leaf row =>
    rw [show checkRanks k ((Tree.leaf row).cuts target outside) = true ↔
      SharedCut.overlap (target,[row],outside) ≤ k from by simp [Tree.cuts,checkRanks]]
    have rank := SharedCut.overlap_exact wide
    simpa only [Tree.blocks,Tree.bounded,List.flatten_singleton] using
      Iff.of_eq (congrArg (· ≤ k) rank)
  | fork left right ihl ihr =>
    have wl : SharedCut.Width (target,left.blocks,right.blocks ++ outside) := by
      simpa only [SharedCut.Width,Tree.blocks,List.append_assoc] using wide
    have wr : SharedCut.Width (target,right.blocks,left.blocks ++ outside) := by
      intro v used
      apply wide
      simpa only [Tree.blocks,List.flatten_append,List.mem_append,or_assoc,or_left_comm] using used
    have rank := SharedCut.overlap_exact wide
    change SharedCut.overlap (target,left.blocks ++ right.blocks,outside) =
      cutRank (span target.length (left.blocks ++ right.blocks).flatten)
        (span target.length outside.flatten) at rank
    have l := ihl wl
    have r := ihr wr
    simp only [checkRanks] at l r
    simp only [checkRanks,Tree.cuts,List.all_append,List.all_cons,List.all_nil,Bool.and_true,
      Bool.and_eq_true,decide_eq_true_eq,l,r,Tree.bounded]
    change (_ ∧ _) ∧ SharedCut.overlap (target,left.blocks ++ right.blocks,outside) ≤ k ↔ _
    rw [rank]
    tauto

private abbrev K := encPair encBits (encPair encBlocks encBlocks)

theorem checkRanks_poly :
    ComputableInPolyTime (fun q : Nat × List SharedCut.Cut => checkRanks q.1 q.2)
      (encPair encUnary (encList K)) encBool :=
  allWithInput (test := fun (q : Nat × List SharedCut.Cut) s => decide (SharedCut.overlap s ≤ q.1))
    (snd encUnary (encList K))
    (unary_le' (SharedCut.overlap_poly.comp (snd (encPair encUnary (encList K)) K))
      (fst (encPair encUnary (encList K)) K).fst')

private theorem encoding_append (a b : Blocks) :
    (encBlocks (a ++ b)).length = (encBlocks a).length + (encBlocks b).length := by
  change (((a ++ b).flatMap (frame ∘ encOptions))).length =
    (a.flatMap (frame ∘ encOptions)).length + (b.flatMap (frame ∘ encOptions)).length
  rw [List.flatMap_append,List.length_append]

theorem Tree.cut_mass {target : Bits} {outside : Blocks} {tree : Tree} {q : SharedCut.Cut}
    (used : q ∈ tree.cuts target outside) :
    q.1 = target ∧ (encBlocks q.2.1).length + (encBlocks q.2.2).length =
      (encBlocks tree.blocks).length + (encBlocks outside).length := by
  induction tree generalizing outside with
  | leaf row =>
    have h : q = (target,[row],outside) := List.mem_singleton.mp used
    subst q
    exact ⟨rfl,rfl⟩
  | fork left right ihl ihr =>
    simp only [Tree.cuts,List.mem_append,List.mem_singleton] at used
    rcases used with (l | r) | rfl
    · obtain ⟨t,size⟩ := ihl l
      rw [encoding_append] at size
      simp only [Tree.blocks,encoding_append]
      exact ⟨t,by omega⟩
    · obtain ⟨t,size⟩ := ihr r
      rw [encoding_append] at size
      simp only [Tree.blocks,encoding_append]
      exact ⟨t,by omega⟩
    · exact ⟨rfl,rfl⟩

theorem Tree.cut_count (tree : Tree) (target : Bits) (outside : Blocks) :
    (tree.cuts target outside).length = (tree.emit outside).length := by
  induction tree generalizing outside with
  | leaf _ => rfl
  | fork left right ihl ihr =>
    simp only [Tree.cuts,Tree.emit,List.length_append,List.length_singleton,ihl,ihr]

theorem Tree.cuts_size (tree : Tree) (target : Bits) (outside : Blocks) :
    (encList K (tree.cuts target outside)).length ≤
      (2 * tree.blocks.length) *
        (4 * target.length + 4 * ((encBlocks tree.blocks).length + (encBlocks outside).length) + 5) := by
  let mass := (encBlocks tree.blocks).length + (encBlocks outside).length
  have perCut (q : SharedCut.Cut) (used : q ∈ tree.cuts target outside) :
      (K q).length ≤ 2 * target.length + 2*mass + 2 := by
    obtain ⟨read,size⟩ := Tree.cut_mass used
    simp only [K,length_encPair,encBits_apply,read]
    change 2*target.length+1+(2*(encBlocks q.2.1).length+1+(encBlocks q.2.2).length) ≤ _
    change (encBlocks q.2.1).length + (encBlocks q.2.2).length = mass at size
    omega
  have size := length_encList_le K _ perCut
  have counted := tree.cut_count target outside
  have emitted := tree.emit_count outside
  exact size.trans (Nat.mul_le_mul (by omega) (by omega))

theorem join_candidate_bound {cap m : Nat} {left right : Options}
    (l : left.length ≤ cap) (r : right.length ≤ cap) :
    (combine m left right).length ≤ cap * cap := by
  have count (ys : Options) : (combine m left ys).length = ys.length * left.length := by
    induction ys with
    | nil => simp [combine]
    | cons row rows ih =>
      simpa [combine,List.flatMap_cons,Nat.succ_mul,Nat.add_comm] using
        congrArg (left.length + ·) ih
  rw [count]
  exact Nat.mul_le_mul r l

def adaptive (q : Bits × Tape) : Option Bool :=
  execute ((((encTape q.2).length+1),q.1),q.2)

theorem adaptive_poly : ComputableInPolyTime adaptive (encPair encBits encTape) (encOption encBool) := by
  let tape := snd encBits encTape
  let cap := unary_add' ((encoding_length encTape).comp tape) (const 1)
  exact execute_poly.comp ((cap.prod (fst encBits encTape)).prod tape)

theorem Tree.adaptive_sound {target : Bits} {tree : Tree} {bit : Bool}
    (out : adaptive (target,tree.emit []) = some bit) :
    bit = true ↔ RePair.HasSum (target,tree.blocks) := by
  unfold adaptive at out
  exact Tree.attempt_sound ((execute_tree _ tree).symm ▸ out)

theorem Tree.adaptive_total_log {target : Bits} {tree : Tree}
    (bounded : tree.bounded (Nat.log 2 ((encTape (tree.emit [])).length+1)) target.length []) :
    ∃ bit, adaptive (target,tree.emit []) = some bit := by
  unfold adaptive
  rw [execute_tree]
  exact Tree.attempt_within_bound (Nat.pow_log_le_self 2 (by omega)) bounded

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree
