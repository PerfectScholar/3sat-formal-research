import AffineConditionalSyndromeSharedTree

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree

open Turing.MultiTapeTM

abbrev Instruction := Option Options × Blocks
abbrev Tape := List Instruction
abbrev Stack := List (Option Options)
abbrev encInstruction := encPair (encOption encOptions) encBlocks
abbrev encTape := encList encInstruction

def Instruction.merge (p : Params) (outside : Blocks) (stack : Stack) : Option Options :=
  (stack.tail.headD none).bind fun left =>
    (stack.headD none).bind fun right => limit p.1 p.2 left right outside

def Instruction.perform (p : Params) (stack : Stack) (op : Instruction) : Stack :=
  match op.1 with
  | some row => limit p.1 p.2 [zeroWord p.2] row op.2 :: stack
  | none => Instruction.merge p op.2 stack :: stack.tail.tail

def Tree.emit (outside : Blocks) : Tree → Tape
  | .leaf row => [(some row,outside)]
  | .fork left right =>
    left.emit (right.blocks ++ outside) ++ right.emit (left.blocks ++ outside) ++ [(none,outside)]

theorem Tree.emit_fold (tree : Tree) (p : Params) (outside : Blocks) (stack : Stack) :
    (tree.emit outside).foldl (Instruction.perform p) stack =
      tree.table p.1 p.2 outside :: stack := by
  induction tree generalizing outside stack with
  | leaf row => rfl
  | fork left right ihl ihr =>
    simp only [Tree.emit,List.foldl_append,ihl,ihr,List.foldl_cons,List.foldl_nil]
    rfl

theorem Tree.emit_count (tree : Tree) (outside : Blocks) :
    (tree.emit outside).length + 1 = 2 * tree.blocks.length := by
  induction tree generalizing outside with
  | leaf row => rfl
  | fork left right ihl ihr =>
    have leftCount := ihl (right.blocks ++ outside)
    have rightCount := ihr (left.blocks ++ outside)
    simp only [Tree.emit,Tree.blocks,List.length_append,List.length_singleton]
    omega

private theorem blocksSize_append (a b : Blocks) :
    (encBlocks (a ++ b)).length = (encBlocks a).length + (encBlocks b).length := by
  change (((a ++ b).flatMap (frame ∘ encOptions))).length =
    (a.flatMap (frame ∘ encOptions)).length + (b.flatMap (frame ∘ encOptions)).length
  rw [List.flatMap_append,List.length_append]

theorem Tree.instruction_size (tree : Tree) (outside : Blocks) (op : Instruction)
    (used : op ∈ tree.emit outside) :
    (encInstruction op).length ≤ 2 * ((encBlocks tree.blocks).length + (encBlocks outside).length) + 3 := by
  induction tree generalizing outside with
  | leaf row =>
    have same : op = (some row,outside) := List.mem_singleton.mp used
    subst op
    simp only [Tree.blocks,encInstruction,length_encPair,encOption_some,List.length_cons,
      encList_cons,List.length_append,length_frame,encList_nil]
    omega
  | fork left right ihl ihr =>
    simp only [Tree.emit,List.mem_append,List.mem_singleton] at used
    simp only [Tree.blocks,blocksSize_append]
    rcases used with (inLeft | inRight) | rfl
    · have h := ihl (right.blocks ++ outside) inLeft
      rw [blocksSize_append] at h
      omega
    · have h := ihr (left.blocks ++ outside) inRight
      rw [blocksSize_append] at h
      omega
    · simp only [encInstruction,length_encPair,encOption_none,List.length_nil]
      omega

theorem Tree.emit_size (tree : Tree) (outside : Blocks) :
    (encTape (tree.emit outside)).length ≤
      (2 * tree.blocks.length) *
        (4 * ((encBlocks tree.blocks).length + (encBlocks outside).length) + 7) := by
  have size := length_encList_le encInstruction (tree.emit outside) (tree.instruction_size outside)
  have count := tree.emit_count outside
  exact size.trans (Nat.mul_le_mul (by omega) (by omega))

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree
