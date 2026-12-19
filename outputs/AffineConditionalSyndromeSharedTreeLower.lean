import AffineConditionalSyndromeSharedTree

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree

open Cslib Cslib.BitString

set_option maxHeartbeats 1250000

/-- The second block list is the actual outside accumulated down the binary tree. -/
inductive Visit : Tree → Blocks → Tree → Blocks → Prop
  | here (t o) : Visit t o t o
  | left {l r o t u} : Visit l (r.blocks ++ o) t u → Visit (.fork l r) o t u
  | right {l r o t u} : Visit r (l.blocks ++ o) t u → Visit (.fork l r) o t u

theorem Visit.partition {tree node : Tree} {outside outer : Blocks}
    (path : Visit tree outer node outside) :
    (node.blocks ++ outside).Perm (tree.blocks ++ outer) := by
  induction path with
  | here => rfl
  | left _ ih => simpa only [Tree.blocks,List.append_assoc] using ih
  | @right l r o t u _ ih =>
    have move : ((r.blocks ++ l.blocks) ++ o).Perm ((l.blocks ++ r.blocks) ++ o) :=
      (List.perm_append_comm (l₁ := r.blocks) (l₂ := l.blocks)).append_right o
    have path : (t.blocks ++ u).Perm ((r.blocks ++ l.blocks) ++ o) := by
      simpa only [List.append_assoc] using ih
    exact path.trans move

theorem Visit.table_exists {cap : Nat} {target : Bits} {tree node : Tree} {outside outer : Blocks}
    (path : Visit tree outer node outside) {rows : Options}
    (ok : tree.table cap target outer = some rows) :
    ∃ kept, node.table cap target outside = some kept := by
  induction path generalizing rows with
  | here => exact ⟨rows,ok⟩
  | @left l r o t u _ ih =>
    cases h : l.table cap target (r.blocks ++ o) with
    | none => simp [Tree.table,h] at ok
    | some kept => exact ih h
  | @right l r o t u _ ih =>
    cases a : l.table cap target (r.blocks ++ o) with
    | none => simp [Tree.table,a] at ok
    | some x =>
      cases h : r.table cap target (l.blocks ++ o) with
      | none => simp [Tree.table,a,h] at ok
      | some kept => exact ih h

theorem Tree.balanced_visit (n : Nat) (positive : 0 < n) (tree : Tree) (outer : Blocks)
    (enough : n ≤ tree.blocks.length) :
    ∃ node outside, Visit tree outer node outside ∧
      n ≤ node.blocks.length ∧ node.blocks.length ≤ 2*n := by
  induction tree generalizing outer with
  | leaf row => exact ⟨_,_,Visit.here ..,enough,by simp [Tree.blocks]; omega⟩
  | fork left right ihl ihr =>
    by_cases small : (Tree.fork left right).blocks.length ≤ 2*n
    · exact ⟨_,_,Visit.here ..,enough,small⟩
    · have large : 2*n < left.blocks.length + right.blocks.length := by
        simpa only [Tree.blocks,List.length_append,not_le] using small
      by_cases hl : n ≤ left.blocks.length
      · obtain ⟨node,outside,path,a,b⟩ := ihl (right.blocks ++ outer) hl
        exact ⟨node,outside,Visit.left path,a,b⟩
      · have hr : n ≤ right.blocks.length := by omega
        obtain ⟨node,outside,path,a,b⟩ := ihr (left.blocks ++ outer) hr
        exact ⟨node,outside,Visit.right path,a,b⟩

/-- Explicit tables must have at least one stored word for every distinguishable live sum. -/
theorem table_has_capacity {cap : Nat} {target : Bits} {outside : Blocks}
    {tree : Tree} {rows : Options} (ok : tree.table cap target outside = some rows)
    {K : Type} [Fintype K] (code : K → Word target.length) (inj : Function.Injective code)
    (formed : ∀ i, code i ∈ choices target.length tree.blocks)
    (completable : ∀ i, code i + ofList target.length target ∈ span target.length outside.flatten) :
    Fintype.card K ≤ cap := by
  classical
  obtain ⟨correct,small,width⟩ := Tree.table_exact ok
  have seen (i : K) : List.ofFn (code i) ∈ rows := by
    obtain ⟨x,used,read⟩ := (correct (code i)).mpr ⟨formed i,completable i⟩
    rw [← read,ofFn_ofList (width x used)]
    exact used
  let pick (i : K) : ↥rows.toFinset := ⟨_,List.mem_toFinset.mpr (seen i)⟩
  have unique : Function.Injective pick := by
    intro i j eq
    exact inj (List.ofFn_injective (congrArg Subtype.val eq))
  apply (Fintype.card_le_of_injective pick unique).trans
  rw [Fintype.card_coe]
  exact (List.toFinset_card_le _).trans small

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree
