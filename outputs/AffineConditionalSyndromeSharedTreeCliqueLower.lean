import AffineConditionalSyndromeSharedTreeClique

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree.Clique

open Cslib Cslib.BitString Turing.MultiTapeTM

set_option maxHeartbeats 1900000

structure Crossing (m k : Nat) (inside outside : Blocks) where
  left : Fin k ↪ Point m
  right : Fin k ↪ Point m
  left_mem : ∀ i, row (left i) ∈ inside
  right_mem : ∀ i, row (right i) ∈ outside
  separate : ∀ i j, left i ≠ right j

theorem balanced_crossing (n : Nat) (positive : 0 < n) {tree : Tree}
    (leaves : tree.blocks.Perm (blocks (3*n))) :
    ∃ node outside, Visit tree [] node outside ∧
      (node.blocks ++ outside).Perm (blocks (3*n)) ∧
      Nonempty (Crossing (3*n) n node.blocks outside) := by
  have total : tree.blocks.length = 3*n := leaves.length_eq.trans (blocks_length _)
  obtain ⟨node,outside,path,low,high⟩ := tree.balanced_visit n positive [] (by omega)
  have perm : (node.blocks ++ outside).Perm tree.blocks := by
    simpa only [List.append_nil] using path.partition
  have part := perm.trans leaves
  have count : node.blocks.length + outside.length = 3*n := by simpa using part.length_eq
  have enough : n ≤ outside.length := by omega
  have nd := List.nodup_append.mp (part.nodup_iff.mpr (blocks_nodup _))
  have left := vertices_card nd.1 (fun _ used => part.subset (List.mem_append_left _ used))
  have right := vertices_card nd.2.1 (fun _ used => part.subset (List.mem_append_right _ used))
  obtain ⟨a,ha⟩ := pick_vertices (low.trans_eq left.symm)
  obtain ⟨b,hb⟩ := pick_vertices (enough.trans_eq right.symm)
  refine ⟨node,outside,path,part,⟨⟨a,b,ha,hb,?_⟩⟩⟩
  intro i j same
  exact nd.2.2 _ (ha i) _ (hb j) (congrArg row same)

open scoped BigOperators

private def gridCode {m k : Nat} {inside outside : Blocks}
    (cut : Crossing m k inside outside) (flags : Fin k × Fin k → Bool) : Word (m*m) :=
  ∑ i, if flags i then column (cut.left i.1) (cut.right i.2) else 0

private theorem grid_read {m k : Nat} {inside outside : Blocks}
    (cut : Crossing m k inside outside) (flags : Fin k × Fin k → Bool) (i : Fin k × Fin k) :
    gridCode cut flags (finProdFinEquiv (cut.left i.1,cut.right i.2)) = flags i := by
  classical
  rw [gridCode,Finset.sum_apply,Finset.sum_eq_single i]
  · cases flags i <;> simp [Bool.zero_eq_false]
  · intro j _ neq
    have distinct : ¬ ((cut.left i.1 = cut.left j.1 ∧ cut.right i.2 = cut.right j.2) ∨
        (cut.left i.1 = cut.right j.2 ∧ cut.right i.2 = cut.left j.1)) := by
      rintro (⟨a,b⟩ | ⟨a,b⟩)
      · exact neq ((Prod.ext (cut.left.injective a) (cut.right.injective b)).symm)
      · exact cut.separate _ _ a
    by_cases h : flags j = true
    · rw [ite_eq_left h,column_at,decide_eq_false distinct]
      rfl
    · rw [ite_eq_right h]
      rfl
  · simp

theorem crossing_rank {m k : Nat} {inside outside : Blocks} (cut : Crossing m k inside outside) :
    k*k ≤ cutRank (span (m*m) inside.flatten) (span (m*m) outside.flatten) := by
  classical
  let both := span (m*m) inside.flatten ⊓ span (m*m) outside.flatten
  have generator (i : Fin k × Fin k) : column (cut.left i.1) (cut.right i.2) ∈ both := by
    have l : edge (cut.left i.1) (cut.right i.2) ∈ inside.flatten :=
      List.mem_flatten.mpr ⟨_,cut.left_mem _,row_edge ..⟩
    have r : edge (cut.left i.1) (cut.right i.2) ∈ outside.flatten := by
      rw [edge_comm (cut.left i.1) (cut.right i.2)]
      exact List.mem_flatten.mpr ⟨_,cut.right_mem _,row_edge ..⟩
    have wl := own_span (m*m) l
    have wr := own_span (m*m) r
    simp only [edge,ofList_ofFn] at wl wr
    exact ⟨wl,wr⟩
  have fits (flags : Fin k × Fin k → Bool) : gridCode cut flags ∈ both := by
    apply both.sum_mem
    intro i _
    split
    · exact generator i
    · exact both.zero_mem
  let zspace := submoduleZModIso (Fin (m*m)) both
  let embed (flags : Fin k × Fin k → Bool) : zspace :=
    ⟨toZModSpace _ (gridCode cut flags),toZModSpace_mem_submoduleZModIso.mpr (fits flags)⟩
  have distinct : Function.Injective embed := by
    intro f g eq
    have words := (toZModSpace (Fin (m*m))).injective (congrArg Subtype.val eq)
    funext i
    rw [← grid_read cut f i, ← grid_read cut g i, words]
  have card := Fintype.card_le_of_injective embed distinct
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥zspace),ZMod.card] at card
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp card

theorem every_tree_has_quadratic_cut {n : Nat} (positive : 0 < n) {tree : Tree}
    (leaves : tree.blocks.Perm (blocks (3*n))) :
    ∃ node outside, Visit tree [] node outside ∧
      n*n ≤ cutRank (span (zero (3*n)).length node.blocks.flatten)
        (span (zero (3*n)).length outside.flatten) := by
  obtain ⟨node,outside,path,_,⟨cut⟩⟩ := balanced_crossing n positive leaves
  have width : (zero (3*n)).length = (3*n)*(3*n) := by simp [zero]
  refine ⟨node,outside,path,?_⟩
  rw [width]
  exact crossing_rank cut

theorem crossing_capacity {m k cap : Nat} {tree : Tree} {outside : Blocks} {rows : Options}
    (pairing : Crossing m k tree.blocks outside)
    (legal : (tree.blocks ++ outside).Perm (blocks m))
    (ok : tree.table cap (zero m) outside = some rows) :
    2^k ≤ cap := by
  have width : (zero m).length = m*m := by simp [zero]
  let code' (flags : Fin k → Bool) :=
    ofList (zero m).length (List.ofFn (code pairing.left pairing.right flags))
  have view (flags : Fin k → Bool) :
      List.ofFn (code' flags) = List.ofFn (code pairing.left pairing.right flags) :=
    ofFn_ofList (by simpa using width.symm)
  have inj : Function.Injective code' := by
    intro a b same
    apply code_injective pairing.left pairing.right pairing.separate
    apply List.ofFn_injective
    rw [← view a,← view b,same]
  have inLeft (flags : Fin k → Bool) : code' flags ∈ choices (zero m).length tree.blocks := by
    unfold code'
    rw [width,ofList_ofFn]
    exact code_choices pairing.left pairing.right pairing.left_mem
      (fun _ used => legal.subset (List.mem_append_left _ used)) flags
  have inRight (flags : Fin k → Bool) :
      code' flags + ofList (zero m).length (zero m) ∈ span (zero m).length outside.flatten := by
    unfold code'
    rw [width,ofList_ofFn]
    simp only [zero,ofList_ofFn,add_zero]
    rw [code_comm pairing.left pairing.right]
    exact choices_span (code_choices pairing.right pairing.left pairing.right_mem
      (fun _ used => legal.subset (List.mem_append_right _ used)) flags)
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    (table_has_capacity ok code' inj inLeft inRight)

theorem every_tree_declines {n cap : Nat} (positive : 0 < n) (small : cap < 2^n)
    {tree : Tree} (leaves : tree.blocks.Perm (blocks (3*n))) :
    tree.attempt cap (zero (3*n)) = none := by
  unfold Tree.attempt
  cases run : tree.table cap (zero (3*n)) [] with
  | none => rfl
  | some rows =>
    obtain ⟨node,outside,path,legal,⟨pairing⟩⟩ := balanced_crossing n positive leaves
    obtain ⟨kept,hit⟩ := path.table_exists run
    exact (Nat.not_le_of_gt small (crossing_capacity pairing legal hit)).elim

theorem every_tree_rank {n k : Nat} (positive : 0 < n) {tree : Tree}
    (leaves : tree.blocks.Perm (blocks (3*n)))
    (admitted : tree.bounded k (zero (3*n)).length []) : n ≤ k := by
  by_contra! small
  have comparison : 2^k < 2^n := Nat.pow_lt_pow_right (by decide : 1 < 2) small
  have decline := every_tree_declines positive comparison leaves
  obtain ⟨bit,hit⟩ := tree.attempt_within_bound (cap := 2^k) le_rfl admitted
  rw [decline] at hit
  contradiction

theorem encoding_bound (m : Nat) :
    (encInstance (zero m,blocks m)).length ≤
      2*(m*m)+1 + m*(2*((m+1)*(2*(m*m)+1))+1) := by
  have perRow (u : Point m) : (encOptions (row u)).length ≤ (m+1)*(2*(m*m)+1) := by
    have w (x : Bits) (hx : x ∈ row u) : (encBits x).length ≤ m*m := by
      change x ∈ zero m :: List.ofFn (edge u) at hx
      rcases List.mem_cons.mp hx with rfl | later
      · simp [zero]
      · obtain ⟨v,rfl⟩ := List.mem_ofFn.mp later
        simp [edge]
    simpa only [row,List.length_cons,List.length_ofFn,Nat.succ_eq_add_one] using
      (length_encList_le encBits (row u) w)
  have enc : (encBlocks (blocks m)).length ≤ m*(2*((m+1)*(2*(m*m)+1))+1) := by
    have bound := length_encList_le encOptions (blocks m) (fun x hx => by
      obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hx
      exact perRow u)
    simpa only [blocks_length] using bound
  change (encPair encBits encBlocks (zero m,blocks m)).length ≤ _
  rw [length_encPair]
  simpa [zero,encBits_apply] using Nat.add_le_add_left enc (2*(m*m)+1)

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree.Clique
