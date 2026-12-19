import ResidualPairClauseCycleMenus

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1700000

theorem triangle_labels (region : Nat) (c : Clause Nat) : labels (triangle region c) = c.take 3 := by
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩ <;> rfl

theorem feed_labels (i j : Nat) (l : L) :
    labels (localSlots (feed j l) i) = [l,neg (positive j),neg (relay j)] := rfl

theorem labels_local_scope {b : ClauseBlock} (valid : PairForm b) (i : Nat) :
    labels (localSlots b i) ⊆ signedScope b := by
  rcases valid with ⟨single,width⟩ | ⟨x,y,z,rfl⟩
  · simp only [localSlots,single,triangle_labels,List.take_of_length_le width]
    intro v hv
    simp [signedScope,rows,single,hv]
  · intro v hv
    have found : v = z ∨ v = x ∨ v = y := by
      simpa using (show v ∈ [z,x,y] from hv)
    rcases found with rfl | rfl | rfl <;> simp [signedScope,rows]

private theorem block_form {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    {b : ClauseBlock} (hb : b ∈ compile f) : PairForm b := by
  rcases compile_shape f hb with ⟨p,hp,rfl⟩ | ⟨j,l,rfl⟩
  · exact Or.inl ⟨rfl,by simpa [rowBlock,markRow] using width p.1 (List.fst_mem_of_mem_zipIdx hp)⟩
  · exact Or.inr ⟨neg (positive j),neg (relay j),l,rfl⟩

private theorem source_labels_nodup (p : Clause Nat × Nat) (i : Nat) :
    (labels (localSlots (rowBlock p) i)).Nodup := by
  have tag := List.nodup_zipIdx_map_snd p.1
  have inject : Function.Injective (fun j : Nat => positive (Nat.pair p.2 j)) := by
    intro u v same
    have eq := congrArg Prod.fst same
    change 3*Nat.pair p.2 u+1 = 3*Nat.pair p.2 v+1 at eq
    have both : Nat.pair p.2 u = Nat.pair p.2 v := by omega
    exact (Nat.pair_eq_pair.mp both).2
  have source : ((rowBlock p).1).Nodup := by
    simpa only [rowBlock, markRow,List.map_map,Function.comp_def] using tag.map inject
  change (labels (triangle (blockRegion i) (rowBlock p).1)).Nodup
  rw [triangle_labels]
  exact source.sublist (List.take_sublist 3 (rowBlock p).1)

private theorem feed_three_nodup (j : Nat) (l : L) (tag : l.1 % 3 = 0 ∨ l.2 = true) :
    ([l,neg (positive j),neg (relay j)] : List L).Nodup := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,and_true,List.nodup_nil]
  refine ⟨fun same => ?_,⟨?_,by simp⟩⟩
  · rcases same with same | same <;> subst l <;> simp [neg,positive,relay] at tag
  · intro eq
    have same := congrArg Prod.fst eq
    simp [neg,positive,relay] at same

private theorem chain_labels_nodup (l : L) (ids : List Nat) (i : Nat) {b : ClauseBlock}
    (used : b ∈ chain (root l) ids) : (labels (localSlots b i)).Nodup := by
  induction ids with
  | nil => simp [chain_nil] at used
  | cons j tail ih =>
    rw [chain_cons] at used
    rcases List.mem_cons.mp used with rfl | older
    · rw [feed_labels]
      apply feed_three_nodup
      cases tail with
      | nil => exact Or.inl (by simp [root])
      | cons k rest => exact Or.inr rfl
    · exact ih older

private theorem compile_local_labels_nodup {f : CNF Nat} {b : ClauseBlock}
    (used : b ∈ compile f) (i : Nat) : (labels (localSlots b i)).Nodup := by
  rcases List.mem_append.mp used with source | feeds
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp source
    exact source_labels_nodup p i
  · obtain ⟨l,_,hb⟩ := List.mem_flatMap.mp feeds
    exact chain_labels_nodup l _ i hb

theorem compile_labels_nodup (f : CNF Nat) (width : ∀ c ∈ f,c.length ≤ 3) :
    (labels (slots (compile f))).Nodup := by
  rw [labels,slots,List.filterMap_flatMap,List.nodup_flatMap]
  constructor
  · intro p hp
    exact compile_local_labels_nodup (List.fst_mem_of_mem_zipIdx hp) p.2
  · have separate := compile_separate f
    change (compile f).Pairwise (fun a b => (signedScope a).Disjoint (signedScope b)) at separate
    have lifted : ((compile f).zipIdx.map Prod.fst).Pairwise
        (fun a b => (signedScope a).Disjoint (signedScope b)) := by
      rw [List.zipIdx_map_fst]
      exact separate
    have found := List.pairwise_map.mp lifted
    apply found.imp_of_mem
    intro a b ha hb apart
    apply List.disjoint_left.mpr
    intro v h₁ h₂
    exact List.disjoint_left.mp apart
      (labels_local_scope (block_form width (List.fst_mem_of_mem_zipIdx ha)) a.2 h₁)
      (labels_local_scope (block_form width (List.fst_mem_of_mem_zipIdx hb)) b.2 h₂)

def cycleImage (f : CNF Nat) : Menus := menus (compile f)

theorem cycleImage_exact (f : CNF Nat) (width : ∀ c ∈ f,c.length ≤ 3) :
    (∃ bits p,Fits (select (cycleImage f) bits) p) ↔ f.Satisfiable :=
  (menus_exact (fun _ => block_form width) (compile_labels_nodup f width)).trans (compile_models f)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph
