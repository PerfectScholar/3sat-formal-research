import ResidualTernaryBoundaryGrid

/-! Exact threshold for the first binary batch replacement on the signed grid. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch.Grid

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)

private def slots (m : Nat) : List (Nat × Bool) := (List.range m).product [false,true]

private theorem slots_mem (m i : Nat) (b : Bool) : (i,b) ∈ slots m ↔ i < m := by
  cases b <;> simp [slots]

private theorem slots_nodup (m : Nat) : (slots m).Nodup := List.nodup_range.product (by decide)

private theorem slots_size (m : Nat) : (slots m).length = 2*m := by
  have size : (slots m).length = (List.range m).length * ([false,true] : List Bool).length :=
    List.length_product _ _
  rw [size]
  simp only [List.length_range,List.length_cons,List.length_nil]
  omega

def strip (m i : Nat) : List Block := (slots m).map fun p => block (i,p.1,p.2)

private def column (m j : Nat) : List Block := (slots m).map fun p => block (p.1,j,p.2)

theorem strip_size (m i : Nat) : (strip m i).length = 2*m := by simp [strip,slots_size]

private theorem column_size (m j : Nat) : (column m j).length = 2*m := by simp [column,slots_size]

private theorem strip_nodup (m i : Nat) : (strip m i).Nodup :=
  (slots_nodup m).map fun p q eq => by
    have h := block_injective eq
    exact congrArg Prod.snd h

private theorem column_nodup (m j : Nat) : (column m j).Nodup :=
  (slots_nodup m).map fun p q eq => by
    have h := block_injective eq
    exact Prod.ext (congrArg (fun c : Cell => c.1) h) (congrArg (fun c : Cell => c.2.2) h)

theorem strip_subset {m i : Nat} (hi : i < m) : strip m i ⊆ bank m := by
  intro b hb
  obtain ⟨⟨j,s⟩,hj,rfl⟩ := List.mem_map.mp hb
  exact List.mem_map_of_mem (f := block) ((coordinates_mem m i j s).mpr ⟨hi,(slots_mem m j s).mp hj⟩)

private theorem column_subset {m j : Nat} (hj : j < m) : column m j ⊆ bank m := by
  intro b hb
  obtain ⟨⟨i,s⟩,hi,rfl⟩ := List.mem_map.mp hb
  exact List.mem_map_of_mem (f := block) ((coordinates_mem m i j s).mpr ⟨(slots_mem m i s).mp hi,hj⟩)

private theorem in_strip {m i j : Nat} {b : Bool} (hj : j < m) : block (i,j,b) ∈ strip m i :=
  List.mem_map_of_mem (f := fun p : Nat × Bool => block (i,p.1,p.2)) ((slots_mem m j b).mpr hj)

private theorem strip_names {m i : Nat} {p : Block} (hp : p ∈ strip m i) :
    leftName i ∈ names p ∧ 0 ∈ names p := by
  obtain ⟨⟨j,b⟩,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨(block_names ..).mpr (.inl rfl),(block_names ..).mpr (.inr (.inr rfl))⟩

private theorem column_names {m j : Nat} {p : Block} (hp : p ∈ column m j) : rightName j ∈ names p := by
  obtain ⟨⟨i,b⟩,_,rfl⟩ := List.mem_map.mp hp
  exact (block_names ..).mpr (.inr (.inl rfl))

private theorem survivor {m : Nat} {cs take : List Block} {v : Nat} (confined : cs ⊆ bank m)
    (unique : cs.Nodup) (more : take.length < cs.length) (reads : ∀ b ∈ cs, v ∈ names b) :
    v ∈ bankNames ((bank m).filter fun b => !(take.contains b)) := by
  classical
  have kept : ∃ b ∈ cs, b ∉ take := by
    by_contra none'
    have all : cs ⊆ take := fun b hb => by by_contra off; exact none' ⟨b,hb,off⟩
    exact (Nat.not_lt_of_ge (unique.length_le_of_subset all)) more
  obtain ⟨b,hb,off⟩ := kept
  exact List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨confined hb,by simpa using off⟩,reads b hb⟩

theorem full_scope {m : Nat} {take : List Block} (small : take.length < 2*m) :
    bankNames (bank m) ⊆ bankNames ((bank m).filter fun b => !(take.contains b)) := by
  intro v hv
  obtain ⟨b,hb,used⟩ := List.mem_flatMap.mp hv
  obtain ⟨⟨i,j,sign⟩,cell,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hi,hj⟩ := (coordinates_mem m i j sign).mp cell
  rcases (block_names i j sign v).mp used with rfl | rfl | rfl
  · exact survivor (strip_subset hi) (strip_nodup m i) (by rwa [strip_size]) (fun _ h => (strip_names h).1)
  · exact survivor (column_subset hj) (column_nodup m j) (by rwa [column_size]) (fun _ h => column_names h)
  · exact survivor (strip_subset hi) (strip_nodup m i) (by rwa [strip_size]) (fun _ h => (strip_names h).2)

private theorem counter_for {m : Nat} {b : Block} (used : b ∈ bank m) : ∃ a : Assignment, ¬ Model b a := by
  obtain ⟨⟨i,j,sign⟩,_,rfl⟩ := List.mem_map.mp used
  refine ⟨fun _ => !sign,?_⟩
  simp only [block_model]
  cases sign <;> decide

theorem no_small_summary {m k : Nat} {take : List Block} (below : k < 2*m) (found : take ⊆ (prepare (raw m)).2)
    (someGroup : take ≠ []) (fits : take.length ≤ k) :
    ¬ ∃ g : CNF Nat, Binary g ∧ ∀ a, g.eval a = true ↔
      Panel.Projection (cutQuery k (layout (prepare (raw m)) take) take) a := by
  let s := prepare (raw m)
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil take someGroup
  have sub : take ⊆ bank m := by simpa only [start] using found
  have inside : names b ⊆ (layout s take).1.2 := by
    intro v hv
    apply (layout_shared s take).mpr
    refine ⟨Or.inr (List.mem_flatMap.mpr ⟨b,hb,hv⟩),?_⟩
    have used : v ∈ bankNames (bank m) := List.mem_flatMap.mpr ⟨b,sub hb,hv⟩
    have hab := full_scope (take := take) (fits.trans_lt below) used
    simpa only [layout,s,start] using hab
  have valid : CheckedInput s := load_checked _
  have taut (a : Assignment) : s.1.eval a = true := by simp [s,start]
  obtain ⟨a,no⟩ := counter_for (sub hb)
  exact jointTwoPins_nonbinary valid (jointTwoPins_subset (pins m) sub) taut fits found hb inside no

theorem small_pick_none {m k : Nat} (bound : k < 2*m) : pick k (prepare (raw m)) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro take ht
  by_cases empty : take = []
  · simp [offer,empty]
  · obtain ⟨fits,sub⟩ := (choices_spec ..).mp ht
    cases h : offer k (prepare (raw m)) take with
    | none => rfl
    | some out =>
      obtain ⟨_,_,g,checked,_⟩ := offer_spec h
      have width : Binary g := by rw [(Panel.inspect_some checked).2.1]; exact fun _ hr => (Panel.message_spec hr).1
      exact (no_small_summary bound sub empty fits
        ⟨g,width,Panel.inspect_exact (cut_binary k (load_checked _) sub) checked⟩).elim

theorem small_close_same {m k : Nat} (bound : k < 2*m) : close k (prepare (raw m)) = prepare (raw m) := by
  have fixed : step k (prepare (raw m)) = prepare (raw m) := by simp [step,small_pick_none bound]
  have normalized : Wide.normalize (prepare (raw m)) = prepare (raw m) := by rw [start]; rfl
  rw [close,normalized,Function.iterate_fixed fixed]

theorem small_attempt_none {m k cap : Nat} (batch : k < 2*m) (finishCap : cap < 2*m*m) :
    attempt k cap (raw m) = none := by
  rw [attempt,small_close_same batch,start,finish,show TwoSAT.solve ([] : CNF Nat) = true by rfl]
  change (if (bank m).length ≤ cap then some (decideWords ([],bank m)) else none) = none
  rw [bank_size,ite_eq_right (Nat.not_le.mpr finishCap)]

theorem no_fixed_caps (k cap : Nat) : ∃ f : CNF Nat, f ∈ ThreeSAT ∧ attempt k cap f = none := by
  let m := k+cap+1
  have more : k < 2*m := by dsimp [m]; omega
  have len : 2*m ≤ 2*m*m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*m) (show 1 ≤ m by dsimp [m]; omega)
  exact ⟨raw m,satisfiable _,small_attempt_none more ((show cap < 2*m by dsimp [m]; omega).trans_le len)⟩

private theorem strip_left_private {m : Nat} : leftName 0 ∉
    (layout (prepare (raw m)) (strip m 0)).1.2 := by
  intro hv
  have outside := (layout_shared (prepare (raw m)) (strip m 0)).mp hv |>.2
  rw [start] at outside
  obtain ⟨p,hp,used⟩ := List.mem_flatMap.mp outside
  obtain ⟨source,kept⟩ := List.mem_filter.mp hp
  obtain ⟨⟨i,j,b⟩,cell,rfl⟩ := List.mem_map.mp source
  have hj := ((coordinates_mem m i j b).mp cell).2
  have hidden : block (i,j,b) ∉ strip m 0 := by simpa using kept
  rcases (block_names i j b _).mp used with left | right | zero
  · have eq : i = 0 := by unfold leftName at left; omega
    subst i
    exact hidden (in_strip hj)
  · unfold leftName rightName at right
    omega
  · unfold leftName at zero
    omega

set_option maxHeartbeats 800000 in
theorem strip_projection (m : Nat) (a : Assignment) :
    Panel.Projection (cutQuery (2*m) (layout (prepare (raw m)) (strip m 0)) (strip m 0)) a := by
  let take := strip m 0
  let s := prepare (raw m)
  let t := Function.update a (leftName 0) (!(a 0))
  have onLeft : t (leftName 0) = !(a 0) := by simp [t]
  have onAnchor : t 0 = a 0 := by simp [t,leftName]
  have inner : (layout s take).1.1.eval t = true := by simp [s,start,layout,split]
  have all : ∀ b ∈ take, Model b t := by
    intro b hb
    obtain ⟨⟨j,p⟩,_,rfl⟩ := List.mem_map.mp hb
    apply (block_model ..).mpr
    cases bit : a 0 <;> cases p <;> simp [onLeft,onAnchor,bit]
  have wide : take.length ≤ 2*m := by rw [show take.length = 2*m from strip_size ..]
  have off : leftName 0 ∉ (layout s take).1.2 := strip_left_private (m := m)
  have keep (v : Nat) (hv : v ∈ (layout s take).1.2) : t v = a v :=
    Function.update_of_ne (show v ≠ leftName 0 from fun eq => off (eq ▸ hv)) _ _
  exact ⟨t,(panels_exact _ _ take wide t).mpr ⟨inner,all⟩,keep⟩

theorem threshold_pick {m : Nat} (positive : 0 < m) : pick (2*m) (prepare (raw m)) ≠ none := by
  let s := prepare (raw m)
  let cs := strip m 0
  have count : cs.length = 2*m := strip_size ..
  have fits : cs.length ≤ 2*m := count.le
  have ne : cs ≠ [] := by intro eq; rw [eq,List.length_nil] at count; omega
  have sub : cs ⊆ s.2 := by simpa [s,start,cs] using (strip_subset positive)
  have valid : CheckedInput s := load_checked _
  have width : Binary ([] : CNF Nat) := by simp [Binary]
  have hit := (Panel.inspect_iff_binary (cut_binary (2*m) valid sub)).mpr
    ⟨panels_count _ _ _,[],width,fun a => ⟨fun _ => strip_projection m a,fun _ => rfl⟩⟩
  obtain ⟨g,pass⟩ := Option.isSome_iff_exists.mp hit
  have accepted : offer (2*m) s cs = some (commit (layout s cs) g) := by
    simp [offer, List.isEmpty_eq_false_iff.mpr ne,Nat.not_lt.mpr fits,pass]
  intro no
  have blocked := List.findSome?_eq_none_iff.mp no cs ((choices_spec ..).mpr ⟨fits,sub⟩)
  rw [accepted] at blocked
  contradiction

theorem no_pure_names (m : Nat) (v : Nat) (seen : v ∈ (raw m).vars) (b : Bool) :
    ∃ c ∈ raw m, (v,b) ∈ c := by
  obtain ⟨row,used,sign,hv⟩ := CNF.mem_vars.mp seen
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
  obtain ⟨⟨i,j,p⟩,cell,rfl⟩ := List.mem_map.mp ht
  have new := (coordinates_mem m i j b).mpr ((coordinates_mem m i j p).mp cell)
  refine ⟨literals (triple (i,j,b)),List.mem_map_of_mem (List.mem_map_of_mem new),?_⟩
  simp only [literals,triple,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hv ⊢
  tauto

theorem choice_count_lower (k : Nat) (bs : List Block) : bs.length^k ≤ (choices k bs).length := by
  induction k with
  | zero => simp [choices]
  | succ k ih =>
    rw [choices_count,pow_succ,Nat.mul_comm (bs.length^k)]
    exact (Nat.mul_le_mul_left bs.length ih).trans (by omega)

theorem threshold_candidates (m : Nat) : (2*m*m)^(2*m) ≤ (choices (2*m) (prepare (raw m)).2).length := by
  rw [start]
  change (2*m*m)^(2*m) ≤ (choices (2*m) (bank m)).length
  rw [← bank_size m]
  exact choice_count_lower _ _

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch.Grid
