import ResidualGuardedParityDelayed
import ResidualGuardedParityScheduleGrid

/-! For read-once streams, the lattice cost is exactly the number of remembered values. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid

open Delayed (Event names pending mem_pending)

theorem side_append (past rest : List Event) (b : Bool) :
    Delayed.side (past++rest) b = Delayed.side past b ++ Delayed.side rest b := by
  simp [Delayed.side,List.filter_append,List.map_append]

private theorem order_append (past rest : List Event) (b : Bool) :
    order (Delayed.side (past++rest) b) = order (Delayed.side past b) ++ order (Delayed.side rest b) := by
  simp [side_append,order,List.map_append]

private theorem mem_names_sides (events : List Event) (v : Nat) :
    v ∈ names events ↔ v ∈ order (Delayed.side events false) ∨ v ∈ order (Delayed.side events true) := by
  simp only [names,order,Delayed.side,List.map_map,Function.comp_apply,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨bit,i⟩,hi,rfl⟩
    cases bit
    · exact Or.inl ⟨(false,i),⟨hi,rfl⟩,rfl⟩
    · exact Or.inr ⟨(true,i),⟨hi,rfl⟩,rfl⟩
  · rintro (⟨e,⟨he,_⟩,rfl⟩ | ⟨e,⟨he,_⟩,rfl⟩)
    · exact ⟨e,he,rfl⟩
    · exact ⟨e,he,rfl⟩

theorem pending_count (past rest : List Event)
    (uniqueL : (order (Delayed.side (past++rest) false)).Nodup)
    (uniqueR : (order (Delayed.side (past++rest) true)).Nodup) :
    (pending past rest).length =
      gap (order (Delayed.side (past++rest) false)) (order (Delayed.side (past++rest) true))
        (order (Delayed.side past false)).length (order (Delayed.side past true)).length := by
  let left := order (Delayed.side past false)
  let right := order (Delayed.side past true)
  let leftMore := order (Delayed.side rest false)
  let rightMore := order (Delayed.side rest true)
  rw [order_append,order_append]
  rw [order_append] at uniqueL uniqueR
  change (left ++ leftMore).Nodup at uniqueL
  change (right ++ rightMore).Nodup at uniqueR
  change (pending past rest).length = gap (left++leftMore) (right++rightMore) left.length right.length
  obtain ⟨freshL,_,disjL⟩ := List.nodup_append.mp uniqueL
  obtain ⟨freshR,_,disjR⟩ := List.nodup_append.mp uniqueR
  let first := left.filter (fun v => rightMore.contains v)
  let second := right.filter (fun v => leftMore.contains v)
  have union : (pending past rest).toFinset = first.toFinset ∪ second.toFinset := by
    ext v
    simp only [List.mem_toFinset,mem_pending,mem_names_sides,Finset.mem_union,first,second,
      List.mem_filter,List.contains_iff_mem]
    change (v∈left ∨ v∈right) ∧ (v∈leftMore ∨ v∈rightMore) ↔
      (v∈left ∧ v∈rightMore) ∨ (v∈right ∧ v∈leftMore)
    constructor
    · rintro ⟨before | before, after | after⟩
      · exact (disjL v before v after rfl).elim
      · exact .inl ⟨before,after⟩
      · exact .inr ⟨before,after⟩
      · exact (disjR v before v after rfl).elim
    · rintro (⟨h,k⟩ | ⟨h,k⟩)
      · exact ⟨.inl h,.inr k⟩
      · exact ⟨.inr h,.inl k⟩
  have disj : Disjoint first.toFinset second.toFinset := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have h := (List.mem_filter.mp (List.mem_toFinset.mp hv)).1
    have k := List.contains_iff_mem.mp (List.mem_filter.mp (List.mem_toFinset.mp hw)).2
    exact disjL v h v k rfl
  have fresh : (pending past rest).Nodup :=
    List.filter_sublist.nodup (List.nodup_dedup _)
  have firstNd : first.Nodup := List.filter_sublist.nodup freshL
  have secondNd : second.Nodup := List.filter_sublist.nodup freshR
  rw [← List.toFinset_card_of_nodup fresh,union,Finset.card_union_of_disjoint disj,
    List.toFinset_card_of_nodup firstNd,List.toFinset_card_of_nodup secondNd]
  simp [gap,first,second]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid.pending_count
