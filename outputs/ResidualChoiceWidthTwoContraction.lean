import ResidualChoiceWidthTwoGraph
import ResidualRecursiveSeparatorGuardContractionCNF

/-! The existing greedy contractor is complete whenever its initial conflict graph has width at most two. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair

open Cslib.Logic.PL

def rowIds (s : State) : Finset Nat := (s.1.map Prod.snd).toFinset

def conflicts (s : State) : WidthGraph.Rel := fun x y =>
  ∃ r ∈ s.1,∃ t ∈ s.1,r.2 = x ∧ t.2 = y ∧ touches s.2 r t = true

abbrev HasWidthTwo (s : State) : Prop := WidthGraph.WidthTwo (rowIds s) (conflicts s)

theorem mem_rowIds {s : State} {x : Nat} : x ∈ rowIds s ↔ ∃ r ∈ s.1,r.2 = x := by
  simp only [rowIds,List.mem_toFinset,List.mem_map]

theorem conflicts_symm (s : State) : Std.Symm (conflicts s) := by
  constructor
  rintro x y ⟨r,hr,t,ht,toX,toY,hit⟩
  exact ⟨t,ht,r,hr,toY,toX,by rw [← touches_symm s.2 r t]; exact hit⟩

private theorem neighbor_mem {rel : Relation} {rows : List Domain} {r t : Domain} :
    t ∈ neighbors rel r (others rows r) ↔ t ∈ rows ∧ t.2 ≠ r.2 ∧ touches rel r t = true := by
  simp [neighbors,others,List.mem_filter]
  tauto

theorem degree_count {s : State} (unique : Unique s) {r : Domain} (hr : r ∈ s.1) :
    (WidthGraph.near (rowIds s) (conflicts s) r.2).card =
      (neighbors s.2 r (others s.1 r)).length := by
  let ns := neighbors s.2 r (others s.1 r)
  have names : (ns.map Prod.snd).toFinset = WidthGraph.near (rowIds s) (conflicts s) r.2 := by
    ext x
    simp only [List.mem_toFinset,List.mem_map,WidthGraph.mem_near]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨h,away,joined⟩ := neighbor_mem.mp hp
      exact ⟨mem_rowIds.mpr ⟨p,h,rfl⟩,away,r,hr,p,h,rfl,rfl,joined⟩
    · rintro ⟨_,away,p,hp,q,hq,i,j,joined⟩
      have equal := eq_of_id unique hp hr i
      subst p
      exact ⟨q,neighbor_mem.mpr ⟨hq,fun eq => away (j.symm.trans eq),joined⟩,j⟩
  have distinct : (ns.map Prod.snd).Nodup :=
    ((List.filter_sublist.trans (List.filter_sublist (l := s.1))).map Prod.snd).nodup unique
  rw [← names,List.toFinset_card_of_nodup distinct,List.length_map]

theorem contract_ids (s : State) (r : Domain) :
    rowIds (contract s r) = (rowIds s).erase r.2 := by
  ext x
  rw [Finset.mem_erase,mem_rowIds,mem_rowIds]
  constructor
  · rintro ⟨t,ht,label⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨used,keep⟩ := List.mem_filter.mp hp
    have different : p.2 ≠ r.2 := bne_iff_ne.mp keep
    exact ⟨fun eq => different (label.trans eq),p,used,label⟩
  · rintro ⟨away,p,hp,rfl⟩
    exact ⟨restrict s.2 r p,List.mem_map_of_mem (List.mem_filter.mpr ⟨hp,bne_iff_ne.mpr away⟩),rfl⟩

theorem contract_conflicts_sub_fill {s : State} {r : Domain} (unique : Unique s) (hr : r ∈ s.1)
    {x y : Nat} (edge : conflicts (contract s r) x y) : WidthGraph.fill (conflicts s) r.2 x y := by
  obtain ⟨q,hq,z,hz,toX,toY,linked⟩ := edge
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  have pIn : p ∈ s.1 := (List.mem_filter.mp hp).1
  have tIn : t ∈ s.1 := (List.mem_filter.mp ht).1
  rcases contract_touch_source unique hp ht linked with old | ⟨nearP,nearT⟩
  · exact Or.inl ⟨p,pIn,t,tIn,toX,toY,old⟩
  · have toP : touches s.2 r p = true := (List.mem_filter.mp nearP).2
    have toT : touches s.2 r t = true := (List.mem_filter.mp nearT).2
    exact Or.inr ⟨⟨p,pIn,r,hr,toX,rfl,by rw [← touches_symm s.2 r p]; exact toP⟩,
      ⟨r,hr,t,tIn,rfl,toY,toT⟩⟩

theorem contract_preserves_widthTwo {s : State} {r : Domain} (unique : Unique s) (shape : HasWidthTwo s)
    (hr : r ∈ s.1) (small : eligible s r = true) : HasWidthTwo (contract s r) := by
  have cap : (WidthGraph.near (rowIds s) (conflicts s) r.2).card ≤ 2 := by
    rw [degree_count unique hr]
    exact of_decide_eq_true small
  have filled := WidthGraph.width_fill_of_low shape (conflicts_symm s) (mem_rowIds.mpr ⟨r,hr,rfl⟩) cap
  apply WidthGraph.under_subgraph filled
  · rw [contract_ids]
  · exact fun _ _ _ _ _ edge => contract_conflicts_sub_fill unique hr edge

theorem advance_preserves_widthTwo {s : State} (unique : Unique s) (shape : HasWidthTwo s) :
    HasWidthTwo (advance s) := by
  by_cases blocked : emptyDomain s = true
  · simpa only [advance,blocked,ite_true] using shape
  cases first : pick s with
  | none => simpa [advance,blocked,first] using shape
  | some r =>
    rw [advance,ite_eq_right blocked,first]
    exact contract_preserves_widthTwo unique shape (List.mem_of_find?_eq_some first) (List.find?_some first)

theorem has_eligible_of_widthTwo {s : State} (unique : Unique s) (shape : HasWidthTwo s) (nonempty : s.1 ≠ []) :
    ∃ r ∈ s.1, eligible s r = true := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨x,hx,cap⟩ := WidthGraph.exists_low shape ⟨p.2,mem_rowIds.mpr ⟨p,hp,rfl⟩⟩
  obtain ⟨r,hr,rfl⟩ := mem_rowIds.mp hx
  rw [degree_count unique hr] at cap
  exact ⟨r,hr,decide_eq_true cap⟩

theorem sweep_decides_widthTwo {s : State} (unique : Unique s) (shape : HasWidthTwo s) :
    ∃ b,decideResidual (sweep s) = some b := by
  have invariant (n : Nat) : Unique (advance^[n] s) ∧ HasWidthTwo (advance^[n] s) := by
    induction n with
    | zero => exact ⟨unique,shape⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(advance_exact ih.1).1,advance_preserves_widthTwo ih.1 ih.2⟩
  rcases sweep_terminal s with blocked | stuck
  · exact ⟨true,by simp [decideResidual,blocked]⟩
  · have last : Unique (sweep s) ∧ HasWidthTwo (sweep s) := invariant s.1.length
    have noRows : (sweep s).1 = [] := by
      by_contra no
      obtain ⟨r,hr,legal⟩ := has_eligible_of_widthTwo last.1 last.2 no
      exact (List.find?_eq_none.mp stuck) r hr legal
    cases blocked : emptyDomain (sweep s)
    · exact ⟨false,by simp [decideResidual,blocked,noRows]⟩
    · exact ⟨true,by simp [decideResidual,blocked]⟩

theorem run_decides_widthTwo {table rows : CNF Nat} (shape : HasWidthTwo (start table rows)) :
    ∃ b,run table rows = some b := by
  by_cases blocked : BinaryAffine.blocked table [] = true
  · exact ⟨true,by simp [run,blocked]⟩
  · obtain ⟨b,out⟩ := sweep_decides_widthTwo (start_unique table rows) shape
    exact ⟨b,by simpa [run,blocked] using out⟩

end CanonicalResidual.ProjectionWidth.ChoicePair

namespace CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs

open Cslib.Logic.PL ProjectionWidth
open GuardQuotient (table)

theorem decideWithContraction_of_widthTwo {k : Nat} {f : CNF Nat}
    (shape : ChoicePair.HasWidthTwo (ChoicePair.start (table (rawQuery f)) (rawQuery f).2.1)) :
    ∃ b,decideWithContraction k f = some b := by
  obtain ⟨b,out⟩ := ChoicePair.run_decides_widthTwo shape
  exact ⟨!b,decideWithContraction_of_contraction out⟩

end CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs
