import ResidualPairClauseCycleRegions

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 2400000

theorem local_edges_nodup (b : ClauseBlock) (i : Nat) : ((localSlots b i).map physical).Nodup := by
  unfold localSlots
  split <;> simp [triangle,theta,physical,atEdge,vertex,Prod.mk.injEq]

private theorem slot_frame {bs : List ClauseBlock} {s : Slot} (hs : s ∈ slots bs) : frame (physical s) % 3 = 0 := by
  obtain ⟨⟨b,i⟩,_,here⟩ := List.mem_flatMap.mp hs
  have same : frame (physical s) = 3*i := (local_region here).1
  simp [same]

theorem physical_slots_nodup (bs : List ClauseBlock) : ((slots bs).map physical).Nodup := by
  rw [slots,List.map_flatMap,List.nodup_flatMap]
  constructor
  · intro p _
    exact local_edges_nodup p.1 p.2
  · have idx : bs.zipIdx.Pairwise (fun p q => p.2 ≠ q.2) := by
      simpa only [List.Nodup,List.pairwise_map] using List.nodup_zipIdx_map_snd bs
    apply idx.imp
    intro p q diff
    apply List.disjoint_left.mpr
    intro e ep eq
    obtain ⟨s,hs,sp⟩ := List.mem_map.mp ep
    obtain ⟨t,ht,tp⟩ := List.mem_map.mp eq
    have a : frame e = 3*p.2 := sp ▸ (local_region hs).1
    have b : frame e = 3*q.2 := tp ▸ (local_region ht).1
    exact diff (by omega)

private theorem physical_unique {bs : List ClauseBlock} {s t : Slot} (hs : s ∈ slots bs) (ht : t ∈ slots bs)
    (same : physical s = physical t) : s = t := by
  have nd := physical_slots_nodup bs
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map physical nd)).mp nd s hs t ht same

theorem labelKey_injective : Function.Injective labelKey := by
  rintro ⟨v,p⟩ ⟨w,q⟩ h
  cases p <;> cases q <;> simp [labelKey,Bool.toNat,Prod.mk.injEq] at h ⊢ <;> omega

private theorem alt_injective (bs : List ClauseBlock) :
    Function.Injective (fun l => (alternative (slots bs) l).1) := by
  intro l k same
  change (alternative (slots bs) l).1 = (alternative (slots bs) k).1 at same
  rcases alternative_origin (slots bs) l with ⟨s,hs,ls,sa⟩ | na <;>
    rcases alternative_origin (slots bs) k with ⟨t,ht,lk,ta⟩ | nb
  · rw [sa,ta] at same
    have eq := physical_unique hs ht same
    exact Option.some.inj (ls.symm.trans ((congrArg Prod.fst eq).trans lk))
  · rw [sa,nb] at same
    have mark := slot_frame hs
    change frame s.2.1 % 3 = 0 at mark
    rw [same,frame_loose] at mark
    omega
  · rw [na,ta] at same
    have mark := slot_frame ht
    change frame t.2.1 % 3 = 0 at mark
    rw [← same,frame_loose] at mark
    omega
  · rw [na,nb] at same
    have frames := congrArg frame same
    rw [frame_loose,frame_loose] at frames
    exact labelKey_injective (by omega)

private theorem physical_stamp_unique {bs : List ClauseBlock} {p q : Slot × Nat}
    (hp : p ∈ (slots bs).zipIdx) (hq : q ∈ (slots bs).zipIdx) (same : physical p.1 = physical q.1) :
    p.2 = q.2 := by
  have nd := List.Nodup.of_map physical (physical_slots_nodup bs)
  have eq := physical_unique (List.fst_mem_of_mem_zipIdx hp) (List.fst_mem_of_mem_zipIdx hq) same
  have a := List.mk_mem_zipIdx_iff_getElem?.mp hp
  have b := List.mk_mem_zipIdx_iff_getElem?.mp hq
  exact (nd.getElem?_inj (List.snd_lt_of_mem_zipIdx hp)).mp (a.trans ((congrArg some eq).trans b.symm))

private theorem fixed_distinct (bs : List ClauseBlock) : (allEdges (fixedMenus (slots bs))).Nodup := by
  let xs := ((slots bs).zipIdx.filter fun p => p.1.1.isNone)
  unfold allEdges fixedMenus
  rw [List.flatMap_map,List.nodup_flatMap]
  constructor
  · intro p hp
    have h := slot_frame (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp hp).1)
    apply List.nodup_cons.mpr
    refine ⟨?_,by simp⟩
    intro bad
    have eq : physical p.1 = (impossible p.2).1 := by simpa [Function.comp_def,physical] using bad
    rw [eq,frame_impossible] at h
    omega
  · have stamp : (slots bs).zipIdx.Pairwise (fun p q => p.2 ≠ q.2) := by
      simpa only [List.Nodup,List.pairwise_map] using List.nodup_zipIdx_map_snd (slots bs)
    have stat := stamp.sublist (List.filter_sublist (p := fun (p : Slot × Nat) => p.1.1.isNone))
    apply stat.imp_of_mem
    intro p q hp hq different
    apply List.disjoint_left.mpr
    intro e left right
    have presentP := (List.mem_filter.mp hp).1
    have presentQ := (List.mem_filter.mp hq).1
    have realP := slot_frame (List.fst_mem_of_mem_zipIdx presentP)
    have realQ := slot_frame (List.fst_mem_of_mem_zipIdx presentQ)
    change e ∈ [physical p.1,(impossible p.2).1] at left
    change e ∈ [physical q.1,(impossible q.2).1] at right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at left right
    rcases left with rfl | rfl <;> rcases right with eq | eq
    · exact different (physical_stamp_unique presentP presentQ eq)
    · rw [eq,frame_impossible] at realP
      omega
    · rw [← eq,frame_impossible] at realQ
      omega
    · have same := congrArg frame eq
      rw [frame_impossible,frame_impossible] at same
      exact different (by omega)

private theorem variable_distinct (bs : List ClauseBlock) :
    (allEdges ((menuVars (slots bs)).map (variableMenu (slots bs)))).Nodup := by
  let edgeFor (l : L) := (alternative (slots bs) l).1
  have nd : (menuVars (slots bs)).Nodup := List.nodup_dedup _
  have inj := alt_injective bs
  unfold allEdges
  rw [List.flatMap_map,List.nodup_flatMap]
  constructor
  · intro v hv
    change ([edgeFor (v,true),edgeFor (v,false)] : List Edge).Nodup
    have ne : edgeFor (v,true) ≠ edgeFor (v,false) := by
      intro eq
      cases congrArg Prod.snd (inj eq)
    simp [ne]
  · apply nd.imp
    intro v w different
    apply List.disjoint_left.mpr
    intro e left right
    change e ∈ [edgeFor (v,true),edgeFor (v,false)] at left
    change e ∈ [edgeFor (w,true),edgeFor (w,false)] at right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at left right
    rcases left with rfl | rfl <;> rcases right with eq | eq <;>
      exact different (congrArg Prod.fst (inj eq))

private theorem option_fixed_disjoint {bs : List ClauseBlock} {m : Menu}
    (hm : m ∈ fixedMenus (slots bs)) (l : L) :
    (alternative (slots bs) l).1 ≠ m.1.1 ∧ (alternative (slots bs) l).1 ≠ m.2.1 := by
  obtain ⟨⟨s,i⟩,h,rfl⟩ := List.mem_map.mp hm
  obtain ⟨atIdx,missing⟩ := List.mem_filter.mp h
  have hs := List.fst_mem_of_mem_zipIdx atIdx
  have absent := Option.isNone_iff_eq_none.mp missing
  rcases alternative_origin (slots bs) l with ⟨t,ht,payload,alt⟩ | alt
  · refine ⟨fun eq => ?_,fun eq => ?_⟩
    · rw [alt] at eq
      have same := physical_unique ht hs eq
      rw [same,absent] at payload
      cases payload
    · rw [alt] at eq
      have h := slot_frame ht
      change frame t.2.1 % 3 = 0 at h
      rw [eq,frame_impossible] at h
      omega
  · refine ⟨fun eq => ?_,fun eq => ?_⟩
    · rw [alt] at eq
      have h := slot_frame hs
      change frame s.2.1 % 3 = 0 at h
      rw [← eq,frame_loose] at h
      omega
    · rw [alt] at eq
      have h := congrArg frame eq
      rw [frame_loose,frame_impossible] at h
      omega

theorem menus_edges_nodup (bs : List ClauseBlock) : (allEdges (menus bs)).Nodup := by
  rw [show allEdges (menus bs) = allEdges ((menuVars (slots bs)).map (variableMenu (slots bs))) ++
    allEdges (fixedMenus (slots bs)) by simp only [menus,allEdges,List.flatMap_append]]
  apply List.nodup_append'.mpr
  refine ⟨variable_distinct bs,fixed_distinct bs,?_⟩
  apply List.disjoint_left.mpr
  intro e left right
  obtain ⟨pos,hpos,left⟩ := List.mem_flatMap.mp left
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hpos
  obtain ⟨m,hm,right⟩ := List.mem_flatMap.mp right
  simp only [List.mem_cons,List.not_mem_nil,or_false] at left right
  rcases left with rfl | rfl
  · exact right.elim (option_fixed_disjoint hm (v,true)).1 (option_fixed_disjoint hm (v,true)).2
  · exact right.elim (option_fixed_disjoint hm (v,false)).1 (option_fixed_disjoint hm (v,false)).2

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph
