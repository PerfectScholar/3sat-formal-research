import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairUnitGridShape

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.UnitGrid

open FixedDemand

set_option maxHeartbeats 3500000

def touches (p : Nat) (e : Key × Nat) : Bool := e.1.1 == p || e.1.2 == p

def incident (ws : Wires) (p : Nat) : Wires := ws.filter (touches p)

private theorem incident_mem {ws : Wires} {p : Nat} {e : Key × Nat} :
    e ∈ incident ws p ↔ e ∈ ws ∧ (e.1.1 = p ∨ e.1.2 = p) := by
  simp [incident,touches]

private theorem h_candidates (q : Network) (v r c : Nat) :
    incident (innerWires q) (H v r c) ⊆ [hEdge v r c,hEdge v r (c-1),joinEdge v r c] := by
  intro e he
  obtain ⟨mem,hit⟩ := incident_mem.mp he
  rcases inner_mem mem with ⟨a,b,j,rfl⟩ | ⟨a,b,j,rfl⟩ | ⟨a,b,j,rfl⟩
  · simp only [hEdge,H,grid_name_inj,and_true] at hit
    rcases hit with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,h⟩
    · simp
    · rw [show j = c-1 by omega]
      simp
  · simp only [joinEdge,H,V,grid_name_inj,and_true,Nat.one_ne_zero,and_false,or_false] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    simp
  · simp [vEdge,H,V,grid_name_inj] at hit

private theorem v_candidates (q : Network) (v r c : Nat) :
    incident (innerWires q) (V v r c) ⊆
      [joinEdge v r c,vEdge v r c] ++ (if r = 0 then [] else [vEdge v (r-1) c]) := by
  intro e he
  obtain ⟨mem,hit⟩ := incident_mem.mp he
  rcases inner_mem mem with ⟨a,b,j,rfl⟩ | ⟨a,b,j,rfl⟩ | ⟨a,b,j,rfl⟩
  · simp [hEdge,H,V,grid_name_inj] at hit
  · simp only [joinEdge,H,V,grid_name_inj,and_true,Nat.zero_ne_one,and_false,false_or] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    simp
  · simp only [vEdge,V,grid_name_inj,and_true] at hit
    rcases hit with ⟨rfl,rfl,rfl⟩ | ⟨rfl,h,rfl⟩
    · simp
    · have positive : r ≠ 0 := by omega
      rw [show b = r-1 by omega]
      simp [positive]

private theorem inner_h_bound (q : Network) (v r c : Nat) :
    (incident (innerWires q) (H v r c)).length ≤ 3 :=
  ((inner_nodup q).filter _).length_le_of_subset (h_candidates q v r c)

private theorem inner_v_bound (q : Network) (v r c : Nat) :
    (incident (innerWires q) (V v r c)).length ≤ if r = 0 then 2 else 3 := by
  have hit := ((inner_nodup q).filter (touches (V v r c))).length_le_of_subset (v_candidates q v r c)
  by_cases zero : r = 0 <;> simpa [incident,zero] using hit

private theorem zip_index_unique {α : Type} {xs : List α} {p p' : α × Nat}
    (hp : p ∈ xs.zipIdx) (hp' : p' ∈ xs.zipIdx) (same : p.2 = p'.2) : p = p' := by
  rcases p with ⟨a,i⟩
  rcases p' with ⟨b,j⟩
  change i = j at same
  subst j
  have aa := List.mk_mem_zipIdx_iff_getElem?.mp hp
  have bb := List.mk_mem_zipIdx_iff_getElem?.mp hp'
  exact Prod.ext (Option.some.inj (aa.symm.trans bb)) rfl

private theorem outer_nodup (q : Network) : (outerWires q).Nodup := by
  have nd := List.nodup_zipIdx_map_snd q.2
  change ((q.2.zipIdx.map Prod.snd).Pairwise (· ≠ ·)) at nd
  rw [List.pairwise_map] at nd
  change ((q.2.zipIdx.map (movedWire q.1.length q.2.length)).Pairwise (· ≠ ·))
  rw [List.pairwise_map]
  apply nd.imp
  intro a b diff eq
  have source := congrArg (fun e : Key × Nat => e.1.1) eq
  have info := grid_name_inj.mp source
  exact diff (by omega)

theorem unique_demand_sites (q : Network) : ((outerDemands q).map Prod.fst).Nodup := by
  have nd := List.nodup_zipIdx_map_snd q.1
  change ((q.1.zipIdx.map Prod.snd).Pairwise (· ≠ ·)) at nd
  rw [List.pairwise_map] at nd
  change (((q.1.zipIdx.map movedDemand).map Prod.fst).Pairwise (· ≠ ·))
  rw [List.pairwise_map,List.pairwise_map]
  apply nd.imp
  intro a b diff eq
  exact diff (grid_name_inj.mp eq).2.2.1

private theorem outer_shared {q : Network} {p : Nat} {a b : Key × Nat}
    (ha : a ∈ incident (outerWires q) p) (hb : b ∈ incident (outerWires q) p) : a = b := by
  obtain ⟨aMem,aHit⟩ := incident_mem.mp ha
  obtain ⟨bMem,bHit⟩ := incident_mem.mp hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp aMem
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp bMem
  have hxBound := List.snd_lt_of_mem_zipIdx hx
  have hyBound := List.snd_lt_of_mem_zipIdx hy
  have same : x.2 = y.2 := by
    rcases aHit with aHit | aHit <;> rcases bHit with bHit | bHit
    all_goals
      have eq := aHit.trans bHit.symm
      have indices := (grid_name_inj.mp eq).2.2.1
      omega
  rw [zip_index_unique hx hy same]

theorem outer_incident_bound (q : Network) (p : Nat) :
    (incident (outerWires q) p).length ≤ 1 := by
  cases rows : incident (outerWires q) p with
  | nil => simp
  | cons first rest =>
    have head : first ∈ incident (outerWires q) p := rows.symm ▸ List.mem_cons_self
    have all : incident (outerWires q) p ⊆ [first] := by
      intro e he
      exact List.mem_singleton.mpr (outer_shared he head)
    have bound := ((outer_nodup q).filter (touches p)).length_le_of_subset all
    change (incident (outerWires q) p).length ≤ 1 at bound
    rwa [rows] at bound

theorem outer_top {q : Network} {p : Nat} {e : Key × Nat} (hit : e ∈ incident (outerWires q) p) :
    ∃ v c, p = V v 0 c := by
  obtain ⟨mem,located⟩ := incident_mem.mp hit
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
  rcases located with h | h
  · exact ⟨_,_,h.symm⟩
  · exact ⟨_,_,h.symm⟩

private theorem outer_h_zero (q : Network) (v r c : Nat) :
    incident (outerWires q) (H v r c) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hit
  obtain ⟨v',c',eq⟩ := outer_top hit
  simp [H,V,grid_name_inj] at eq

private theorem outer_v_zero {q : Network} {v r c : Nat} (nonzero : r ≠ 0) :
    incident (outerWires q) (V v r c) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hit
  obtain ⟨v',c',eq⟩ := outer_top hit
  exact nonzero (grid_name_inj.mp eq).2.1

private theorem inner_position {q : Network} {p : Nat} {e : Key × Nat} (hit : e ∈ incident (innerWires q) p) :
    (∃ v r c, p = H v r c) ∨ ∃ v r c, p = V v r c := by
  obtain ⟨mem,located⟩ := incident_mem.mp hit
  rcases inner_mem mem with ⟨v,r,c,rfl⟩ | ⟨v,r,c,rfl⟩ | ⟨v,r,c,rfl⟩
  · rcases located with h | h
    · exact .inl ⟨v,r,c,h.symm⟩
    · exact .inl ⟨v,r,c+1,h.symm⟩
  · rcases located with h | h
    · exact .inl ⟨v,r,c,h.symm⟩
    · exact .inr ⟨v,r,c,h.symm⟩
  · rcases located with h | h
    · exact .inr ⟨v,r,c,h.symm⟩
    · exact .inr ⟨v,r+1,c,h.symm⟩

private theorem split_incident_append (q : Network) (p : Nat) :
    incident (splitNetwork q).2 p = incident (outerWires q) p++incident (innerWires q) p := by
  simp only [incident,splitNetwork,List.filter_append]

theorem split_degree_three (q : Network) (p : Nat) : (incident (splitNetwork q).2 p).length ≤ 3 := by
  cases e : incident (splitNetwork q).2 p with
  | nil => simp
  | cons w ws =>
    have member : w ∈ incident (splitNetwork q).2 p := e.symm ▸ List.mem_cons_self
    rw [split_incident_append,List.mem_append] at member
    have shape : (∃ v r c, p = H v r c) ∨ ∃ v r c, p = V v r c := by
      rcases member with outer | inner
      · obtain ⟨v,c,eq⟩ := outer_top outer
        exact Or.inr ⟨v,0,c,eq⟩
      · exact inner_position inner
    rw [← e,split_incident_append,List.length_append]
    rcases shape with ⟨v,r,c,rfl⟩ | ⟨v,r,c,rfl⟩
    · rw [outer_h_zero,List.length_nil,Nat.zero_add]
      exact inner_h_bound q v r c
    · have inner := inner_v_bound q v r c
      by_cases zero : r = 0
      · subst r
        have outer := outer_incident_bound q (V v 0 c)
        simp only [ite_true] at inner
        omega
      · rw [outer_v_zero zero,List.length_nil,Nat.zero_add]
        simpa only [zero,ite_false] using inner

def UnitSparseData (q : Network) : Prop :=
  UnitData q ∧ (q.1.map Prod.fst).Nodup ∧ ∀ v, (incident q.2 v).length ≤ 3

theorem split_sparse (q : Network) (unit : UnitData q) : UnitSparseData (splitNetwork q) :=
  ⟨split_unit q unit,unique_demand_sites q,split_degree_three q⟩

#print axioms unique_demand_sites
#print axioms split_degree_three
#print axioms split_sparse

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.UnitGrid
