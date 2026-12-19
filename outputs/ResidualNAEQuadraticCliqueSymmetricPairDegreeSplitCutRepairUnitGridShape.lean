import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairUnitGridGlobal

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.UnitGrid

open FixedDemand

set_option maxHeartbeats 2500000

def hEdge (v r c : Nat) : Key × Nat := ((H v r c,H v r (c+1)),1)

def joinEdge (v r c : Nat) : Key × Nat := ((H v r c,V v r c),1)

def vEdge (v r c : Nat) : Key × Nat := ((V v r c,V v (r+1) c),1)

private theorem hEdge_inj {v r c v' r' c' : Nat} (hit : hEdge v r c = hEdge v' r' c') :
    v = v' ∧ r = r' ∧ c = c' := by
  have source := congrArg (fun e : Key × Nat => e.1.1) hit
  simpa only [hEdge,H,grid_name_inj,and_true] using source

private theorem joinEdge_inj {v r c v' r' c' : Nat} (hit : joinEdge v r c = joinEdge v' r' c') :
    v = v' ∧ r = r' ∧ c = c' := by
  have source := congrArg (fun e : Key × Nat => e.1.1) hit
  simpa only [joinEdge,H,grid_name_inj,and_true] using source

private theorem vEdge_inj {v r c v' r' c' : Nat} (hit : vEdge v r c = vEdge v' r' c') :
    v = v' ∧ r = r' ∧ c = c' := by
  have source := congrArg (fun e : Key × Nat => e.1.1) hit
  simpa only [vEdge,V,grid_name_inj,and_true] using source

theorem row_mem {v r width : Nat} {e : Key × Nat} (inside : e ∈ rowWires v r width) :
    (∃ c, hEdge v r c = e) ∨ ∃ c, joinEdge v r c = e := by
  rcases List.mem_append.mp inside with left | right
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp left
    exact .inl ⟨c,rfl⟩
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp right
    exact .inr ⟨c,rfl⟩

theorem col_mem {v c height : Nat} {e : Key × Nat} (inside : e ∈ vert v c height) :
    ∃ r, vEdge v r c = e := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp inside
  exact ⟨r,rfl⟩

private theorem row_source {v r width : Nat} {e : Key × Nat} (inside : e ∈ rowWires v r width) :
    ∃ c, e.1.1 = H v r c := by
  rcases row_mem inside with ⟨c,rfl⟩ | ⟨c,rfl⟩ <;> exact ⟨c,rfl⟩

private theorem col_source {v c height : Nat} {e : Key × Nat} (inside : e ∈ vert v c height) :
    ∃ r, e.1.1 = V v r c := by
  obtain ⟨r,rfl⟩ := col_mem inside
  exact ⟨r,rfl⟩

private theorem row_nodup (v r width : Nat) : (rowWires v r width).Nodup := by
  unfold rowWires
  refine List.nodup_append.mpr ⟨?_,?_,?_⟩
  · apply List.nodup_range.map
    intro a b eq
    exact (hEdge_inj eq).2.2
  · apply List.nodup_range.map
    intro a b eq
    exact (joinEdge_inj eq).2.2
  · intro e ha f hb same
    subst f
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,_,eq⟩ := List.mem_map.mp hb
    have target := congrArg (fun e : Key × Nat => e.1.2) eq
    simp only [H,V,grid_name_inj] at target
    omega

private theorem col_nodup (v c height : Nat) : (vert v c height).Nodup := by
  apply List.nodup_range.map
  intro a b eq
  exact (vEdge_inj eq).2.1

theorem grid_mem {v height width : Nat} {e : Key × Nat} (inside : e ∈ gridWires v height width) :
    (∃ r c, hEdge v r c = e) ∨ (∃ r c, joinEdge v r c = e) ∨ (∃ r c, vEdge v r c = e) := by
  rcases List.mem_append.mp inside with left | right
  · obtain ⟨r,_,mem⟩ := List.mem_flatMap.mp left
    rcases row_mem mem with ⟨c,eq⟩ | ⟨c,eq⟩
    · exact Or.inl ⟨r,c,eq⟩
    · exact Or.inr (Or.inl ⟨r,c,eq⟩)
  · obtain ⟨c,_,mem⟩ := List.mem_flatMap.mp right
    obtain ⟨r,eq⟩ := col_mem mem
    exact Or.inr (Or.inr ⟨r,c,eq⟩)

private theorem grid_source {v height width : Nat} {e : Key × Nat} (inside : e ∈ gridWires v height width) :
    owner e.1.1 = v := by
  rcases grid_mem inside with ⟨r,c,rfl⟩ | ⟨r,c,rfl⟩ | ⟨r,c,rfl⟩ <;>
    simp only [hEdge,joinEdge,vEdge,H,V,owner_name]

theorem grid_nodup (v height width : Nat) : (gridWires v height width).Nodup := by
  unfold gridWires
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun r _ => row_nodup v r width,List.nodup_range.imp ?_⟩
    intro a b apart
    apply List.disjoint_left.mpr
    intro e ha hb
    obtain ⟨x,hx⟩ := row_source ha
    obtain ⟨y,hy⟩ := row_source hb
    have eq := hx.symm.trans hy
    exact apart (grid_name_inj.mp eq).2.1
  · apply List.nodup_flatMap.mpr
    refine ⟨fun c _ => col_nodup v c height,List.nodup_range.imp ?_⟩
    intro a b apart
    apply List.disjoint_left.mpr
    intro e ha hb
    obtain ⟨x,hx⟩ := col_source ha
    obtain ⟨y,hy⟩ := col_source hb
    have eq := hx.symm.trans hy
    exact apart (grid_name_inj.mp eq).2.2.1
  · intro e ha f hb same
    subst f
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨x,hx⟩ := row_source ha
    obtain ⟨y,hy⟩ := col_source hb
    have eq := hx.symm.trans hy
    have impossible := (grid_name_inj.mp eq).2.2.2
    omega

theorem inner_mem {q : Network} {e : Key × Nat} (inside : e ∈ innerWires q) :
    (∃ v r c, hEdge v r c = e) ∨ (∃ v r c, joinEdge v r c = e) ∨ (∃ v r c, vEdge v r c = e) := by
  obtain ⟨v,_,mem⟩ := List.mem_flatMap.mp inside
  rcases grid_mem mem with ⟨r,c,eq⟩ | ⟨r,c,eq⟩ | ⟨r,c,eq⟩
  · exact .inl ⟨v,r,c,eq⟩
  · exact .inr (.inl ⟨v,r,c,eq⟩)
  · exact .inr (.inr ⟨v,r,c,eq⟩)

theorem inner_nodup (q : Network) : (innerWires q).Nodup := by
  unfold innerWires
  apply List.nodup_flatMap.mpr
  refine ⟨fun v _ => grid_nodup v (height q) (width q),(List.nodup_dedup _).imp ?_⟩
  intro a b apart
  apply List.disjoint_left.mpr
  intro e ha hb
  exact apart ((grid_source ha).symm.trans (grid_source hb))

theorem inner_unit (q : Network) {e : Key × Nat} (inside : e ∈ innerWires q) : e.2 = 1 := by
  rcases inner_mem inside with ⟨v,r,c,rfl⟩ | ⟨v,r,c,rfl⟩ | ⟨v,r,c,rfl⟩ <;> rfl

theorem split_unit (q : Network) (unit : UnitData q) : UnitData (splitNetwork q) := by
  constructor
  · intro d hit
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit
    change p.1.2 = 1
    exact unit.1 p.1 (List.fst_mem_of_mem_zipIdx hp)
  · intro w hit
    rcases List.mem_append.mp hit with outer | inner
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp outer
      change p.1.2 = 1
      exact unit.2 p.1 (List.fst_mem_of_mem_zipIdx hp)
    · exact inner_unit q inner

#print axioms grid_nodup
#print axioms inner_nodup
#print axioms split_unit

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.UnitGrid
