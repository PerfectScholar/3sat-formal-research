import ResidualColourHallPhaseBarrier
import ResidualColourCutFactor

/-! Three non-bipartite blocks joined to a common vertex by three bridges. -/
namespace CanonicalResidual.ColourApexFold.CutFactor.JoinedTripartite

open TwoPortProjection.Discovery (component mem_component)

def role (k : Nat) : Fin 3 := if k < 2 then 0 else if k < 5 then 1 else 2

def links : List Edge :=
  [0,1].flatMap (fun a => [2,3,4,5,6,7].map (a,·)) ++
  [2,3,4].flatMap (fun a => [5,6,7].map (a,·))

def vertex (i : Fin 3) (k : Nat) : Nat := 8*i.val+1+k

def arm (i : Fin 3) : List Nat := (List.range 8).map (vertex i)

def body (i : Fin 3) : List Nat := [2,3,4,5,6,7].map (vertex i)

def armEdges (i : Fin 3) : List Edge := links.map (fun e => (vertex i e.1,vertex i e.2))

def joined : Graph :=
  (List.range 25,(List.finRange 3).flatMap fun i => (0,vertex i 0)::armEdges i)

theorem links_roles {e : Edge} (used : e ∈ links) :
    e.1 < 8 ∧ e.2 < 8 ∧ role e.1 ≠ role e.2 := by
  have checked : links.all (fun e => decide (e.1 < 8 ∧ e.2 < 8 ∧ role e.1 ≠ role e.2)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked e used)

theorem links_cross {a b : Nat} (ha : a < 8) (hb : b < 8) (lt : (role a).val < (role b).val) :
    (a,b) ∈ links := by
  have checked : ∀ i j : Fin 8,(role i.val).val < (role j.val).val → (i.val,j.val) ∈ links :=
    by decide +kernel
  exact checked ⟨a,ha⟩ ⟨b,hb⟩ lt

theorem arm_offset (i : Fin 3) {k : Nat} (hk : k < 8) : vertex i k ∈ arm i :=
  List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩

theorem arm_view {i : Fin 3} {v : Nat} (used : v ∈ arm i) :
    ∃ k < 8,vertex i k = v := by
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp used
  exact ⟨k,List.mem_range.mp hk,eq⟩

theorem body_view {i : Fin 3} {v : Nat} :
    v ∈ body i ↔ ∃ k,2 ≤ k ∧ k < 8 ∧ vertex i k = v := by
  simp only [body,List.mem_map]
  constructor
  · rintro ⟨k,used,eq⟩
    have steps : ([2,3,4,5,6,7] : List Nat).all (fun a => decide (2 ≤ a ∧ a < 8)) = true := by decide +kernel
    have range : 2 ≤ k ∧ k < 8 := of_decide_eq_true (List.all_eq_true.mp steps k used)
    exact ⟨k,range.1,range.2,eq⟩
  · rintro ⟨k,l,h,eq⟩
    refine ⟨k,?_,eq⟩
    interval_cases k <;> decide

theorem offset_live (i : Fin 3) {k : Nat} (hk : k < 8) : vertex i k ∈ joined.1 := by
  apply List.mem_range.mpr
  have bound := i.isLt
  unfold vertex
  omega

theorem vertex_view {v : Nat} (live : v ∈ joined.1) (notRoot : v ≠ 0) :
    ∃ i : Fin 3,∃ k < 8,v = vertex i k := by
  have up : v < 25 := List.mem_range.mp live
  have lim : (v-1)/8 < 3 := by omega
  refine ⟨⟨(v-1)/8,lim⟩,(v-1)%8,by omega,?_⟩
  dsimp only [vertex]
  omega

theorem index_of (i : Fin 3) {k : Nat} (hk : k < 8) : (vertex i k-1)%8 = k := by
  unfold vertex
  omega

theorem root_outside (i : Fin 3) : 0 ∉ arm i := by
  rintro used
  obtain ⟨k,_,eq⟩ := arm_view used
  unfold vertex at eq
  omega

theorem unique_arm {i j : Fin 3} {v : Nat} (a : v ∈ arm i) (b : v ∈ arm j) : i = j := by
  obtain ⟨k,hk,eq⟩ := arm_view a
  obtain ⟨l,hl,same⟩ := arm_view b
  unfold vertex at eq same
  apply Fin.ext
  omega

theorem edge_view {u v : Nat} (used : (u,v) ∈ joined.2) :
    (∃ i : Fin 3,u = 0 ∧ v = vertex i 0) ∨
      ∃ (i : Fin 3) (a b : Nat),(a,b) ∈ links ∧ u = vertex i a ∧ v = vertex i b := by
  obtain ⟨i,_,onArm⟩ := List.mem_flatMap.mp used
  rcases List.mem_cons.mp onArm with bridge | internal
  · exact .inl ⟨i,congrArg Prod.fst bridge,congrArg Prod.snd bridge⟩
  · obtain ⟨⟨a,b⟩,there,eq⟩ := List.mem_map.mp internal
    exact .inr ⟨i,a,b,there,(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩

theorem root_edge (i : Fin 3) : adjacent joined 0 (vertex i 0) = true :=
  adjacent_iff.mpr (.inl (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_cons_self ..⟩))

theorem offset_edge (i : Fin 3) {a b : Nat} (used : (a,b) ∈ links) :
    adjacent joined (vertex i a) (vertex i b) = true :=
  adjacent_iff.mpr (.inl (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
    List.mem_cons_of_mem _ (List.mem_map_of_mem used)⟩))

theorem adjacent_offsets (i : Fin 3) {a b : Nat} (ha : a < 8) (hb : b < 8)
    (different : role a ≠ role b) : adjacent joined (vertex i a) (vertex i b) = true := by
  have ne : (role a).val ≠ (role b).val := fun eq => different (Fin.ext eq)
  rcases lt_or_gt_of_ne ne with first | second
  · exact offset_edge i (links_cross ha hb first)
  · exact (adjacent_symm _ _ _).trans (offset_edge i (links_cross hb ha second))

theorem joined_scope : PairQuotient.ScopedEdges joined := by
  rintro ⟨u,v⟩ used
  rcases edge_view used with ⟨i,rfl,rfl⟩ | ⟨i,a,b,h,rfl,rfl⟩
  · exact ⟨by change (0 : Nat) ∈ joined.1; decide,offset_live i (by decide)⟩
  · exact ⟨offset_live i (links_roles h).1,offset_live i (links_roles h).2.1⟩

theorem joined_loopless (v : Nat) (_ : v ∈ joined.1) : adjacent joined v v = false := by
  apply Bool.eq_false_iff.mpr
  intro loop
  have both := (adjacent_iff.mp loop).elim id id
  rcases edge_view both with ⟨i,root,hook⟩ | ⟨i,a,b,used,left,right⟩
  · unfold vertex at hook
    omega
  · have eq : a = b := by unfold vertex at left right; omega
    subst b
    exact (links_roles used).2.2 rfl

theorem arm_closed (i : Fin 3) : OnePortPeel.Enclosed joined (some 0) (arm i) := by
  have guard (j : Fin 3) {u v : Nat} (on₁ : u ∈ arm i) (on₂ : u ∈ arm j) (other : v ∈ arm j) :
      some 0 = some v ∨ v ∈ arm i := by
    have same := unique_arm on₁ on₂
    exact .inr (same.symm ▸ other)
  refine ⟨List.ne_nil_of_mem (arm_offset i (k := 0) (by decide)),?_,?_,?_⟩
  · intro v used
    obtain ⟨k,small,rfl⟩ := arm_view used
    exact offset_live i small
  · intro v same
    have root := (Option.some.inj same).symm
    subst v
    exact ⟨by decide,root_outside i⟩
  · intro u hu v _ edge
    rcases adjacent_iff.mp edge with dir | rev
    · rcases edge_view dir with ⟨j,rfl,rfl⟩ | ⟨j,a,b,used,rfl,rfl⟩
      · exact (root_outside i hu).elim
      · exact guard j hu (arm_offset j (links_roles used).1) (arm_offset j (links_roles used).2.1)
    · rcases edge_view rev with ⟨j,rfl,rfl⟩ | ⟨j,a,b,used,rfl,rfl⟩
      · exact .inl rfl
      · exact guard j hu (arm_offset j (links_roles used).2.1) (arm_offset j (links_roles used).1)

private theorem exits_triangle {a b c : Fin 2} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  revert a b c
  decide +kernel

theorem arm_is_not_bipartite (i : Fin 3) : ¬ Colourable (induce joined (arm i)) 2 := by
  rintro ⟨paint,good⟩
  have one := arm_offset i (k := 0) (by decide)
  have two := arm_offset i (k := 2) (by decide)
  have three := arm_offset i (k := 5) (by decide)
  exact exits_triangle
    (good _ one _ two ((induced_adjacent one two).trans (offset_edge i (by decide : (0,2) ∈ links))))
    (good _ one _ three ((induced_adjacent one three).trans (offset_edge i (by decide : (0,5) ∈ links))))
    (good _ two _ three ((induced_adjacent two three).trans (offset_edge i (by decide : (2,5) ∈ links))))

theorem joined_connected : joined.1 ⊆ component (joined,0) := by
  intro v live
  apply mem_component.mpr
  refine ⟨live,?_⟩
  by_cases root : v = 0
  · subst v
    exact .refl
  obtain ⟨i,k,hk,rfl⟩ := vertex_view live root
  have hook : vertex i 0 ∈ component (joined,0) :=
    mem_component.mpr ⟨offset_live i (by decide),.tail .refl (adjacent_iff.mp (root_edge i))⟩
  have path := (mem_component.mp hook).2
  by_cases group : k < 2
  · have toTwo := path.tail (adjacent_iff.mp (offset_edge i (by decide : (0,2) ∈ links)))
    have roles : role 2 ≠ role k := by simp [role,group]
    exact toTwo.tail (adjacent_iff.mp (adjacent_offsets i (by decide) hk roles))
  · have roles : role 0 ≠ role k := by
      by_cases b : k < 5 <;> simp [role,group,b]
    exact path.tail (adjacent_iff.mp (adjacent_offsets i (by decide) hk roles))

def baseline (v : Nat) : Fin 3 := if v = 0 then 2 else role ((v-1)%8)

theorem baseline_offset (i : Fin 3) {k : Nat} (hk : k < 8) : baseline (vertex i k) = role k := by
  have notRoot : vertex i k ≠ 0 := by unfold vertex; omega
  simp only [baseline,ite_eq_right notRoot,index_of i hk]

theorem baseline_proper : Proper joined baseline := by
  have proper {u v : Nat} (used : (u,v) ∈ joined.2) : baseline u ≠ baseline v := by
    rcases edge_view used with ⟨i,rfl,rfl⟩ | ⟨i,a,b,h,rfl,rfl⟩
    · rw [baseline_offset i (by decide : 0 < 8)]
      decide
    · have tags := links_roles h
      rw [baseline_offset i tags.1,baseline_offset i tags.2.1]
      exact tags.2.2
  intro u _ v _ edge
  exact (adjacent_iff.mp edge).elim proper (fun rev => (proper rev).symm)

end CanonicalResidual.ColourApexFold.CutFactor.JoinedTripartite
