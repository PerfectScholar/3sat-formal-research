import ResidualColourHallFixedSupport

/-! Three attached complete bipartite blocks leave one fully flexible core under every two pins. -/
namespace CanonicalResidual.ColourApexFold.ColourDomain.HallPeel.DenseControl

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private def first (i : Fin 3) : Nat := 8*i.val+1

private def arm (i : Fin 3) : List Nat := (List.range 8).map (first i + ·)

private def body (i : Fin 3) : List Nat := (arm i).filter (· != first i)

private def right (i : Fin 3) (x : Nat) : Bool := decide (first i + 4 ≤ x)

def joinedBlocks : Graph :=
  (List.range 25,(List.finRange 3).flatMap fun i =>
    (0,first i) :: (List.range 4).flatMap (fun l =>
      (List.range 4).map fun r => (first i+l, first i+4+r)))



private theorem arm_offset (i : Fin 3) {k : Nat} (small : k < 8) : first i+k ∈ arm i :=
  List.mem_map.mpr ⟨k,List.mem_range.mpr small,rfl⟩

private theorem body_offset (i : Fin 3) {k : Nat} (positive : 0 < k) (small : k < 8) :
    first i+k ∈ body i :=
  List.mem_filter.mpr ⟨arm_offset i small,bne_iff_ne.mpr (by omega)⟩

private theorem offset_live (i : Fin 3) {k : Nat} (small : k < 8) : first i+k ∈ joinedBlocks.1 := by
  apply List.mem_range.mpr
  have top := i.isLt
  unfold first
  omega

private theorem vertex_view {v : Nat} (live : v ∈ joinedBlocks.1) (notRoot : v ≠ 0) :
    ∃ i : Fin 3,∃ k < 8,v = first i+k := by
  have up : v < 25 := List.mem_range.mp live
  have lim : (v-1)/8 < 3 := by omega
  refine ⟨⟨(v-1)/8,lim⟩,(v-1)%8,by omega,?_⟩
  dsimp only [first]
  omega

private theorem root_edge (i : Fin 3) : adjacent joinedBlocks 0 (first i) = true :=
  adjacent_iff.mpr (.inl (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_cons_self ..⟩))

private theorem cross (i : Fin 3) {l r : Nat} (left : l < 4) (right : r < 4) :
    adjacent joinedBlocks (first i+l) (first i+4+r) = true :=
  adjacent_iff.mpr (.inl (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨l,List.mem_range.mpr left,List.mem_map_of_mem (List.mem_range.mpr right)⟩)⟩))

private theorem only_one_arm {i j : Fin 3} {v : Nat} (a : v ∈ arm i) (b : v ∈ arm j) : i = j := by
  have range {k : Fin 3} (used : v ∈ arm k) : first k ≤ v ∧ v < first k+8 := by
    obtain ⟨n,hn,eq⟩ := List.mem_map.mp used
    have low := List.mem_range.mp hn
    change first k+n = v at eq
    omega
  have ai := range a
  have bi := range b
  unfold first at ai bi
  apply Fin.ext
  omega


private theorem e_parts {x y : Nat} (edge : (x,y) ∈ joinedBlocks.2) :
    (∃ j : Fin 3,x = 0 ∧ y = first j) ∨
      ∃ (j : Fin 3) (l r : Nat),l < 4 ∧ r < 4 ∧ x = first j+l ∧ y = first j+4+r := by
  obtain ⟨j,_,within⟩ := List.mem_flatMap.mp edge
  rcases List.mem_cons.mp within with hook | inner
  · exact .inl ⟨j,congrArg Prod.fst hook,congrArg Prod.snd hook⟩
  · obtain ⟨l,hl,near⟩ := List.mem_flatMap.mp inner
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp near
    exact .inr ⟨j,l,r,List.mem_range.mp hl,List.mem_range.mp hr,
      (congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩

private theorem root_misses (i : Fin 3) : 0 ∉ arm i := by
  intro root
  obtain ⟨k,_,eq⟩ := List.mem_map.mp root
  dsimp [first] at eq
  omega

private theorem arm_flag_else {i j : Fin 3} {v : Nat} (apart : i ≠ j) (inOther : v ∈ arm j) :
    (arm i).contains v = false :=
  Bool.eq_false_iff.mpr (fun inLocal => apart (only_one_arm (List.contains_iff_mem.mp inLocal) inOther))

theorem joined_blocks_connected :
    joinedBlocks.1 ⊆ TwoPortProjection.Discovery.component (joinedBlocks,0) := by
  intro v live
  apply TwoPortProjection.Discovery.mem_component.mpr
  refine ⟨live,?_⟩
  by_cases root : v = 0
  · subst v
    exact .refl
  obtain ⟨i,k,top,rfl⟩ := vertex_view live root
  have centre : first i ∈ TwoPortProjection.Discovery.component (joinedBlocks,0) :=
    TwoPortProjection.Discovery.mem_component.mpr
      ⟨by simpa only [Nat.add_zero] using offset_live i (k := 0) (by decide),
        .tail .refl (adjacent_iff.mp (root_edge i))⟩
  have hook := (TwoPortProjection.Discovery.mem_component.mp centre).2
  by_cases left : k < 4
  · have toRight := hook.tail (adjacent_iff.mp (show adjacent joinedBlocks (first i) (first i+4) = true from
      by simpa only [Nat.add_zero] using cross i (l := 0) (r := 0) (by decide) (by decide)))
    have across : adjacent joinedBlocks (first i+k) (first i+4) = true := by
      simpa only [Nat.add_zero] using cross i left (r := 0) (by decide)
    exact toRight.tail (adjacent_iff.mp ((adjacent_symm joinedBlocks _ _).trans across))
  · have across : adjacent joinedBlocks (first i) (first i+(4+(k-4))) = true := by
      simpa only [Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (cross i (l := 0) (r := k-4) (by decide) (by omega))
    have same : 4+(k-4) = k := by omega
    rw [same] at across
    exact hook.tail (adjacent_iff.mp across)

private def avoid (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2


private def role (i : Fin 3) (v : Nat) : Nat :=
  if v = 0 then 0 else if v = first i then 1 else if right i v then 3 else 2

private def tone (side : Bool) (root colour : Fin 3) (r : Nat) : Fin 3 :=
  if r = 0 then root
  else if r = 1 then avoid root colour
  else if r = 3 then if side then colour else avoid colour (avoid root colour)
  else if side then avoid root colour else colour

private def preset (i : Fin 3) (side : Bool) (root colour : Fin 3) (v : Nat) : Fin 3 :=
  tone side root colour (role i v)

private def rolesLink (a b : Nat) : Bool := (a == 0 && b == 1) || ((a == 1 || a == 2) && b == 3)

private def geometry (i : Fin 3) (e : Edge) : Bool :=
  let inside := (arm i).contains
  if inside e.1 || inside e.2 then
    ((e.1 == 0 || inside e.1) && (e.2 == 0 || inside e.2)) && rolesLink (role i e.1) (role i e.2)
  else true


private theorem geometry_check (i : Fin 3) : joinedBlocks.2.all (geometry i) = true := by
  apply List.all_eq_true.mpr
  intro e used
  rcases e with ⟨x,y⟩
  have rootFlag : (arm i).contains 0 = false := Bool.eq_false_iff.mpr
    (fun h => root_misses i (List.contains_iff_mem.mp h))
  rcases e_parts used with ⟨j,rfl,rfl⟩ | ⟨j,l,r,hl,hr,rfl,rfl⟩
  · have hook : first j ∈ arm j := by simpa only [Nat.add_zero] using arm_offset j (k := 0) (by decide)
    by_cases same : i = j
    · subst j
      have inLocal := List.contains_iff_mem.mpr hook
      have rootTag : role i 0 = 0 := by simp [role]
      have hookTag : role i (first i) = 1 := by simp [role,first]
      simp [geometry,rootFlag,inLocal,rolesLink,rootTag,hookTag,hook,root_misses i]
    · have out := arm_flag_else same hook
      simp only [geometry,rootFlag,out,Bool.false_or,Bool.false_eq_true,ite_false]
  · have left : first j+l ∈ arm j := arm_offset j (by omega)
    have rightIn : first j+4+r ∈ arm j := by
      simpa only [Nat.add_assoc] using arm_offset j (k := 4+r) (by omega)
    by_cases same : i = j
    · subst j
      have al := List.contains_iff_mem.mpr left
      have ar := List.contains_iff_mem.mpr rightIn
      have ac : role i (first i+l) = 1 ∨ role i (first i+l) = 2 := by
        by_cases h : l = 0
        · left
          simp [role,h,first]
        · right
          have notRoot : first i+l ≠ 0 := by unfold first; omega
          have notHook : first i+l ≠ first i := by omega
          have guard : ¬ first i+4 ≤ first i+l := by omega
          have noRight : right i (first i+l) = false := by simp [right,guard]
          simp [role,notRoot,notHook,noRight]
      have bc : role i (first i+4+r) = 3 := by
        have notRoot : first i+4+r ≠ 0 := by omega
        have notHook : first i+4+r ≠ first i := by omega
        simp [role,notRoot,notHook,right]
      rcases ac with tags | tags
      · simp [geometry,al,ar,rolesLink,tags,bc,left,rightIn]
      · simp [geometry,al,ar,rolesLink,tags,bc,left,rightIn]
    · have noLeft := arm_flag_else same left
      have noRight := arm_flag_else same rightIn
      simp only [geometry,noLeft,noRight,Bool.false_or,Bool.false_eq_true,ite_false]

private theorem role_range (i : Fin 3) (v : Nat) : role i v < 4 := by
  unfold role
  split
  · decide
  · split
    · decide
    · split <;> decide


private theorem tone_works (side : Bool) (root colour : Fin 3) (a b : Fin 4)
    (edge : rolesLink a.val b.val = true) :
    tone side root colour a.val ≠ tone side root colour b.val := by
  have distinct : ∀ a b : Fin 3,avoid a b ≠ a ∧ avoid a b ≠ b := by decide +kernel
  have d := distinct root colour
  have later := distinct colour (avoid root colour)
  simp only [rolesLink,Bool.or_eq_true_iff,Bool.and_eq_true_iff,beq_iff_eq] at edge
  rcases edge with ⟨ha,hb⟩ | ⟨ha | ha,hb⟩ <;>
    cases side <;> simp [ha,hb,tone,d.1.symm,d.2,d.2.symm,later.1.symm,later.2.symm]

private theorem recolour (i : Fin 3) {v : Nat} (inBody : v ∈ body i) (colour : Fin 3)
    {before : Nat → Fin 3} (proper : Proper joinedBlocks before) :
    ∃ f,Proper joinedBlocks f ∧ f v = colour ∧ ∀ x ∉ arm i,f x = before x := by
  let side := right i v
  let saved := preset i side (before 0) colour
  let f (x : Nat) : Fin 3 := if (arm i).contains x then saved x else before x
  have outside (x : Nat) (missed : x ∉ arm i) : f x = before x := by
    have flag : (arm i).contains x = false := Bool.eq_false_iff.mpr (fun h => missed (List.contains_iff_mem.mp h))
    exact ite_eq_right (Bool.eq_false_iff.mp flag)
  have align (x : Nat) (flag : (x == 0 || (arm i).contains x) = true) : f x = saved x := by
    cases present : (arm i).contains x
    · have xZero := (Bool.or_eq_true_iff.mp flag).resolve_right (Bool.eq_false_iff.mp present)
      have eq : x = 0 := beq_iff_eq.mp xZero
      subst x
      calc
        f 0 = before 0 := ite_eq_right (Bool.eq_false_iff.mp present)
        _ = saved 0 := by simp [saved,preset,role,tone]
    · exact ite_eq_left present
  have safe {a b : Nat} (ha : a ∈ joinedBlocks.1) (hb : b ∈ joinedBlocks.1)
      (edge : (a,b) ∈ joinedBlocks.2) : f a ≠ f b := by
    let inside := (arm i).contains
    cases mask : inside a || inside b
    · obtain ⟨ha',hb'⟩ := Bool.or_eq_false_iff.mp mask
      have ha'' : f a = before a := ite_eq_right (Bool.eq_false_iff.mp ha')
      have hb'' : f b = before b := ite_eq_right (Bool.eq_false_iff.mp hb')
      simpa only [ha'',hb''] using proper a ha b hb (adjacent_iff.mpr (.inl edge))
    · have info := List.all_eq_true.mp (geometry_check i) _ edge
      change (if inside a || inside b then
        ((a == 0 || inside a) && (b == 0 || inside b)) && rolesLink (role i a) (role i b) else true) = true at info
      simp only [mask,ite_true] at info
      obtain ⟨available,arcs⟩ := Bool.and_eq_true_iff.mp info
      obtain ⟨al,bl⟩ := Bool.and_eq_true_iff.mp available
      rw [align a al,align b bl]
      exact tone_works side (before 0) colour ⟨role i a,role_range i a⟩ ⟨role i b,role_range i b⟩ arcs
  refine ⟨f,fun a ha b hb link => ?_,?_,outside⟩
  · rcases adjacent_iff.mp link with direct | reverse
    · exact safe ha hb direct
    · exact (safe hb ha reverse).symm
  · obtain ⟨used,notFirst⟩ := List.mem_filter.mp inBody
    have present := List.contains_iff_mem.mpr used
    have away := bne_iff_ne.mp notFirst
    have notZero : v ≠ 0 := by
      obtain ⟨j,_,label⟩ := List.mem_map.mp used
      dsimp [first] at label
      omega
    calc
      f v = saved v := ite_eq_left present
      _ = colour := by
        dsimp only [saved,preset,side]
        unfold role
        rw [ite_eq_right notZero,ite_eq_right away]
        cases goesRight : right i v <;> simp [goesRight,tone]


private def witnesses (base : Nat) (v : Nat) : List Nat :=
  if base+4 ≤ v then [base+1,base+2,base+3] else [base+4,base+5,base+6]

private theorem witness_count (g : Graph) (v : Nat) {ws : List Nat}
    (distinct : ws.Nodup) (len : ws.length = 3)
    (proof : ws.all (fun x => g.1.contains x && adjacent g v x) = true) :
    3 ≤ (neighbourhood g v).length := by
  have names : ws.toFinset ⊆ (neighbourhood g v).toFinset := by
    intro u listed
    obtain ⟨live,near⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp proof u (List.mem_toFinset.mp listed))
    exact List.mem_toFinset.mpr (mem_neighbourhood.mpr ⟨List.contains_iff_mem.mp live,near⟩)
  have enough := Finset.card_le_card names
  have unique : (neighbourhood g v).Nodup := List.nodup_dedup _
  simpa only [List.toFinset_card_of_nodup distinct,List.toFinset_card_of_nodup unique,len] using enough

private theorem witnesses_shape (base v : Nat) :
    (witnesses base v).Nodup ∧ (witnesses base v).length = 3 := by
  unfold witnesses
  split <;> simp


private theorem connected_witnesses (i : Fin 3) {k : Nat} (small : k < 8)
    {w : Nat} (used : w ∈ witnesses (first i) (first i+k)) :
    w ∈ body i ∧ adjacent joinedBlocks (first i+k) w = true := by
  have shape : ∃ j,first i+j = w ∧ 0<j ∧ j<8 ∧ ((k<4 ∧ 4≤j) ∨ (j<4 ∧ 4≤k)) := by
    by_cases big : first i + 4 ≤ first i+k
    · have four : 4 ≤ k := by omega
      rw [witnesses,ite_eq_left big] at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl
      · exact ⟨1,rfl,by omega,by omega,.inr ⟨by omega,four⟩⟩
      · exact ⟨2,rfl,by omega,by omega,.inr ⟨by omega,four⟩⟩
      · exact ⟨3,rfl,by omega,by omega,.inr ⟨by omega,four⟩⟩
    · have little : k < 4 := by omega
      rw [witnesses,ite_eq_right big] at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl
      · exact ⟨4,rfl,by omega,by omega,.inl ⟨little,by omega⟩⟩
      · exact ⟨5,rfl,by omega,by omega,.inl ⟨little,by omega⟩⟩
      · exact ⟨6,rfl,by omega,by omega,.inl ⟨little,by omega⟩⟩
  obtain ⟨j,rfl,positive,up,lanes⟩ := shape
  refine ⟨body_offset i positive up,?_⟩
  rcases lanes with ⟨kl,jr⟩ | ⟨jl,kr⟩
  · have edge := cross i kl (r := j-4) (by omega)
    have same : first i+4+(j-4) = first i+j := by omega
    simpa only [same] using edge
  · have edge := cross i jl (r := k-4) (by omega)
    have same : first i+4+(k-4) = first i+k := by omega
    rw [same] at edge
    exact (adjacent_symm joinedBlocks _ _).trans edge

private theorem degree_checked (i : Fin 3) : DegreeCore joinedBlocks (body i) := by
  have locate (v : Nat) (used : v ∈ body i) : ∃ k < 8,first i+k = v := by
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    exact ⟨k,List.mem_range.mp hk,eq⟩
  refine ⟨fun v used => ?_,fun v used => ?_⟩
  · obtain ⟨k,hk,rfl⟩ := locate v used
    exact offset_live i hk
  obtain ⟨k,hk,rfl⟩ := locate v used
  obtain ⟨unique,len⟩ := witnesses_shape (first i) (first i+k)
  apply witness_count (induce joinedBlocks (body i)) (first i+k) unique len
  apply List.all_eq_true.mpr
  intro u hu
  obtain ⟨live,near⟩ := connected_witnesses i hk hu
  exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr live,
    (induced_adjacent (g := joinedBlocks) used live).trans near⟩


private theorem zero_loops (v : Nat) (_ : v ∈ joinedBlocks.1) : adjacent joinedBlocks v v = false := by
  apply Bool.eq_false_iff.mpr
  intro loop
  have e : (v,v) ∈ joinedBlocks.2 := (adjacent_iff.mp loop).elim id id
  rcases e_parts e with ⟨j,a,b⟩ | ⟨j,l,r,hl,hr,a,b⟩
  · unfold first at b
    omega
  · omega

private theorem nonempty_body (i : Fin 3) : body i ≠ [] :=
  List.ne_nil_of_mem (body_offset i (k := 1) (by decide) (by decide))

private def baseline (x : Nat) : Fin 3 :=
  if x = 0 then 0 else if (x-1)%8 < 4 then 1 else 0

private theorem shade (i : Fin 3) {n : Nat} (small : n < 8) :
    baseline (first i+n) = if n < 4 then 1 else 0 := by
  have nonzero : first i+n ≠ 0 := by unfold first; omega
  have same : (first i+n-1)%8 = n := by unfold first; omega
  simp only [baseline,ite_eq_right nonzero,same]

private theorem baseline_proper : Proper joinedBlocks baseline := by
  have good {a b : Nat} (edge : (a,b) ∈ joinedBlocks.2) : baseline a ≠ baseline b := by
    rcases e_parts edge with ⟨j,rfl,rfl⟩ | ⟨j,l,r,hl,hr,rfl,rfl⟩
    · have other : baseline (first j) = 1 := by simpa only [Nat.add_zero,ite_true]
        using (shade j (n := 0) (by decide))
      rw [other]
      decide
    · have h₁ : baseline (first j+l) = 1 := (shade j (by omega)).trans (ite_eq_left hl)
      have h₂ : baseline (first j+4+r) = 0 := by
        rw [Nat.add_assoc,shade j (by omega),ite_eq_right (by omega : ¬ 4+r < 4)]
      rw [h₁,h₂]
      decide
  intro a _ b _ edge
  exact (adjacent_iff.mp edge).elim good (fun h => (good h).symm)

theorem joined_blocks_colourable : Colourable joinedBlocks 3 := ⟨baseline,baseline_proper⟩

private theorem missed (e : Edge) : ∃ i : Fin 3,e.1 ∉ arm i ∧ e.2 ∉ arm i := by
  have off {x : Nat} {i j : Fin 3} (used : x ∈ arm i) (neq : i ≠ j) : x ∉ arm j :=
    fun also => neq (only_one_arm used also)
  by_cases a : e.1 ∈ arm 0
  · by_cases b : e.2 ∈ arm 1
    · exact ⟨2,off a (by decide),off b (by decide)⟩
    · exact ⟨1,off a (by decide),b⟩
  · by_cases b : e.2 ∈ arm 0
    · by_cases next : e.1 ∈ arm 1
      · exact ⟨2,off next (by decide),off b (by decide)⟩
      · exact ⟨1,next,off b (by decide)⟩
    · exact ⟨0,a,b⟩


theorem joined_blocks_initially_fixed : peelGraph joinedBlocks = joinedBlocks := by
  have edges : PairQuotient.ScopedEdges joinedBlocks := by
    rintro ⟨x,y⟩ used
    rcases e_parts used with ⟨j,rfl,rfl⟩ | ⟨j,l,r,hl,hr,rfl,rfl⟩
    · exact ⟨by decide,by simpa only [Nat.add_zero] using offset_live j (k := 0) (by decide)⟩
    · exact ⟨offset_live j (by omega),by simpa only [Nat.add_assoc] using offset_live j (k := 4+r) (by omega)⟩
  have induced := OnePortPeel.induce_self edges

  have degree : DegreeCore joinedBlocks joinedBlocks.1 := by
    refine ⟨fun _ h => h,fun v h => ?_⟩
    change 3 ≤ (neighbourhood (induce joinedBlocks joinedBlocks.1) v).length
    rw [induced]
    by_cases root : v = 0
    · subst v
      apply witness_count joinedBlocks 0 (ws := [1,9,17]) (by decide) rfl
      apply List.all_eq_true.mpr
      intro u listed
      simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with rfl | rfl | rfl
      · exact Bool.and_eq_true_iff.mpr ⟨by decide,root_edge (0 : Fin 3)⟩
      · exact Bool.and_eq_true_iff.mpr ⟨by decide,root_edge (1 : Fin 3)⟩
      · exact Bool.and_eq_true_iff.mpr ⟨by decide,root_edge (2 : Fin 3)⟩
    · obtain ⟨i,k,up,rfl⟩ := vertex_view h root
      obtain ⟨unique,len⟩ := witnesses_shape (first i) (first i+k)
      apply witness_count joinedBlocks (first i+k) unique len
      apply List.all_eq_true.mpr
      intro u hu
      obtain ⟨live,near⟩ := connected_witnesses i up hu
      exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr ((degree_checked i).1 live),near⟩

  have supported := (stable_full_iff_degree_core zero_loops).mpr degree
  have same : step (joinedBlocks,initialise joinedBlocks) joinedBlocks.1 = joinedBlocks.1 :=
    List.filter_eq_self.mpr (fun v h => by simp only [supported.2 v h,Bool.not_false])
  have full : survivors (joinedBlocks,initialise joinedBlocks) = joinedBlocks.1 :=
    Function.iterate_fixed same _
  change induce joinedBlocks (survivors (joinedBlocks,initialise joinedBlocks)) = joinedBlocks
  rw [full]
  exact induced

attribute [local irreducible] trial afterProbes solveCore shrink forced closeProbes in
private theorem no_phase_accepts {e : Edge} (a : e.1 ∈ joinedBlocks.1) (b : e.2 ∈ joinedBlocks.1)
    (same : Bool) : atPhase (joinedBlocks,initialise joinedBlocks) e same ≠ some true := by
  intro yes
  have fits : Pinned joinedBlocks e same := (phase_exact (g := joinedBlocks) (e := e) (same := same)
    (answer := true) a b yes).mp rfl
  obtain ⟨before,proper,first,second⟩ := fits
  obtain ⟨i,offA,offB⟩ := missed e
  let q : State := (joinedBlocks,seeded (initialise joinedBlocks) e same)
  have flex : FlexibleCore q (body i) := by
    refine ⟨degree_checked i,fun v used => zero_loops v ((degree_checked i).1 used),fun v used c => ?_⟩
    obtain ⟨f,changed,known,stays⟩ := recolour i used c proper
    have firstSame := (stays e.1 offA).trans first
    have secondSame := (stays e.2 offB).trans second
    have all := (initialise_exact joinedBlocks f).mpr changed
    have pinA := (pin_exact (g := joinedBlocks) (p := (e.1,0)) a f).mpr
      ⟨all,congrArg Fin.val firstSame⟩
    have pinB := (pin_exact (g := joinedBlocks) (p := (e.2,(TwoPortProjection.phaseColour same).val)) b f).mpr
      ⟨pinA,congrArg Fin.val secondSame⟩
    exact ⟨f,pinB,known⟩
  have none := trial_misses_flexible_core (nonempty_body i) flex
  change trial q = some true at yes
  rw [none] at yes
  contradiction

attribute [local irreducible] trial afterProbes solveCore shrink forced closeProbes in
private theorem scan_misses : scan (joinedBlocks,initialise joinedBlocks) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro e used
  have live : e.1 ∈ joinedBlocks.1 ∧ e.2 ∈ joinedBlocks.1 := by
    rcases List.mem_append.mp used with p | p
    · have h := TwoPortProjection.Discovery.mem_pairs.mp p
      exact ⟨h.1,h.2.1⟩
    · obtain ⟨f,h,rfl⟩ := List.mem_map.mp p
      have ns := TwoPortProjection.Discovery.mem_pairs.mp h
      exact ⟨ns.2.1,ns.1⟩
  cases found : atPair (joinedBlocks,initialise joinedBlocks) e with
  | none => rfl
  | some answer =>
    have positive : answer = true := (at_pair_exact (g := joinedBlocks) (e := e) live.1 live.2 found).mpr ⟨baseline,baseline_proper⟩
    subst answer
    have split : ∀ x y,combine x y = some true → x = some true ∨ y = some true := by decide +kernel
    rcases split _ _ found with left | right
    · exact (no_phase_accepts live.1 live.2 true left).elim
    · exact (no_phase_accepts live.1 live.2 false right).elim

attribute [local irreducible] trial afterProbes solveCore shrink forced closeProbes in
theorem joined_blocks_undecided : solveGraph joinedBlocks = none := by
  rw [solveGraph,joined_blocks_initially_fixed,solveCore]
  let i : Fin 3 := 0
  let q : State := (joinedBlocks,initialise joinedBlocks)
  have flex : FlexibleCore q (body i) := by
    refine ⟨degree_checked i,fun v used => zero_loops v ((degree_checked i).1 used),fun v used c => ?_⟩
    obtain ⟨f,recoloured,target,_⟩ := recolour i used c baseline_proper
    exact ⟨f,(initialise_exact joinedBlocks f).mpr recoloured,target⟩
  have noEarly := after_probes_misses_flexible_core (nonempty_body i) flex
  change (afterProbes q).orElse (fun _ => scan q) = none
  rw [noEarly]
  exact scan_misses

end CanonicalResidual.ColourApexFold.ColourDomain.HallPeel.DenseControl
