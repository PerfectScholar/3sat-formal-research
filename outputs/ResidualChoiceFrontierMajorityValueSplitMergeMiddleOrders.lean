import ResidualChoiceFrontierMajorityValueSplitMergeMiddleRecolor

/-! A valid role map is equivalent to a faithful ordering of the same clause occurrences. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice

open Roles (Triples triple_cases starts_here middles_here ends_here Separate Rectangle)

def RowPerms (f g : Form) : Prop := List.Forall₂ List.Perm f g

theorem rowPerms_symm {f g : Form} (h : RowPerms f g) : RowPerms g f := by
  induction h with
  | nil => exact .nil
  | cons p _ ih => exact .cons p.symm ih

theorem rowPerms_row {f g : Form} (h : RowPerms f g) {r : List Nat} (used : r ∈ f) :
    ∃ s ∈ g,r.Perm s := by
  induction h with
  | nil => simp at used
  | @cons a b f g p _ ih =>
    rcases List.mem_cons.mp used with eq | later
    · subst r
      exact ⟨b,List.mem_cons_self,p⟩
    · obtain ⟨s,hs,perm⟩ := ih later
      exact ⟨s,List.mem_cons_of_mem _ hs,perm⟩

theorem rowPerms_triples {f g : Form} (h : RowPerms f g) (width : Triples f) : Triples g := by
  intro s hs
  obtain ⟨r,hr,p⟩ := rowPerms_row (rowPerms_symm h) hs
  exact ⟨p.length_eq.trans (width r hr).1,p.nodup_iff.mpr (width r hr).2⟩

theorem rowPerms_source {f g : Form} (h : RowPerms f g) (a : Nat → Bool) : Source f a ↔ Source g a := by
  have direction {f g : Form} (p : RowPerms f g) (model : Source f a) : Source g a := by
    intro s hs
    obtain ⟨r,hr,rel⟩ := rowPerms_row (rowPerms_symm p) hs
    obtain ⟨v,hv,bit⟩ := model r hr
    exact ⟨v,rel.mem_iff.mpr hv,bit⟩
  exact ⟨direction h,direction (rowPerms_symm h)⟩

theorem rowPerms_link {f g : Form} (rel : RowPerms f g) {m a b : Nat} :
    Link f m a b ↔ Link g m a b := by
  have direction {f g : Form} (p : RowPerms f g) (on : Link f m a b) : Link g m a b := by
    obtain ⟨ma,mb,ab,r,hr,seenM,seenA,seenB⟩ := on
    obtain ⟨s,hs,perm⟩ := rowPerms_row p hr
    exact ⟨ma,mb,ab,s,hs,perm.mem_iff.mp seenM,perm.mem_iff.mp seenA,perm.mem_iff.mp seenB⟩
  exact ⟨direction rel,direction (rowPerms_symm rel)⟩

theorem rowPerms_names {f g : Form} (rel : RowPerms f g) {x : Nat} :
    x ∈ names f ↔ x ∈ names g := by
  have direction {f g : Form} (p : RowPerms f g) (on : x ∈ names f) : x ∈ names g := by
    obtain ⟨r,hr,hx⟩ := List.mem_flatten.mp (List.mem_dedup.mp on)
    obtain ⟨s,hs,perm⟩ := rowPerms_row p hr
    exact row_names hs (perm.mem_iff.mp hx)
  exact ⟨direction rel,direction (rowPerms_symm rel)⟩

theorem rowPerms_candidate {f g : Form} (width : Triples f) (rel : RowPerms f g)
    {m : Nat} (occurs : m ∈ names f) :
    middleCandidate f m = true ↔ middleCandidate g m = true := by
  have direction {f g : Form} (width : Triples f) (p : RowPerms f g) (live : m ∈ names f)
      (yes : middleCandidate f m = true) : middleCandidate g m = true := by
    obtain ⟨d,side⟩ := middleCandidate_sound yes
    have neighbor_eq (x : Nat) : Neighbor f m x ↔ Neighbor g m x :=
      exists_congr (fun _ => rowPerms_link p)
    have transferable : Sides g m d := by
      intro x y hx hy
      exact (rowPerms_link p).symm.trans (side x y ((neighbor_eq x).mpr hx) ((neighbor_eq y).mpr hy))
    obtain ⟨r,hr,hm⟩ := List.mem_flatten.mp (List.mem_dedup.mp live)
    obtain ⟨x,y,h,_⟩ := row_through width hr hm
    exact middleCandidate_complete ((neighbor_eq x).mp ⟨y,h⟩) transferable
  exact ⟨direction width rel occurs,
    direction (rowPerms_triples rel width) (rowPerms_symm rel) ((rowPerms_names rel).mp occurs)⟩

def Directed (f : Form) (d : Nat → Value) : Prop :=
  ∀ r ∈ f,∃ u m v,r = [u,m,v] ∧ d u = some true ∧ d m = none ∧ d v = some false

private theorem link_directed {f : Form} {d : Nat → Value} (rows : Directed f d)
    {u m v : Nat} (side : Link f m u v) (left : d u = some true) (mid : d m = none)
    (right : d v = some false) : [u,m,v] ∈ f := by
  obtain ⟨_,_,_,r,hr,atM,atU,atV⟩ := side
  obtain ⟨a,b,c,rfl,ha,hb,hc⟩ := rows r hr
  have on : u = a := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atU
    rcases atU with same | same | same
    · exact same
    · rw [same,hb] at left
      contradiction
    · rw [same,hc] at left
      contradiction
  have center : m = b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atM
    rcases atM with same | same | same
    · rw [same,ha] at mid
      contradiction
    · exact same
    · rw [same,hc] at mid
      contradiction
  have final : v = c := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atV
    rcases atV with same | same | same
    · rw [same,ha] at right
      contradiction
    · rw [same,hb] at right
      contradiction
    · exact same
  simpa [on,center,final] using hr

private theorem directed_rainbow {f : Form} {d : Nat → Value} (width : Triples f) (p : Directed f d) :
    Rainbow f d := by
  intro u m v edge
  obtain ⟨r,hr,perm⟩ := link_contains_row width edge
  obtain ⟨a,b,c,rfl,ha,hb,hc⟩ := p r hr
  have good : ([a,b,c].map d).Nodup := by simp [ha,hb,hc]
  have proper := (perm.map d).nodup_iff.mp good
  simpa [List.nodup_cons,and_assoc] using proper

private def existingRoles (g : Form) (x : Nat) : Value :=
  if (starts g).contains x then some true else if (ends g).contains x then some false else none

theorem faithful_directed {g : Form} (width : Triples g) (safe : Faithful g) :
    Directed g (existingRoles g) := by
  have unique := Roles.faithful_roles width safe
  intro r hr
  obtain ⟨a,b,c,rfl⟩ := triple_cases (width r hr).1
  have start := starts_here hr
  have mid := middles_here hr
  have tail := ends_here hr
  refine ⟨a,b,c,rfl,?_,?_,?_⟩
  · simp [existingRoles,start]
  · simp [existingRoles,show b ∉ starts g from fun h => unique.start_middle h mid,
      show b ∉ ends g from unique.middle_end mid]
  · simp [existingRoles,tail,show c ∉ starts g from fun h => unique.start_end h tail]

theorem faithful_ready {g : Form} (width : Triples g) (safe : Faithful g) :
    Ready g (existingRoles g) := by
  let d := existingRoles g
  have rows : Directed g d := faithful_directed width safe
  have colorful : Rainbow g d := fun {_ _ _} h => directed_rainbow width rows h
  refine ⟨colorful,fun m used mid => ?_⟩
  obtain ⟨r,hr,hm⟩ := List.mem_flatten.mp (List.mem_dedup.mp used)
  obtain ⟨u,v,l,_⟩ := row_through width hr hm
  let side (x : Nat) := d x == some true
  have bit {x : Nat} (seen : Neighbor g m x) : ∃ b,d x = some b := by
    obtain ⟨y,here⟩ := seen
    have ne := (colorful here).1
    cases h : d x with
    | none => exact (ne (mid.trans h.symm)).elim
    | some b => exact ⟨b,rfl⟩
  have fromStart {x : Nat} (seen : Neighbor g m x) (color : d x = some true) :
      ∃ y,[x,m,y] ∈ g := by
    obtain ⟨y,edge⟩ := seen
    obtain ⟨c,bits⟩ := bit (show Neighbor g m y from ⟨x,edge.swap⟩)
    have opposite := (colorful edge).2.2
    rw [color,bits] at opposite
    cases c
    · exact ⟨y,link_directed rows edge color mid bits⟩
    · exact (opposite rfl).elim
  have toEnd {x : Nat} (seen : Neighbor g m x) (color : d x = some false) :
      ∃ y,[y,m,x] ∈ g := by
    obtain ⟨y,edge⟩ := seen
    obtain ⟨c,bits⟩ := bit (show Neighbor g m y from ⟨x,edge.swap⟩)
    have opposite := (colorful edge).2.2
    rw [color,bits] at opposite
    cases c
    · exact (opposite rfl).elim
    · exact ⟨y,link_directed rows edge.swap bits mid color⟩
  apply middleCandidate_complete (a := u) (d := side) ⟨v,l⟩
  intro x y hx hy
  obtain ⟨a,cla⟩ := bit hx
  obtain ⟨b,clb⟩ := bit hy
  have sx : side x = a := by cases a <;> simp [side,cla]
  have sy : side y = b := by cases b <;> simp [side,clb]
  rw [sx,sy]
  constructor
  · intro link
    have ne := (colorful link).2.2
    rw [cla,clb] at ne
    exact fun h => ne (congrArg some h)
  · intro ne
    have make {x y : Nat} (ax : Neighbor g m x) (by' : Neighbor g m y)
        (one : d x = some true) (zero : d y = some false) : Link g m x y := by
      obtain ⟨u,first⟩ := fromStart ax one
      obtain ⟨v,last⟩ := toEnd by' zero
      exact (link_of_row width (Roles.faithful_rectangle width safe first last)).rotate.swap
    cases a <;> cases b
    · exact (ne rfl).elim
    · exact (make hy hx clb cla).swap
    · exact make hx hy cla clb
    · exact (ne rfl).elim

theorem directed_ready_faithful {f : Form} {d : Nat → Value} (width : Triples f)
    (p : Directed f d) (ready : Ready f d) : Faithful f := by
  have start {u : Nat} (h : u ∈ starts f) : d u = some true := by
    obtain ⟨r,seen,eq⟩ := List.mem_filterMap.mp h
    obtain ⟨a,b,c,rfl,on,_,_⟩ := p r seen
    exact Option.some.inj eq ▸ on
  have middle {m : Nat} (h : Roles.Middle f m) : d m = none := by
    obtain ⟨u,v,seen⟩ := h
    obtain ⟨a,b,c,eq,_,center,_⟩ := p [u,m,v] seen
    have hit : m = b := (List.cons.inj (List.cons.inj eq).2).1
    exact hit.symm ▸ center
  have ends {v : Nat} (h : v ∈ Merge.ends f) : d v = some false := by
    obtain ⟨r,seen,eq⟩ := List.mem_filterMap.mp h
    obtain ⟨a,b,c,rfl,_,_,off⟩ := p r seen
    exact Option.some.inj eq ▸ off
  apply Roles.roles_rectangle_faithful width
  · constructor
    · intro x hs he
      have clash := (start hs).symm.trans (ends he)
      contradiction
    · intro x hs hm
      have clash := (start hs).symm.trans (middle hm)
      contradiction
    · intro x hm he
      have clash := (middle hm).symm.trans (ends he)
      contradiction
  · intro u u' m v v' l r
    have lM := middles_here l
    have cand := ready.2 m (row_names l (by simp)) (middle lM)
    obtain ⟨side,rule⟩ := middleCandidate_sound cand
    have first := (link_of_row width l).rotate.swap
    have last := (link_of_row width r).rotate.swap
    have hu : Neighbor f m u := ⟨v',first⟩
    have hu' : Neighbor f m u' := ⟨v,last⟩
    have hv : Neighbor f m v := ⟨u',last.swap⟩
    have colorsAgree : side u = side u' := by
      by_contra opposite
      have bad := ready.1 ((rule u u' hu hu').mpr opposite)
      exact bad.2.2 ((start (starts_here l)).trans (start (starts_here r)).symm)
    have edge := (rule u v hu hv).mpr (colorsAgree.symm ▸ (rule u' v hu' hv).mp last)
    exact link_directed p edge (start (starts_here l)) (middle lM) (ends (ends_here r))

theorem rowPerms_ready {f g : Form} (width : Triples f) (rel : RowPerms f g)
    {d : Nat → Value} : Ready f d ↔ Ready g d := by
  have direction {f g : Form} (width : Triples f) (p : RowPerms f g) (ready : Ready f d) :
      Ready g d := by
    refine ⟨fun {_ _ _} h => ready.1 ((rowPerms_link p).mpr h),fun x used mid => ?_⟩
    have live := (rowPerms_names p).mpr used
    exact (rowPerms_candidate width p live).mp (ready.2 x live mid)
  exact ⟨direction width rel,direction (rowPerms_triples rel width) (rowPerms_symm rel)⟩

private theorem palette_hit (a b c wanted : Value) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    a = wanted ∨ b = wanted ∨ c = wanted := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    rcases c with _ | (_ | _) <;> rcases wanted with _ | (_ | _) <;>
      (first | contradiction | decide)

private theorem role_row {f : Form} {d : Nat → Value} (width : Triples f) (colors : Rainbow f d)
    {r : List Nat} (seen : r ∈ f) :
    ∃ u m v, r.Perm [u,m,v] ∧ d u = some true ∧ d m = none ∧ d v = some false := by
  obtain ⟨a,b,c,rfl⟩ := triple_cases (width r seen).1
  obtain ⟨ab,ac,bc⟩ := colors (link_of_row width seen)
  have hit (wanted : Value) : ∃ x ∈ [a,b,c],d x = wanted := by
    rcases palette_hit (d a) (d b) (d c) wanted ab ac bc with h | h | h
    · exact ⟨a,by simp,h⟩
    · exact ⟨b,by simp,h⟩
    · exact ⟨c,by simp,h⟩
  obtain ⟨u,hu,cu⟩ := hit (some true)
  obtain ⟨m,hm,cm⟩ := hit none
  obtain ⟨v,hv,cv⟩ := hit (some false)
  have different (x y : Nat) (h : d x ≠ d y) : x ≠ y := fun same => h (congrArg d same)
  have um := different u m (by rw [cu,cm]; decide)
  have uv := different u v (by rw [cu,cv]; decide)
  have mv := different m v (by rw [cm,cv]; decide)
  have singleWidth : Triples [[a,b,c]] := by
    intro s hs
    rw [List.mem_singleton.mp hs]
    exact width _ seen
  have edge : Link [[a,b,c]] u m v := ⟨um,uv,mv,_,by simp,hu,hm,hv⟩
  obtain ⟨s,hs,p⟩ := link_contains_row singleWidth edge
  exact ⟨u,m,v,List.mem_singleton.mp hs ▸ p,cu,cm,cv⟩

theorem rainbow_orders {f : Form} {d : Nat → Value} (width : Triples f) (colors : Rainbow f d) :
    ∃ g,RowPerms f g ∧ Directed g d := by
  have build (slice : Form) (sub : slice ⊆ f) : ∃ g,RowPerms slice g ∧ Directed g d := by
    induction slice with
    | nil => exact ⟨[],.nil,by simp [Directed]⟩
    | cons r tail ih =>
      obtain ⟨u,m,v,perm,cu,cm,cv⟩ := role_row width colors (sub List.mem_cons_self)
      obtain ⟨g,rel,h⟩ := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
      refine ⟨[u,m,v] :: g,.cons perm rel,fun row used => ?_⟩
      rcases List.mem_cons.mp used with rfl | hs
      · exact ⟨u,m,v,rfl,cu,cm,cv⟩
      · exact h row hs
  exact build f (fun _ h => h)

theorem faithful_order_iff_ready {f : Form} (width : Triples f) :
    (∃ g,RowPerms f g ∧ Faithful g) ↔ ∃ d,Ready f d := by
  constructor
  · rintro ⟨g,rel,faith⟩
    exact ⟨_,(rowPerms_ready width rel).mpr (faithful_ready (rowPerms_triples rel width) faith)⟩
  · rintro ⟨d,ready⟩
    obtain ⟨g,rel,directed⟩ := rainbow_orders width ready.1
    exact ⟨g,rel,directed_ready_faithful (rowPerms_triples rel width) directed
      ((rowPerms_ready width rel).mp ready)⟩

theorem canonical_middle_order_iff {f : Form} (width : Triples f) :
    (∃ g,RowPerms f g ∧ Faithful g) ↔
      ∃ g d,RowPerms f g ∧ Faithful g ∧ Directed g d ∧
        ∀ x ∈ names f,d x = none ↔ selected f x = true := by
  constructor
  · intro existsOrder
    obtain ⟨d,ready⟩ := (faithful_order_iff_ready width).mp existsOrder
    have canonical := canonical_recolor_ready width ready
    obtain ⟨g,rel,directed⟩ := rainbow_orders width canonical.1
    have faith := directed_ready_faithful (rowPerms_triples rel width) directed
      ((rowPerms_ready width rel).mp canonical)
    exact ⟨g,recolor f d,rel,faith,directed,fun _ used => recolor_exact_middle width ready used⟩
  · rintro ⟨g,_,rel,faith,_,_⟩
    exact ⟨g,rel,faith⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice
