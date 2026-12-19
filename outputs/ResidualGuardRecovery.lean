import ResidualGuardStructure

/-! Accepted regions cover all guard copies and exactly project away their variables. -/
namespace CanonicalResidual.GuardDiscovery

open Cslib.Logic.PL ScopePadding DistinctSupports AutarkyWidth
open AutarkyProfile.UniqueBlocks

attribute [local irreducible] image

private theorem mem_slice {names : List Nat} {r : Clause Nat} {l : Literal Nat} :
    l ∈ slice names r ↔ l ∈ r ∧ l.1 ∈ names := by simp [slice]

private theorem anchor_pair {f : CNF Nat} {i j v : Nat} (live : v ∈ (block f j).vars)
    (diff : i ≠ j) {names : List Nat} (region : ∀ w, w ∈ names ↔ InBlock f i w) :
    slice names (boost j v i) = [(tag i 2,false),(tag i 4,false)] := by
  have first : tag j v ∉ names := fun found => diff (block_unique ((region _).mp found) ⟨v,live,rfl⟩)
  have one := (region _).mpr (anchor_in f i (v := 2) (by decide))
  have two := (region _).mpr (anchor_in f i (v := 4) (by decide))
  simp [slice,boost,first,one,two]

private theorem off_owner {f : CNF Nat} {i j v k : Nat} (diff : i ≠ k)
    {names : List Nat} (region : ∀ w, w ∈ names ↔ InBlock f i w) :
    (slice names (boost j v k)).length ≤ 1 := by
  have one : tag k 2 ∉ names := fun found =>
    diff (block_unique ((region _).mp found) (anchor_in f k (by decide)))
  have two : tag k 4 ∉ names := fun found =>
    diff (block_unique ((region _).mp found) (anchor_in f k (by decide)))
  by_cases target : tag j v ∈ names <;> simp [slice,boost,one,two,target]

private theorem slice_full {f : CNF Nat} {i : Nat} {names : List Nat}
    (region : ∀ w, w ∈ names ↔ InBlock f i w) {r : Clause Nat} (hr : r ∈ copy f i) :
    slice names r = r :=
  List.filter_eq_self.mpr fun l hl => List.contains_iff_mem.mpr ((region _).mpr (copy_origin hr l hl))

private theorem slice_empty {f : CNF Nat} {i j : Nat} {names : List Nat}
    (region : ∀ w, w ∈ names ↔ InBlock f i w) {r : Clause Nat} (hr : r ∈ copy f j) (ne : i ≠ j) :
    slice names r = [] :=
  List.filter_eq_nil_iff.mpr fun l hl hit =>
    ne (block_unique ((region _).mp (List.contains_iff_mem.mp hit)) (copy_origin hr l hl))

private theorem guard_offer {f : CNF Nat} (shape : DistinctThree f) {i : Nat} (hi : i ∈ indices f)
    {names : List Nat} (region : ∀ w, w ∈ names ↔ InBlock f i w) {u : Nat}
    (live : u ∈ (block f i).vars) :
    offer (localRows (image f) names) (tag i 0) false (tag i u) = guardModel u := by
  by_cases zero : u = 0
  · subst u
    simp only [offer,ite_true]
    rfl
  have neq : tag i u ≠ tag i 0 := fun eq => zero (tag_injective i eq)
  simp only [offer,ite_eq_right neq]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro found
    obtain ⟨r,hr,tested⟩ := List.any_eq_true.mp found
    simp only [Bool.and_eq_true,CommonPivot.hasSign_iff,CommonPivot.touches_iff] at tested
    have hub : tag i 0 ∈ support r := support_mem.mpr tested.1
    exact (hub_sign ((local_exact shape hi region).mp hr) hub tested.2 zero).symm
  · intro yes
    obtain ⟨r,hr,_,hub,atV⟩ := hub_clause f i live
    obtain ⟨⟨w,b⟩,hb,eq⟩ := support_mem.mp atV
    change w = tag i u at eq
    subst w
    have bit := (hub_sign hr hub hb zero).trans yes
    subst b
    have hits := (CommonPivot.touches_iff ..).mpr (support_mem.mp hub)
    have lit := (CommonPivot.hasSign_iff ..).mpr hb
    exact List.any_eq_true.mpr ⟨r,(local_exact shape hi region).mpr hr,by simp [hits,lit]⟩

private theorem alt_model {f : CNF Nat} (shape : DistinctThree f) {i : Nat} (hi : i ∈ indices f)
    (pos : i ≠ 0) {names : List Nat} (region : ∀ w, w ∈ names ↔ InBlock f i w) :
    (localRows (image f) names ++ obligations (image f) names).eval
      (offer (localRows (image f) names) (tag i 0) false) = true := by
  let a := offer (localRows (image f) names) (tag i 0) false
  have local_ (r : Clause Nat) (used : r ∈ copy f i) : r.eval a = true := by
    have fits : (copy f i).eval (fun w => guardModel (Nat.unpair w).2) = true := by
      rw [copy,CNF.eval_relabel,block,ite_eq_right pos]
      have eq : (fun w => guardModel (Nat.unpair w).2) ∘ tag i = guardModel := by
        funext v
        simp [Nat.unpair_pair]
      rw [eq]
      exact guard_model
    obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp fits r used)
    obtain ⟨v,hv,h⟩ := copy_origin used l hl
    refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
    rw [h,show a (tag i v) = guardModel v from guard_offer shape hi region hv]
    simpa only [h,Nat.unpair_pair] using truth
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_append.mp hr with internal | probe
  · exact local_ r ((local_exact shape hi region).mp internal)
  · obtain ⟨inMap,large⟩ := List.mem_filter.mp probe
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inMap
    have pair : 2 ≤ (slice names s).length := of_decide_eq_true large
    rcases image_origin hs with ⟨j,_,loc⟩ | ⟨j,_,v,hv,k,_,_,diff,rfl⟩
    · by_cases equal : i = j
      · subst j
        rw [slice_full region loc]
        exact local_ _ loc
      · have h := slice_empty region loc equal
        rw [h] at pair
        simp at pair
    · by_cases owner : i = k
      · subst k
        rw [anchor_pair hv diff region]
        apply (Clause.eval_eq_true_iff ..).mpr
        exact ⟨(tag i 2,false),by simp,guard_offer shape hi region (block_anchor f i (by decide))⟩
      · have cap := off_owner (j := j) (v := v) owner region
        omega

theorem guard_plan {f : CNF Nat} (shape : DistinctThree f) {i : Nat} (hi : i ∈ indices f)
    (pos : i ≠ 0) : (neighborhood (image f) (tag i 0),tag i 0,false) ∈ plans (image f) := by
  have local_ := block_anchor f i (v := 0) (by decide)
  obtain ⟨r,hr,_,hub,_⟩ := hub_clause f i local_
  obtain ⟨⟨v,b⟩,hl,eq⟩ := support_mem.mp hub
  change v = tag i 0 at eq
  subst v
  have appears : tag i 0 ∈ (image f).distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,copy_mem hi hr,b,hl⟩)
  apply plan_mem.mpr
  refine ⟨tag i 0,appears,false,rfl,?_⟩
  simp only [test,Bool.and_eq_true]
  exact ⟨anchored_closed hi,alt_model shape hi pos (hub_region hi)⟩

private theorem same_pick {f : CNF Nat} {i v w : Nat} (hv : InBlock f i v) (hw : InBlock f i w) :
    pick (image f) v = pick (image f) w := by
  unfold pick
  apply List.find?_congr
  intro p hp
  obtain ⟨j,_,names⟩ := plan_block hp
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,names]
  constructor
  · intro h
    rw [← block_unique hv h]
    exact hw
  · intro h
    rw [← block_unique hw h]
    exact hv

private theorem guard_marked {f : CNF Nat} (shape : DistinctThree f) {i : Nat} (hi : i ∈ indices f)
    (pos : i ≠ 0) {w : Nat} (hw : InBlock f i w) :
    w ∈ (marked (image f)).toFinset :=
  marked_iff.mpr (pick_exists (guard_plan shape hi pos) ((hub_region hi w).mpr hw))

theorem image_safe {f : CNF Nat} (shape : DistinctThree f) : safe (image f) = true := by
  apply (safe_iff ..).mpr
  intro r hr touch
  rcases image_origin hr with ⟨i,hi,loc⟩ | ⟨i,_,v,hv,j,hj,pos,diff,rfl⟩
  · obtain ⟨l,hl,sel⟩ := touch
    obtain ⟨p,hp⟩ := marked_iff.mp sel
    have atName := copy_origin loc l hl
    obtain ⟨j,_,region⟩ := plan_block (pick_sound hp).1
    have same := block_unique atName ((region _).mp (pick_sound hp).2)
    subst j
    have local_ := (local_exact shape hi region).mpr loc
    have rowTrue := (CNF.eval_eq_true_iff ..).mp (plan_model (pick_sound hp).1) r (List.mem_append_left _ local_)
    obtain ⟨q,hq,truth⟩ := (Clause.eval_eq_true_iff ..).mp rowTrue
    have pickQ : pick (image f) q.1 = some p := (same_pick atName (copy_origin loc q hq)).symm.trans hp
    exact ⟨q,hq,marked_iff.mpr ⟨p,pickQ⟩,by simpa only [value,pickQ] using truth⟩
  · have anchor := anchor_in f j (v := 2) (by decide)
    obtain ⟨p,hp⟩ := marked_iff.mp (guard_marked shape hj pos anchor)
    obtain ⟨k,_,region⟩ := plan_block (pick_sound hp).1
    have same := block_unique anchor ((region _).mp (pick_sound hp).2)
    subst k
    let rs := slice p.1 (boost i v j)
    have pair := anchor_pair hv diff region
    have belongs : rs ∈ obligations (image f) p.1 :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem hr,by
        change decide (2 ≤ (slice p.1 (boost i v j)).length) = true
        rw [pair]
        rfl⟩
    have hit := (CNF.eval_eq_true_iff ..).mp (plan_model (pick_sound hp).1) rs (List.mem_append_right _ belongs)
    obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp hit
    obtain ⟨used,belongs⟩ := mem_slice.mp hl
    have pickL : pick (image f) l.1 = some p := (same_pick anchor ((region _).mp belongs)).symm.trans hp
    exact ⟨l,used,marked_iff.mpr ⟨p,pickL⟩,by simpa only [value,pickL] using truth⟩

theorem recovered_main {f : CNF Nat} (shape : DistinctThree f) :
    ∀ r ∈ step (image f), r ∈ copy f 0 := by
  unfold step
  rw [ite_eq_left (image_safe shape)]
  intro r hr
  obtain ⟨used,nohit⟩ := UniformAutarky.mem_erase.mp hr
  rcases image_origin used with ⟨i,hi,loc⟩ | ⟨i,_,v,_,j,hj,pos,_,rfl⟩
  · by_cases zero : i = 0
    · rwa [← zero]
    · have nonempty : r ≠ [] := by
        have len := (image_shape shape).1 r used
        intro h
        simp [h] at len
      obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact (nohit l hl (guard_marked shape hi zero (copy_origin loc l hl))).elim
  · exact (nohit (tag j 2,false) (by simp [boost])
      (guard_marked shape hj pos (anchor_in f j (by decide)))).elim

theorem recovery_exact {f : CNF Nat} (shape : DistinctThree f) :
    step (image f) = [] ∨ (step (image f)).Perm (copy f 0).dedup := by
  by_cases mainSelected : ∃ v, InBlock f 0 v ∧ v ∈ (marked (image f)).toFinset
  · left
    obtain ⟨v,kind,selected⟩ := mainSelected
    obtain ⟨p,hp⟩ := marked_iff.mp selected
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r kept
    have loc := recovered_main shape r kept
    have nonempty : r ≠ [] := by
      have width := (image_shape shape).1 r (copy_mem (by simp [indices]) loc)
      intro h
      simp [h] at width
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ nonempty
    have same := same_pick kind (copy_origin loc l hl)
    have blocked : l.1 ∈ (marked (image f)).toFinset := marked_iff.mpr ⟨p,same.symm.trans hp⟩
    rw [step,ite_eq_left (image_safe shape)] at kept
    exact (UniformAutarky.mem_erase.mp kept).2 l hl blocked
  · right
    have uniq := (image_nodup f).sublist (step_sublist (image f))
    apply (List.perm_ext_iff_of_nodup uniq (List.nodup_dedup _)).mpr
    intro r
    rw [List.mem_dedup]
    refine ⟨recovered_main shape r,?_⟩
    intro loc
    rw [step,ite_eq_left (image_safe shape)]
    exact UniformAutarky.mem_erase.mpr ⟨copy_mem (by simp [indices]) loc,fun l hl yes =>
      mainSelected ⟨l.1,copy_origin loc l hl,yes⟩⟩

end CanonicalResidual.GuardDiscovery

#print axioms CanonicalResidual.GuardDiscovery.image_safe
#print axioms CanonicalResidual.GuardDiscovery.recovered_main
#print axioms CanonicalResidual.GuardDiscovery.recovery_exact
