import ResidualThreeGuardMatchingBudgetPadding

/-! Any cut in budget leaves an untouched row in the component containing every surviving name. -/
namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.Padding

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardMiddleCut
open PinSummary.ExteriorScope.GuardComponents (Block splitComponents components_cover outsideNames components_separate)

set_option maxHeartbeats 650000

private theorem unused {k : Nat} (cut : List Nat) (few : cut.length ≤ k)
    (name : Nat → Nat) (inj : Function.Injective name) : ∃ i < k+1,name i ∉ cut := by
  by_contra! all
  have inside : (Finset.range (k+1)).image name ⊆ cut.toFinset := by
    intro v used
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp used
    exact List.mem_toFinset.mpr (all i (Finset.mem_range.mp hi))
  have count := Finset.card_le_card inside
  rw [Finset.card_image_of_injective _ inj,Finset.card_range] at count
  have size := List.toFinset_card_le cut
  omega

theorem survives {k : Nat} {cut : List Nat} (few : cut.length ≤ k) :
    ∃ i < k+1, ∃ j < k+1,left i ∉ cut ∧ right i ∉ cut ∧ spare k j ∉ cut := by
  obtain ⟨i,hi,pair⟩ := unused (cut.map (·/2)) (by simpa only [List.length_map] using few) id Function.injective_id
  obtain ⟨j,hj,ext⟩ := unused cut few (spare k) (spare_injective k)
  have leftIndex : left i / 2 = i := by unfold left; omega
  have rightIndex : right i / 2 = i := by unfold right; omega
  refine ⟨i,hi,j,hj,?_,?_,ext⟩
  · intro hit
    exact pair (leftIndex ▸ (List.mem_map_of_mem (f := (·/2)) hit))
  · intro hit
    exact pair (rightIndex ▸ (List.mem_map_of_mem (f := (·/2)) hit))

private abbrev parts (q : Query) := splitComponents (privateRows (tagged q))

private theorem tag_in_source {q : Query} {b : Block} (part : b ∈ parts q)
    {p : Clause Nat × Clause Nat} (used : p ∈ b) :
    p.1 ∈ q.1 ∧ p.2 = interior q.2 p.1 ∧ p.2 ≠ [] := by
  have packed := (components_cover (privateRows (tagged q))).mem_iff.mp (List.mem_flatten.mpr ⟨b,part,used⟩)
  obtain ⟨orig,isPrivate⟩ := List.mem_filter.mp packed
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp orig
  exact ⟨hr,rfl,by simpa using isPrivate⟩

private theorem tag_contact {q : Query} {b : Block} {r : Clause Nat}
    (tag : (r,interior q.2 r) ∈ b) {l : Literal Nat} (here : l ∈ r) (outside : l.1 ∉ q.2) :
    l.1 ∈ outsideNames b :=
  List.mem_flatMap.mpr ⟨(r,interior q.2 r),tag,List.mem_map_of_mem
    (List.mem_filter.mpr ⟨here,by simpa using outside⟩)⟩

private theorem place {q : Query} {r : Clause Nat} (used : r ∈ q.1)
    {l : Literal Nat} (here : l ∈ r) (outside : l.1 ∉ q.2) :
    ∃ b ∈ parts q, (r,interior q.2 r) ∈ b := by
  have live : l ∈ interior q.2 r := List.mem_filter.mpr ⟨here,by simpa using outside⟩
  have tag : (r,interior q.2 r) ∈ privateRows (tagged q) :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem used,by simpa using List.ne_nil_of_mem live⟩
  exact List.mem_flatten.mp ((components_cover (privateRows (tagged q))).mem_iff.mpr tag)

private theorem contact_equal {bs : List Block}
    (apart : bs.Pairwise (fun b c => List.Disjoint (outsideNames b) (outsideNames c)))
    {b c : Block} (hb : b ∈ bs) (hc : c ∈ bs) {v : Nat}
    (vb : v ∈ outsideNames b) (vc : v ∈ outsideNames c) : b = c := by
  induction bs with
  | nil => cases hb
  | cons a tail ih =>
    obtain ⟨separate,rest⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp hb with rfl | left
    · rcases List.mem_cons.mp hc with rfl | right
      · rfl
      · exact ((List.disjoint_left.mp (separate c right)) vb vc).elim
    · rcases List.mem_cons.mp hc with rfl | right
      · exact ((List.disjoint_left.mp (separate b left)) vc vb).elim
      · exact ih rest left right

private theorem cut_separates {q : Query} {b c : Block} (hb : b ∈ parts q) (hc : c ∈ parts q)
    {v : Nat} (vb : v ∈ outsideNames b) (vc : v ∈ outsideNames c) : b = c :=
  contact_equal (components_separate (privateRows (tagged q))) hb hc vb vc

private theorem boundary_away {q : Query} {b : Block} (part : b ∈ parts q)
    {v : Nat} (localVar : v ∈ outsideNames b) :
    v ∉ Distributed.boundary (layout q) (b.map Prod.fst) := by
  intro exposed
  have uncut : v ∉ q.2 := by
    obtain ⟨p,hp,lives⟩ := List.mem_flatMap.mp localVar
    obtain ⟨l,inside,rfl⟩ := List.mem_map.mp lives
    rw [(tag_in_source part hp).2.1] at inside
    simpa using (List.mem_filter.mp inside).2
  rcases (Distributed.boundary_mem.mp exposed).2 with base | ⟨g,other,apart,there⟩
  · obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp base
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp hr
    obtain ⟨inSource,empty⟩ := List.mem_filter.mp hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp inSource
    have named : t = r := eq
    have live : (v,b) ∈ interior q.2 t := List.mem_filter.mpr ⟨named.symm ▸ seen,by simpa using uncut⟩
    exact List.ne_nil_of_mem live ((List.isEmpty_iff.mp empty))
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp other
    obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp there
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    have pShape := (tag_in_source hc hp).2.1
    have inner : (v,b) ∈ p.2 := pShape.symm ▸ List.mem_filter.mpr ⟨seen,by simpa using uncut⟩
    have also : v ∈ outsideNames c := List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem inner⟩
    exact apart (congrArg (List.map Prod.fst) (cut_separates hc part also localVar))

private theorem project_no_guard {f : CNF Nat} {scope : List Nat} {r : Clause Nat}
    (used : r ∈ f) (off : ∀ l ∈ r,l.1 ∉ scope) : project (f,scope) = none := by
  have empty : exposed scope r = [] := List.filter_eq_nil_iff.mpr (fun l hl => by simpa using off l hl)
  have wrong : rowOK scope r = false := by simp [rowOK,empty]
  have rows : rowsOK (f,scope) = false := Bool.eq_false_iff.mpr (fun all =>
    Bool.false_ne_true (wrong.symm.trans (List.all_eq_true.mp all r used)))
  simp [project,projectReady,rows]

theorem every_component_declines {k : Nat} (f : CNF Nat) {cut : List Nat} (few : cut.length ≤ k)
    {g : CNF Nat} (present : g ∈ (layout (pad k f,cut)).2) :
    replace (g,Distributed.boundary (layout (pad k f,cut)) g) = g := by
  let q : Query := (pad k f,cut)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp present
  change b ∈ parts q at hb
  by_cases empty : b = []
  · subst b
    unfold replace
    split
    · split <;> simp_all
    · rfl
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil b empty
  have facts := tag_in_source hb hp
  obtain ⟨l,seen⟩ := List.exists_mem_of_ne_nil p.2 facts.2.2
  obtain ⟨inRow,off⟩ := List.mem_filter.mp (show l ∈ interior q.2 p.1 from facts.2.1 ▸ seen)
  have live : l.1 ∉ cut := by simpa using off
  have fromB : l.1 ∈ outsideNames b := List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem seen⟩
  obtain ⟨i,hi,j,hj,lFree,rFree,xFree⟩ := survives few
  let r0 := wire i (spare k j) true
  have root : r0 ∈ q.1 := wire_mem hi (spare_anchor f hj) true
  obtain ⟨c,hc,rc⟩ := place root (show (spare k j,true) ∈ r0 from List.mem_cons_self) xFree
  have both (l : Literal Nat) (used : l ∈ r0) : l.1 ∈ outsideNames c := by
    apply tag_contact rc used
    have named := (wire_names used).2
    rcases named with eq | eq | eq
    · exact eq.symm ▸ xFree
    · exact eq.symm ▸ lFree
    · exact eq.symm ▸ rFree
  have same : b = c := by
    rcases every_name facts.1 inRow with anchor | ⟨t,ht,side⟩
    · let r := wire i l.1 true
      have inG : r ∈ q.1 := wire_mem hi anchor true
      obtain ⟨m,hm,rm⟩ := place inG (show (l.1,true) ∈ r from List.mem_cons_self) live
      have x := tag_contact rm (show (l.1,true) ∈ r from List.mem_cons_self) live
      have hub := tag_contact rm (show (left i,true) ∈ r from List.mem_cons_of_mem _ List.mem_cons_self) lFree
      exact (cut_separates hb hm fromB x).trans (cut_separates hm hc hub (both _ (by simp [r0,wire])))
    · let r := wire t (spare k j) true
      have inG : r ∈ q.1 := wire_mem ht (spare_anchor f hj) true
      have landing : (l.1,true) ∈ r := by
        simp only [r,wire,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,and_true]
        exact Or.inr side
      obtain ⟨m,hm,rm⟩ := place inG landing live
      have x := tag_contact rm landing live
      have other := tag_contact rm (show (spare k j,true) ∈ r from List.mem_cons_self) xFree
      exact (cut_separates hb hm fromB x).trans (cut_separates hm hc other (both _ List.mem_cons_self))
  subst b
  have rootInGroup : r0 ∈ c.map Prod.fst := List.mem_map_of_mem rc
  have presentInLayout : ∀ l ∈ r0,l.1 ∉ Distributed.boundary (layout q) (c.map Prod.fst) :=
    fun l used => boundary_away hc (both l used)
  change replace (c.map Prod.fst,Distributed.boundary (layout q) (c.map Prod.fst)) = c.map Prod.fst
  simp [replace,project_no_guard rootInGroup presentInLayout]

theorem sweep_perm {k : Nat} (f : CNF Nat) {cut : List Nat} (few : cut.length ≤ k) :
    (sweep (pad k f,cut)).Perm (pad k f) := by
  let p := layout (pad k f,cut)
  have identical : p.2.flatMap (fun g => replace (g,Distributed.boundary p g)) = p.2.flatten := by
    rw [List.flatten_eq_flatMap]
    apply List.flatMap_congr
    exact fun g used => every_component_declines f few used
  show (applyLayout p).Perm (pad k f)
  rw [applyLayout,identical]
  exact layout_perm _

theorem trial_none {k : Nat} (f : CNF Nat) {cut : List Nat} (few : cut.length ≤ k) :
    trial (pad k f,cut) = none := by
  simp [trial,(sweep_perm f few).length_eq]

theorem find_none {k : Nat} (hk : 3 ≤ k) (f : CNF Nat) : find (pad k f) = none :=
  (find_none_iff _).mpr (fun _ size _ _ => (sweep_perm f (size.trans hk)).length_eq)

theorem closure_eq {k : Nat} (hk : 3 ≤ k) (f : CNF Nat) : closure (pad k f) = pad k f := by
  have stable : step (pad k f) = pad k f := by simp [step,find_none hk f]
  exact Function.iterate_fixed stable (pad k f).length

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.Padding
