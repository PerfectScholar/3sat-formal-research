import ResidualScopeGuardDistributedNative

/-! Discover maximal stars with exact binary projections before combining their interfaces. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Discovered

open Cslib.Logic.PL Cslib.Complexity
open GuardedCoreProjection (Projects)
open Distributed (Network)

def base (f : CNF Nat) : CNF Nat := (LocalBinary.start f).1
def pending (f : CNF Nat) : CNF Nat := (LocalBinary.start f).2

def star (f : CNF Nat) (v : Nat) : CNF Nat := (pending f).filter (CommonPivot.touches v)

def exterior (f : CNF Nat) (v : Nat) : List Nat :=
  (star f v).distinctVars.filter (fun w => w != v)

def eligible (f : CNF Nat) (v : Nat) : Bool :=
  !(base f).distinctVars.contains v && (!(star f v).isEmpty &&
    (Distributed.projectOne (star f v,exterior f v)).isSome)

def candidates (f : CNF Nat) : List (CNF Nat) :=
  ((f.distinctVars.filter (eligible f)).map (star f)).dedup

def included (g h : CNF Nat) : Bool := g.all h.contains

theorem included_iff (g h : CNF Nat) : included g h = true ↔ g ⊆ h := by
  change included g h = true ↔ ∀ r ∈ g, r ∈ h
  simp [included,List.all_eq_true]

def strict (g h : CNF Nat) : Bool := included g h && !included h g

theorem strict_iff (g h : CNF Nat) : strict g h = true ↔ g ⊆ h ∧ ¬ h ⊆ g := by
  have neg : (!included h g) = true ↔ ¬ included h g = true := by
    cases included h g <;> decide
  rw [strict,Bool.and_eq_true,neg,included_iff,included_iff]

def maximal (gs : List (CNF Nat)) : List (CNF Nat) :=
  gs.filter (fun g => !(gs.any (strict g)))

def groups (f : CNF Nat) : List (CNF Nat) := maximal (candidates f)

theorem maximal_superset {gs : List (CNF Nat)} {g : CNF Nat} (seen : g ∈ gs) :
    ∃ h ∈ maximal gs, g ⊆ h := by
  classical
  let possible := gs.toFinset.filter (fun h => included g h)
  have nonempty : possible.Nonempty := ⟨g,Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr seen,(included_iff g g).mpr (List.Subset.refl _)⟩⟩
  obtain ⟨h,kept,largest⟩ := Finset.exists_max_image possible (fun h => h.toFinset.card) nonempty
  obtain ⟨listed,sub⟩ := Finset.mem_filter.mp kept
  have gsub := (included_iff g h).mp sub
  refine ⟨h,List.mem_filter.mpr ⟨List.mem_toFinset.mp listed,?_⟩,gsub⟩
  suffices no : gs.any (strict h) ≠ true by
    cases option : gs.any (strict h)
    · rfl
    · exact (no option).elim
  intro found
  obtain ⟨k,hk,hstrict⟩ := List.any_eq_true.mp found
  obtain ⟨hsub,noBack⟩ := (strict_iff h k).mp hstrict
  have next : k ∈ possible := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr hk,(included_iff g k).mpr (fun _ hit => hsub (gsub hit))⟩
  have subset : h.toFinset ⊆ k.toFinset := fun r hr => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hr))
  have distinct : h.toFinset ≠ k.toFinset := by
    intro same
    exact noBack (fun r hr => List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr hr))
  exact (not_lt_of_ge (largest k next))
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset,distinct⟩))

theorem maximal_union (gs : List (CNF Nat)) (r : Clause Nat) :
    r ∈ (maximal gs).flatten ↔ r ∈ gs.flatten := by
  constructor
  · intro found
    obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp found
    exact List.mem_flatten.mpr ⟨g,(List.mem_filter.mp hg).1,hr⟩
  · intro found
    obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp found
    obtain ⟨h,hh,cover⟩ := maximal_superset hg
    exact List.mem_flatten.mpr ⟨h,hh,cover hr⟩

theorem candidate_origin {f : CNF Nat} {g : CNF Nat} (used : g ∈ candidates f) :
    ∃ v ∈ f.distinctVars, eligible f v = true ∧ g = star f v := by
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  obtain ⟨listed,good⟩ := List.mem_filter.mp hv
  exact ⟨v,listed,good,eq.symm⟩

private theorem group_pending {f : CNF Nat} {g : CNF Nat} (used : g ∈ groups f) :
    g ⊆ pending f := by
  obtain ⟨v,_,_,rfl⟩ := candidate_origin (List.mem_filter.mp used).1
  exact fun _ h => (List.mem_filter.mp h).1

def coverage (f : CNF Nat) : Bool := (pending f).all (groups f).flatten.contains

theorem coverage_iff (f : CNF Nat) : coverage f = true ↔ pending f ⊆ (candidates f).flatten := by
  change coverage f = true ↔ ∀ r ∈ pending f, r ∈ (candidates f).flatten
  simp only [coverage,List.all_eq_true,List.contains_iff_mem,groups,maximal_union]

def layout (f : CNF Nat) : Network := (base f,groups f)

theorem layout_exact {f : CNF Nat} (covered : coverage f = true) (a : Nat → Bool) :
    (Distributed.formula (layout f)).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Distributed.formula,layout,CNF.eval_eq_true_iff]
  constructor
  · intro yes r used
    cases h : LocalBinary.isBinary r with
    | true => exact yes r (List.mem_append_left _ (List.mem_filter.mpr ⟨used,h⟩))
    | false =>
      have inPending : r ∈ pending f := List.mem_filter.mpr ⟨used,by simp [h]⟩
      have collected : r ∈ (groups f).flatten :=
        (maximal_union _ _).mpr ((coverage_iff f).mp covered inPending)
      exact yes r (List.mem_append_right _ collected)
  · intro yes r used
    rcases List.mem_append.mp used with inBase | inGroups
    · exact yes r (List.mem_filter.mp inBase).1
    · obtain ⟨g,seen,hr⟩ := List.mem_flatten.mp inGroups
      exact yes r (List.mem_filter.mp (group_pending seen hr)).1

def solve (f : CNF Nat) : Option Bool :=
  if coverage f then Distributed.solve (layout f) else none

theorem solve_exact {f : CNF Nat} {answer : Bool} (checked : solve f = some answer) :
    answer = true ↔ f.Satisfiable := by
  unfold solve at checked
  split at checked
  · rename_i cover
    exact (Distributed.solve_exact checked).trans (exists_congr (fun a => by rw [layout_exact cover a]))
  · contradiction

def Laminar (gs : List (CNF Nat)) : Prop :=
  ∀ g ∈ gs, ∀ h ∈ gs, (∃ r, r ∈ g ∧ r ∈ h) → g ⊆ h ∨ h ⊆ g

private theorem stars_same {f : CNF Nat} {v w : Nat} (forward : star f v ⊆ star f w)
    (backward : star f w ⊆ star f v) : star f v = star f w := by
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun on => (List.mem_filter.mp (forward (List.mem_filter.mpr ⟨hr,on⟩))).2,
    fun on => (List.mem_filter.mp (backward (List.mem_filter.mpr ⟨hr,on⟩))).2⟩

theorem laminar_groups_disjoint {f : CNF Nat} (laminar : Laminar (candidates f))
    {g h : CNF Nat} (here : g ∈ groups f) (there : h ∈ groups f) (apart : h ≠ g) :
    ∀ r ∈ g, r ∉ h := by
  obtain ⟨listed,kept⟩ := List.mem_filter.mp here
  obtain ⟨visible,other⟩ := List.mem_filter.mp there
  intro r hr hh
  have directions : g ⊆ h ∧ h ⊆ g := by
    rcases laminar g listed h visible ⟨r,hr,hh⟩ with forward | backward
    · refine ⟨forward,?_⟩
      by_contra miss
      have mark := List.any_eq_true.mpr ⟨h,visible,(strict_iff g h).mpr ⟨forward,miss⟩⟩
      simp [mark] at kept
    · refine ⟨?_,backward⟩
      by_contra miss
      have mark := List.any_eq_true.mpr ⟨g,listed,(strict_iff h g).mpr ⟨backward,miss⟩⟩
      simp [mark] at other
  obtain ⟨v,_,_,rfl⟩ := candidate_origin listed
  obtain ⟨w,_,_,rfl⟩ := candidate_origin visible
  exact apart (stars_same directions.2 directions.1)

private theorem project_down {f g : CNF Nat} {us ns : List Nat} (sub : ns ⊆ us)
    (exactView : ∀ a, g.eval a = true ↔ Projects f us a) (a : Nat → Bool) :
    Projects g ns a ↔ Projects f ns a := by
  constructor
  · rintro ⟨b,seen,agrees⟩
    obtain ⟨w,model,inner⟩ := (exactView b).mp seen
    exact ⟨w,model,fun v has => (inner v (sub has)).trans (agrees v has)⟩
  · rintro ⟨b,model,agrees⟩
    exact ⟨b,(exactView b).mpr ⟨b,model,fun _ _ => rfl⟩,agrees⟩

theorem eligible_private_covered {f : CNF Nat} {v : Nat} {p : Network}
    (width : ∀ r ∈ f, r.length ≤ 3) (good : eligible f v = true)
    (privatePivot : v ∉ Distributed.boundary p (star f v)) :
    (Distributed.projectOne (star f v,Distributed.boundary p (star f v))).isSome = true := by
  let s := star f v
  let names := Distributed.boundary p s
  have guard := good
  simp only [eligible,Bool.and_eq_true,Bool.not_eq_true'] at guard
  obtain ⟨_,_,passed⟩ := guard
  have sub : names ⊆ exterior f v := by
    intro w hw
    refine List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr (Distributed.boundary_mem.mp hw).1,?_⟩
    simp only [bne_iff_ne]
    intro same
    subst w
    exact privatePivot hw
  have narrow : ∀ r ∈ s, r.length ≤ 3 := fun r h => width r (List.mem_filter.mp (List.mem_filter.mp h).1).1
  have shape : BatchBinary.shape (LocalBinary.start s) = true := by
    apply (BatchBinary.shape_iff _).mpr
    constructor
    · exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    · intro r hr
      obtain ⟨inside,big⟩ := List.mem_filter.mp hr
      have top := narrow r inside
      have bottom : ¬ r.length ≤ 2 := by simpa [LocalBinary.isBinary] using big
      omega
  have pivot : CommonPivot.common (LocalBinary.start s).2 v = true := by
    apply (CommonPivot.common_iff ..).mpr
    intro r hr
    exact (CommonPivot.touches_iff ..).mp (List.mem_filter.mp (List.mem_filter.mp hr).1).2
  cases found : Distributed.projectOne (s,exterior f v) with
  | none =>
    change (Distributed.projectOne (s,exterior f v)).isSome = true at passed
    simp [found] at passed
  | some g =>
    have known := Distributed.projectOne_sound found
    let h := Distributed.binaryProject (g,names)
    have binary : LocalBinary.Binary g := fun r hr => (known.1 r hr).1
    have rep (a : Nat → Bool) : h.eval a = true ↔ Projects s names a :=
      (Distributed.binaryProject_exact (q := (g,names)) binary a).trans (project_down sub known.2 a)
    exact Distributed.projectOne_complete shape (Or.inr ⟨v,pivot⟩)
      (fun r hr => (Distributed.binaryProject_row (q := (g,names)) hr).1) rep

theorem group_covered {f g : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (laminar : Laminar (candidates f)) (used : g ∈ groups f) :
    (Distributed.projectOne (g,Distributed.boundary (layout f) g)).isSome = true := by
  obtain ⟨v,_,good,rfl⟩ := candidate_origin (List.mem_filter.mp used).1
  apply eligible_private_covered width good
  intro exposed
  rcases (Distributed.boundary_mem.mp exposed).2 with baseUse | ⟨t,ht,diff,touches⟩
  · have guard := good
    simp only [eligible,Bool.and_eq_true,Bool.not_eq_true'] at guard
    have seen : (base f).distinctVars.contains v = true :=
      List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr baseUse)
    have absent := guard.1
    rw [seen] at absent
    contradiction
  · obtain ⟨r,inside,sign,lit⟩ := CNF.mem_vars.mp touches
    have inStar : r ∈ star f v := List.mem_filter.mpr ⟨group_pending ht inside,
      (CommonPivot.touches_iff v r).mpr ⟨(v,sign),lit,rfl⟩⟩
    exact laminar_groups_disjoint laminar used ht diff r inStar inside

theorem solve_complete {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (cover : coverage f = true) (laminar : Laminar (candidates f)) :
    (solve f).isSome = true := by
  have core : LocalBinary.Binary (base f) := fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2
  have ready : (Distributed.compile (layout f)).isSome = true :=
    Distributed.compile_complete core fun g used => group_covered width laminar used
  cases built : Distributed.compile (layout f) with
  | none => simp [built] at ready
  | some g => simp [solve,cover,Distributed.solve,built]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Discovered
