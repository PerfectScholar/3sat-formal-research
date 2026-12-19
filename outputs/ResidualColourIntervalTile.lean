import ResidualColourLargeGirthTilePhases

/-! Check whether a live interval and its actual boundary carry an induced trace of the edge tile. -/
namespace CanonicalResidual.ColourApexFold.IntervalTile

open LargeGirthPadding (fragment place)
open TwoPortProjection (interior interior_member exterior exterior_member Phase phaseColour)

abbrev Ports := Option Nat × Option Nat

def slots : List Nat := List.range 21

def kept (g : Graph) (start : Nat) : List Nat := slots.filter fun j => g.1.contains (start+j)

def region (g : Graph) (start : Nat) : List Nat := (kept g start).map (start+·)

def codes (g : Graph) (start : Nat) : List Nat := (kept g start).map (·+1)

def ends (p : Ports) : List Nat := p.1.toList ++ p.2.toList

def code (start : Nat) (p : Ports) (x : Nat) : Nat :=
  if p.1 == some x then 0 else if p.2 == some x then 22 else x-start+1

def full (g : Graph) (start : Nat) : Bool := slots.all fun j => g.1.contains (start+j)

def localMatch (g : Graph) (start : Nat) (r : List Nat) (p : Ports) : Bool :=
  let visible := ends p ++ r
  visible.all fun x => visible.all fun y =>
    if r.contains x || r.contains y then adjacent g x y == adjacent fragment (code start p x) (code start p y)
    else true

def boundary (g : Graph) (r : List Nat) : List Nat :=
  g.1.dedup.filter fun y => !r.contains y && r.any (fun x => adjacent g x y)

theorem mem_boundary {g : Graph} {r : List Nat} {y : Nat} : y ∈ boundary g r ↔
    y ∈ g.1 ∧ y ∉ r ∧ ∃ x ∈ r,adjacent g x y = true := by
  simp only [boundary,List.mem_filter,List.mem_dedup,Bool.and_eq_true_iff,List.any_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem]

theorem mem_region {g : Graph} {start x : Nat} : x ∈ region g start ↔
    x ∈ g.1 ∧ start ≤ x ∧ x < start+21 := by
  constructor
  · intro used
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
    obtain ⟨inSlots,live⟩ := List.mem_filter.mp hj
    have inRange : j < 21 := List.mem_range.mp inSlots
    exact ⟨List.contains_iff_mem.mp live,by omega,by omega⟩
  · rintro ⟨present,lower,upper⟩
    have recover : start+(x-start) = x := by omega
    exact List.mem_map.mpr ⟨x-start,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),List.contains_iff_mem.mpr (recover.symm ▸ present)⟩,recover⟩

theorem mem_codes {g : Graph} {start j : Nat} : j ∈ codes g start ↔ j ∈ List.range 22 ∧ 0 < j ∧
    start+(j-1) ∈ region g start := by
  constructor
  · intro used
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp used
    have range : k < 21 := List.mem_range.mp (List.mem_filter.mp hk).1
    refine ⟨List.mem_range.mpr (by omega),by omega,?_⟩
    rw [Nat.add_sub_cancel]
    exact List.mem_map_of_mem hk
  · rintro ⟨bound,positive,present⟩
    have small := List.mem_range.mp bound
    have label := (mem_region.mp present).1
    refine List.mem_map.mpr ⟨j-1,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      List.contains_iff_mem.mpr label⟩,by omega⟩

theorem full_iff_codes {g : Graph} {start : Nat} : full g start = true ↔
    ∀ j,0 < j → j < 22 → j ∈ codes g start := by
  constructor
  · intro yes j positive small
    have slot : j-1 ∈ slots := List.mem_range.mpr (by omega)
    refine List.mem_map.mpr ⟨j-1,List.mem_filter.mpr ⟨slot,List.all_eq_true.mp yes _ slot⟩,by omega⟩
  · intro every
    apply List.all_eq_true.mpr
    intro j inSlots
    have jSmall := List.mem_range.mp inSlots
    have h := (mem_codes.mp (every (j+1) (by omega) (by omega))).2.2
    rw [Nat.add_sub_cancel] at h
    exact List.contains_iff_mem.mpr (mem_region.mp h).1

structure Valid (g : Graph) (start : Nat) (p : Ports) : Prop where
  live : region g start ≠ []
  unique : (ends p).Nodup
  real : ∀ v ∈ ends p,v ∈ g.1
  below : ∀ v ∈ ends p,v < start
  enclosed : ∀ x ∈ region g start,∀ y ∈ g.1,adjacent g x y = true → y ∈ ends p ∨ y ∈ region g start
  matched : localMatch g start (region g start) p = true

theorem valid_of_checks {g : Graph} {start : Nat} {p : Ports} {r : List Nat}
    (trace : r = region g start) (nonempty : r ≠ []) (unique : (ends p).Nodup)
    (exactBoundary : ∀ y,y ∈ ends p ↔ y ∈ boundary g r)
    (below : (ends p).all (fun y => y < start) = true) (matched : localMatch g start r p = true) : Valid g start p := by
  subst r
  refine ⟨nonempty,unique,fun y hy => (mem_boundary.mp ((exactBoundary y).mp hy)).1,?_,?_,matched⟩
  · exact fun y hy => of_decide_eq_true (List.all_eq_true.mp below y hy)
  · intro x hx y hy link
    by_cases inside : y ∈ region g start
    · exact .inr inside
    · exact .inl ((exactBoundary y).mpr (mem_boundary.mpr ⟨hy,inside,x,hx,link⟩))

theorem code_private {g : Graph} {start x : Nat} {p : Ports} (valid : Valid g start p)
    (used : x ∈ region g start) : code start p x = x-start+1 := by
  have lower := (mem_region.mp used).2.1
  have first : p.1 ≠ some x := by
    intro eq
    have inEnds : x ∈ ends p := by simp [ends,eq]
    exact (Nat.not_lt_of_ge lower) (valid.below x inEnds)
  have last : p.2 ≠ some x := by
    intro eq
    have inEnds : x ∈ ends p := by simp [ends,eq]
    exact (Nat.not_lt_of_ge lower) (valid.below x inEnds)
  simp [code,first,last]

theorem code_first {start : Nat} {p : Ports} {a : Nat} (first : p.1 = some a) : code start p a = 0 := by
  simp [code,first]

theorem code_last {start : Nat} {p : Ports} {b : Nat} (unique : (ends p).Nodup)
    (last : p.2 = some b) : code start p b = 22 := by
  have first : p.1 ≠ some b := by
    intro eq
    simp [ends,eq,last] at unique
  simp [code,first,last]

theorem code_mem_local {g : Graph} {start x : Nat} {p : Ports} (valid : Valid g start p)
    (used : x ∈ ends p ++ region g start) :
    code start p x ∈ (interior fragment (0,22) (codes g start)).1 := by
  apply interior_member.mpr
  rcases List.mem_append.mp used with port | privateX
  · have bits : p.1 = some x ∨ p.2 = some x := by simpa [ends,eq_comm] using port
    exact bits.elim (fun h => .inl (code_first h)) (fun h => .inr (.inl (code_last valid.unique h)))
  · refine .inr (.inr ?_)
    have lower := (mem_region.mp privateX).2.1
    have upper := (mem_region.mp privateX).2.2
    rw [code_private valid privateX]
    refine mem_codes.mpr ⟨List.mem_range.mpr (by omega),by omega,?_⟩
    have eq : start+(x-start+1-1) = x := by omega
    rwa [eq]

theorem matched_link {g : Graph} {start : Nat} {p : Ports} (valid : Valid g start p) {x y : Nat}
    (hx : x ∈ ends p ++ region g start) (hy : y ∈ ends p ++ region g start)
    (internal : x ∈ region g start ∨ y ∈ region g start) :
    adjacent g x y = adjacent fragment (code start p x) (code start p y) := by
  have matchXY := List.all_eq_true.mp (List.all_eq_true.mp valid.matched x hx) y hy
  have touches : ((region g start).contains x || (region g start).contains y) = true := by
    exact Bool.or_eq_true_iff.mpr (internal.imp List.contains_iff_mem.mpr List.contains_iff_mem.mpr)
  simpa only [touches,ite_true,beq_iff_eq] using matchXY

end CanonicalResidual.ColourApexFold.IntervalTile
