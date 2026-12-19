import ResidualScopePairLiftCertificate

/-! A pair of compatible fibres has an affine generating set with linear row count. -/
namespace CanonicalResidual.ScopeAffineSamples

open SameScopeTrim (Table value)
open ScopeConsistency (Names Word)
open ScopePairLift (names fuse mergeWord mergedValue shared signature value_mapped)

abbrev Stamped := Word × Word

def stamp (t : Table) (xs : Names) : List Stamped := t.2.map fun w => (signature t xs w,w)

def leader (key : Word) (pool : List Stamped) : Option Stamped := pool.find? (fun p => p.1 == key)

def arm (left right : List Stamped) : List (Word × Word) :=
  left.filterMap (fun p => (leader p.1 right).map (fun q => (p.2,q.2)))

def corners (t u : Table) : List (Word × Word) :=
  let key := shared t u
  let left := stamp t key
  let right := stamp u key
  arm left right ++ (arm right left).map Prod.swap

def sample (t u : Table) : Table := (names t u,(corners t u).map (fun p => mergeWord t u p.1 p.2))

private theorem leader_mem {key : Word} {pool : List Stamped} {p : Stamped}
    (h : leader key pool = some p) : p ∈ pool ∧ p.1 = key :=
  ⟨List.mem_of_find?_eq_some h,beq_iff_eq.mp (List.find?_some (p := fun q : Stamped => q.1 == key) h)⟩

private theorem leader_exists {key : Word} {pool : List Stamped} {p : Stamped}
    (used : p ∈ pool) (same : p.1 = key) : ∃ q, leader key pool = some q := by
  cases h : leader key pool with
  | none => exact (((List.find?_eq_none.mp h) p used) (by simp [same])).elim
  | some q => exact ⟨q,rfl⟩

private theorem arm_in {left right : List Stamped} {p q : Stamped}
    (present : p ∈ left) (match_ : leader p.1 right = some q) : (p.2,q.2) ∈ arm left right :=
  List.mem_filterMap.mpr ⟨p,present,by simp [match_]⟩

private theorem arm_source {left right : List Stamped} {w z : Word} (h : (w,z) ∈ arm left right) :
    ∃ p ∈ left, ∃ q ∈ right, p.2 = w ∧ q.2 = z ∧ q.1 = p.1 := by
  obtain ⟨p,used,returned⟩ := List.mem_filterMap.mp h
  cases got : leader p.1 right with
  | none => simp [got] at returned
  | some q =>
    have result : p.2 = w ∧ q.2 = z := by simpa [got] using returned
    exact ⟨p,used,q,(leader_mem got).1,result.1,result.2,(leader_mem got).2⟩

private theorem stamp_exact {t : Table} {ns : Names} {p : Stamped} (seen : p ∈ stamp t ns) :
    p.2 ∈ t.2 ∧ p.1 = signature t ns p.2 := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp seen
  exact ⟨hw,rfl⟩

theorem corners_source {t u : Table} {w z : Word} (seen : (w,z) ∈ corners t u) :
    w ∈ t.2 ∧ z ∈ u.2 ∧ ScopeConsistency.agrees t u w z = true := by
  rcases List.mem_append.mp seen with left | right
  · obtain ⟨p,hp,q,hq,rfl,rfl,same⟩ := arm_source left
    have pl := stamp_exact hp
    have qr := stamp_exact hq
    exact ⟨pl.1,qr.1,(ScopePairLift.agrees_signatures ..).mpr (pl.2.symm.trans (same.symm.trans qr.2))⟩
  · obtain ⟨⟨a,b⟩,used,pairEq⟩ := List.mem_map.mp right
    change (b,a) = (w,z) at pairEq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pairEq
    obtain ⟨p,hp,q,hq,rfl,rfl,keyEq⟩ := arm_source used
    have pl := stamp_exact hq
    have qr := stamp_exact hp
    exact ⟨pl.1,qr.1,(ScopePairLift.agrees_signatures ..).mpr (pl.2.symm.trans (keyEq.trans qr.2))⟩

theorem sample_sub {t u : Table} : (sample t u).2 ⊆ (fuse t u).2 := by
  intro combined seen
  obtain ⟨⟨w,z⟩,used,rfl⟩ := List.mem_map.mp seen
  obtain ⟨hw,hz,agree⟩ := corners_source used
  exact List.mem_flatMap.mpr ⟨w,hw,List.mem_map_of_mem (List.mem_filter.mpr ⟨hz,agree⟩)⟩

theorem sample_count (t u : Table) : (sample t u).2.length ≤ t.2.length + u.2.length := by
  simp only [sample,corners,List.length_append,List.length_map]
  have one : (arm (stamp t (shared t u)) (stamp u (shared t u))).length ≤ (stamp t (shared t u)).length :=
    List.length_filterMap_le _ _
  have two : (arm (stamp u (shared t u)) (stamp t (shared t u))).length ≤ (stamp u (shared t u)).length :=
    List.length_filterMap_le _ _
  simpa only [stamp,List.length_map] using Nat.add_le_add one two

theorem three_corners {t u : Table} {w z : Word} (hw : w ∈ t.2) (hz : z ∈ u.2)
    (fits : ScopeConsistency.agrees t u w z = true) :
    ∃ w₀ z₀, (w,z₀) ∈ corners t u ∧ (w₀,z₀) ∈ corners t u ∧ (w₀,z) ∈ corners t u := by
  let key := shared t u
  let p : Stamped := (signature t key w,w)
  let q : Stamped := (signature u key z,z)
  have hp : p ∈ stamp t key := List.mem_map_of_mem hw
  have hq : q ∈ stamp u key := List.mem_map_of_mem hz
  have equal : q.1 = p.1 := ((ScopePairLift.agrees_signatures ..).mp fits).symm
  obtain ⟨q₀,toRight⟩ := leader_exists hq equal
  obtain ⟨p₀,toLeft⟩ := leader_exists hp equal.symm
  have sameKey : p₀.1 = p.1 := (leader_mem toLeft).2.trans equal
  have common : leader p₀.1 (stamp u key) = some q₀ := by rwa [sameKey]
  refine ⟨p₀.2,q₀.2,List.mem_append_left _ (arm_in hp toRight),
    List.mem_append_left _ (arm_in (leader_mem toLeft).1 common),?_⟩
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,arm_in hq toLeft,rfl⟩)

def xorTriple (a b c : Nat → Bool) (v : Nat) : Bool := (a v ^^ b v) ^^ c v

private theorem outside_zero (ns : Names) (a : Nat → Bool) {v : Nat} (off : v ∉ ns) :
    value ns (ns.map a) v = false := by
  have late : ns.length ≤ ns.idxOf v := Nat.le_of_not_gt (fun h => off (List.idxOf_lt_length_iff.mp h))
  have empty : (ns.map a)[ns.idxOf v]? = none := List.getElem?_eq_none_iff.mpr (by simpa only [List.length_map])
  simp [value,empty]

theorem merge_three (t u : Table) (w z w₀ z₀ : Word) :
    value (names t u) (mergeWord t u w z) =
      xorTriple (value (names t u) (mergeWord t u w z₀))
        (value (names t u) (mergeWord t u w₀ z₀)) (value (names t u) (mergeWord t u w₀ z)) := by
  funext v
  by_cases used : v ∈ names t u
  · simp only [mergeWord,value_mapped _ _ used,xorTriple,mergedValue]
    by_cases left : v ∈ t.1 <;> simp [left]
  · simp only [mergeWord,xorTriple,outside_zero _ _ used,Bool.false_xor]

theorem affine_checks (t u : Table) (good : (Nat → Bool) → Prop)
    (closed : ∀ a b c, good a → good b → good c → good (xorTriple a b c)) :
    (∀ w ∈ (sample t u).2, good (value (names t u) w)) ↔
      ∀ w ∈ (fuse t u).2, good (value (names t u) w) := by
  refine ⟨?_,fun h w hw => h w (sample_sub hw)⟩
  intro h word used
  obtain ⟨w,hw,present⟩ := List.mem_flatMap.mp used
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp present
  obtain ⟨hz,agree⟩ := List.mem_filter.mp hz
  obtain ⟨w₀,z₀,first,center,last⟩ := three_corners hw hz agree
  rw [merge_three t u w z w₀ z₀]
  exact closed _ _ _ (h _ (List.mem_map_of_mem first)) (h _ (List.mem_map_of_mem center))
    (h _ (List.mem_map_of_mem last))

end CanonicalResidual.ScopeAffineSamples
