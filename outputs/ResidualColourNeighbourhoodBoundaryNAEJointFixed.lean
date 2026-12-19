import ResidualColourNeighbourhoodBoundaryNAEEdgeLocalSolve

namespace CanonicalResidual.NAE.LowOccurrence.JointFixed

open Cslib.Logic.PL
open Cslib.Complexity

set_option maxRecDepth 17500
set_option maxHeartbeats 1700000

def atSite (x k : Nat) : Nat := 9*x+k
def home (x : Nat) : Nat := atSite x 0

def pattern : Formula :=
  [[(1,true),(4,true),(0,true)],[(1,true),(5,true),(7,true)],[(1,true),(6,true),(8,true)],
   [(2,true),(4,true),(7,true)],[(2,true),(5,true),(8,true)],[(2,true),(6,true),(0,true)],
   [(3,true),(4,true),(8,true)],[(3,true),(5,true),(0,true)],[(3,true),(6,true),(7,true)]]

def patch (x : Nat) : Formula := pattern.relabel (atSite x)
def extra (names : List Nat) : Formula := names.flatMap patch
def padded (f : Formula) : Formula := f.relabel home ++ extra f.distinctVars

theorem indices_left (x : Nat) : Function.Injective (atSite x) := by
  intro _ _ eq
  exact Nat.add_left_cancel eq

theorem home_injective : Function.Injective home := by
  intro _ _ eq
  unfold home atSite at eq
  omega

theorem sites_disjoint {x y k j : Nat} (hk : k < 9) (hj : j < 9)
    (same : atSite x k = atSite y j) : x = y ∧ k = j := by
  unfold atSite at same
  omega

private theorem pattern_names_bounded :
    ∀ r ∈ pattern, ∀ v ∈ r.map Prod.fst, v < 9 := by unfold pattern; decide +kernel

theorem pattern_exact_three : pattern.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide)

private theorem hit_pattern_three : ∀ k : Fin 9, (hitRows pattern k).length = 3 := by
  decide +kernel

private theorem hit_pattern_nodup : ∀ k : Fin 9, (hitRows pattern k).Nodup := by
  decide +kernel

private theorem pattern_separates : ∀ k j : Fin 9, k ≠ j →
    ∃ r ∈ pattern, k.val ∈ r.map Prod.fst ∧ j.val ∉ r.map Prod.fst := by
  unfold pattern
  decide +kernel

private theorem pattern_linear :
    ∀ r ∈ pattern, ∀ s ∈ pattern, r ≠ s →
      ∀ a ∈ r.map Prod.fst, ∀ b ∈ r.map Prod.fst, a ≠ b →
      a ∈ s.map Prod.fst → b ∉ s.map Prod.fst := by
  unfold pattern
  decide +kernel

theorem names_relabel (name : Nat → Nat) (r : Row) :
    (r.relabel name).map Prod.fst = (r.map Prod.fst).map name := by
  simp [Clause.relabel,List.map_map,Function.comp_def]

theorem variable_relabel (name : Nat → Nat) (f : Formula) :
    (f.relabel name).vars = f.vars.map name := by
  induction f with
  | nil => rfl
  | cons r rest ih =>
    change CNF.vars (r.relabel name :: CNF.relabel name rest) = _
    rw [vars_cons,names_relabel,ih,vars_cons,List.map_append]

theorem relabel_ternary (name : Nat → Nat) (inject : Function.Injective name)
    {f : Formula} (width : f.IsExactThreeDistinct) : (f.relabel name).IsExactThreeDistinct := by
  intro r used
  obtain ⟨c,source,rfl⟩ := List.mem_map.mp used
  refine ⟨by simpa [Clause.relabel] using (width c source).1,?_⟩
  rw [names_relabel]
  exact ((width c source).2).map inject

theorem padded_exact_three {f : Formula} (width : f.IsExactThreeDistinct) :
    (padded f).IsExactThreeDistinct := by
  intro r used
  rcases List.mem_append.mp used with old | added
  · exact relabel_ternary home home_injective width r old
  · obtain ⟨x,_,inside⟩ := List.mem_flatMap.mp added
    exact relabel_ternary (atSite x) (indices_left x) pattern_exact_three r inside

theorem patch_owns_name {x : Nat} {r : Row} (fromPatch : r ∈ patch x) {v : Nat}
    (has : v ∈ r.map Prod.fst) : ∃ k < 9, v = atSite x k := by
  obtain ⟨before,used,rfl⟩ := List.mem_map.mp fromPatch
  rw [names_relabel] at has
  obtain ⟨k,near,rfl⟩ := List.mem_map.mp has
  exact ⟨k,pattern_names_bounded before used k near,rfl⟩

theorem patch_line {x : Nat} {r s : Row} (hr : r ∈ patch x) (hs : s ∈ patch x)
    (distinct : r ≠ s) {a b : Nat} (inR₁ : a ∈ r.map Prod.fst) (inR₂ : b ∈ r.map Prod.fst)
    (apart : a ≠ b) (inS₁ : a ∈ s.map Prod.fst) : b ∉ s.map Prod.fst := by
  intro inS₂
  obtain ⟨r,recordR,rfl⟩ := List.mem_map.mp hr
  obtain ⟨s,recordS,rfl⟩ := List.mem_map.mp hs
  rw [names_relabel] at inR₁ inR₂ inS₁ inS₂
  obtain ⟨u,ur,eu⟩ := List.mem_map.mp inR₁
  obtain ⟨v,vr,ev⟩ := List.mem_map.mp inR₂
  obtain ⟨u',us,eu'⟩ := List.mem_map.mp inS₁
  obtain ⟨v',vs,ev'⟩ := List.mem_map.mp inS₂
  have sameU := indices_left x (eu.trans eu'.symm)
  have sameV := indices_left x (ev.trans ev'.symm)
  subst u'
  subst v'
  have diff : r ≠ s := fun same => distinct (congrArg (Clause.relabel (atSite x)) same)
  exact pattern_linear r recordR s recordS diff u ur v vr
    (fun same => apart (eu.symm.trans (by rw [same,ev]))) us vs

theorem carries_relabel (name : Nat → Nat) (inject : Function.Injective name) (x : Nat) (r : Row) :
    carries (name x) (r.relabel name) = carries x r := by
  apply Bool.eq_iff_iff.mpr
  rw [carries,carries,names_relabel,List.contains_iff_mem,List.contains_iff_mem]
  constructor
  · rintro h
    obtain ⟨v,used,same⟩ := List.mem_map.mp h
    exact (inject same) ▸ used
  · exact List.mem_map_of_mem

theorem hit_relabel (name : Nat → Nat) (inject : Function.Injective name) (x : Nat) (f : Formula) :
    hitRows (f.relabel name) (name x) = (hitRows f x).relabel name := by
  simp only [CNF.relabel,hitRows,List.filter_map,Function.comp_def,carries_relabel name inject]

theorem patch_hit_length (x : Nat) (k : Fin 9) : (hitRows (patch x) (atSite x k)).length = 3 := by
  rw [patch,hit_relabel _ (indices_left x)]
  simpa [CNF.relabel] using hit_pattern_three k

theorem patch_hit_nodup (x : Nat) (k : Fin 9) : (hitRows (patch x) (atSite x k)).Nodup := by
  rw [patch,hit_relabel _ (indices_left x),CNF.relabel]
  apply (hit_pattern_nodup k).map
  intro r s same
  have litInject : Function.Injective (Prod.map (atSite x) (id : Bool → Bool)) := by
    rintro ⟨a,s⟩ ⟨b,t⟩ eq
    exact Prod.ext (indices_left x (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
  exact List.map_injective_iff.mpr litInject same

theorem patch_has_separation (x : Nat) (k : Fin 9) {v : Nat} (apart : atSite x k ≠ v) :
    ∃ r ∈ patch x, atSite x k ∈ r.map Prod.fst ∧ v ∉ r.map Prod.fst := by
  by_cases near : ∃ j : Fin 9, v = atSite x j
  · obtain ⟨j,rfl⟩ := near
    have diff : k ≠ j := fun eq => apart (congrArg (fun k : Fin 9 => atSite x k) eq)
    obtain ⟨r,used,has,off⟩ := pattern_separates k j diff
    refine ⟨r.relabel (atSite x),List.mem_map_of_mem used,?_,?_⟩
    · rw [names_relabel]
      exact List.mem_map_of_mem has
    · rw [names_relabel]
      rintro named
      obtain ⟨m,inR,eq⟩ := List.mem_map.mp named
      exact off (indices_left x eq ▸ inR)
  · have someRow : hitRows (patch x) (atSite x k) ≠ [] := by
      intro empty
      have size := patch_hit_length x k
      rw [empty] at size
      contradiction
    obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ someRow
    obtain ⟨source,hit⟩ := mem_hitRows.mp used
    refine ⟨r,source,List.contains_iff_mem.mp hit,fun wrong => ?_⟩
    obtain ⟨j,hj,eq⟩ := patch_owns_name source wrong
    exact near ⟨⟨j,hj⟩,eq⟩

theorem padded_name_site {f : Formula} {v : Nat} (used : v ∈ (padded f).vars) :
    ∃ x ∈ f.distinctVars, ∃ k : Fin 9, v = atSite x k := by
  rw [padded,vars_append] at used
  rcases List.mem_append.mp used with old | fresh
  · rw [variable_relabel] at old
    obtain ⟨x,near,rfl⟩ := List.mem_map.mp old
    exact ⟨x,CNF.mem_distinctVars.mpr near,0,rfl⟩
  · obtain ⟨r,inExtra,b,inRow⟩ := CNF.mem_vars.mp fresh
    obtain ⟨x,live,there⟩ := List.mem_flatMap.mp inExtra
    obtain ⟨k,small,eq⟩ := patch_owns_name there (List.mem_map_of_mem (f := Prod.fst) inRow)
    exact ⟨x,live,⟨k,small⟩,eq⟩

theorem padded_no_twins {f : Formula} {x y : Nat} (used : x ∈ (padded f).vars)
    (different : x ≠ y) : hitRows (padded f) x ≠ hitRows (padded f) y := by
  obtain ⟨owner,old,k,rfl⟩ := padded_name_site used
  obtain ⟨r,block,live,off⟩ := patch_has_separation owner k different
  have inF : r ∈ padded f :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨owner,old,block⟩)
  have inHit := mem_hitRows.mpr ⟨inF,List.contains_iff_mem.mpr live⟩
  intro same
  exact off (List.contains_iff_mem.mp (mem_hitRows.mp (same ▸ inHit)).2)

private theorem patch_except_owner {x y : Nat} {k : Fin 9} (different : x ≠ y) :
    hitRows (patch y) (atSite x k) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  obtain ⟨source,hit⟩ := mem_hitRows.mp used
  obtain ⟨j,bound,eq⟩ := patch_owns_name source (List.contains_iff_mem.mp hit)
  exact different (sites_disjoint k.isLt bound eq).1

private theorem hit_extra (names : List Nat) (unique : names.Nodup) (x : Nat) (k : Fin 9) :
    hitRows (extra names) (atSite x k) =
      if x ∈ names then hitRows (patch x) (atSite x k) else [] := by
  induction names with
  | nil => rfl
  | cons owner rest ih =>
    obtain ⟨absent,uniqueRest⟩ := List.nodup_cons.mp unique
    change hitRows (patch owner ++ extra rest) (atSite x k) = _
    rw [hitRows,List.filter_append,← hitRows,← hitRows,ih uniqueRest]
    by_cases eq : x = owner
    · subst owner
      simp [absent]
    · rw [patch_except_owner eq]
      simp [eq]

theorem private_hit {f : Formula} {x : Nat} {k : Fin 9}
    (old : x ∈ f.distinctVars) (privateCell : k.val ≠ 0) :
    hitRows (padded f) (atSite x k) = hitRows (patch x) (atSite x k) := by
  have noOld : hitRows (f.relabel home) (atSite x k) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q used
    obtain ⟨fromF,hit⟩ := mem_hitRows.mp used
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp fromF
    have names := List.contains_iff_mem.mp hit
    rw [names_relabel] at names
    obtain ⟨v,_,same⟩ := List.mem_map.mp names
    exact privateCell (sites_disjoint (x := x) (y := v) k.isLt (by decide : 0 < 9) same.symm).2
  rw [padded,hitRows,List.filter_append,← hitRows,← hitRows,noOld,hit_extra _ (CNF.nodup_distinctVars _)]
  simp [old]

theorem old_hit_more_than_three {f : Formula} {x : Nat} (old : x ∈ f.distinctVars) :
    3 < (hitRows (padded f) (home x)).length := by
  have witness : ∃ r ∈ f, carries x r = true := by
    obtain ⟨r,used,b,found⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp old)
    exact ⟨r,used,List.contains_iff_mem.mpr (List.mem_map_of_mem (f := Prod.fst) found)⟩
  obtain ⟨r,used,hit⟩ := witness
  have positive : 0 < (hitRows (f.relabel home) (home x)).length := by
    have member : r.relabel home ∈ hitRows (f.relabel home) (home x) :=
      mem_hitRows.mpr ⟨List.mem_map_of_mem used,by rw [carries_relabel home home_injective,hit]⟩
    exact List.length_pos_of_mem member
  have count : (hitRows (extra f.distinctVars) (home x)).length = 3 := by
    change (hitRows (extra f.distinctVars) (atSite x (0 : Fin 9))).length = 3
    rw [hit_extra _ (CNF.nodup_distinctVars _),ite_eq_left old]
    exact patch_hit_length x 0
  rw [padded,hitRows,List.filter_append,List.length_append]
  change 3 < (hitRows (f.relabel home) (home x)).length + (hitRows (extra f.distinctVars) (home x)).length
  omega

#print axioms padded_exact_three
#print axioms padded_no_twins
#print axioms old_hit_more_than_three

end CanonicalResidual.NAE.LowOccurrence.JointFixed

