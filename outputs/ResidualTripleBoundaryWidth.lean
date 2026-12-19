import ResidualTripleBoundary

/-! Every failed interior extension has a witness with at most six exterior literals. -/
namespace CanonicalResidual.ComplementaryTriple.Boundary

open Cslib.Logic.PL

private theorem enough_sublist {xs ys : List Piece} (unique : ys.Nodup) (sub : ys ⊆ xs)
    (wide : (outside ys).length ≤ 6) (bad : feasible ys = false) :
    ∃ zs, zs.Sublist xs ∧ (outside zs).length ≤ 6 ∧ feasible zs = false := by
  obtain ⟨zs,perm,kept⟩ := unique.subperm sub
  refine ⟨zs,kept,?_,?_⟩
  · exact (perm.flatMap_right Prod.snd).length_eq.le.trans wide
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨s,phase,all⟩ := feasible_exact.mp yes
    have yes' : feasible ys = true := feasible_exact.mpr ⟨s,phase,fun r h => all r (perm.mem_iff.mpr h)⟩
    simp [bad] at yes'

private theorem opposite_units {xs : List Piece} (good : Good xs) {v : Nat}
    (left : (v,false) ∈ unitLits xs) (right : (v,true) ∈ unitLits xs) :
    ∃ ys, ys.Sublist xs ∧ (outside ys).length ≤ 6 ∧ feasible ys = false := by
  obtain ⟨p,hp,first⟩ := mem_unitLits.mp left
  obtain ⟨q,hq,second⟩ := mem_unitLits.mp right
  have diff : p ≠ q := by
    rintro rfl
    rw [first] at second
    cases second
  have unique : ([p,q] : List Piece).Nodup := by simp [diff]
  have inUnits : ([p,q] : List Piece) ⊆ units xs := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact mem_units.mpr ⟨hp,by simp [isUnit,first]⟩
    · exact mem_units.mpr ⟨hq,by simp [isUnit,second]⟩
  have width : (outside [p,q]).length ≤ 4 := unit_weight good inUnits
  apply enough_sublist unique (fun _ h => (mem_units.mp (inUnits h)).1) (width.trans (by decide))
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨s,_,all⟩ := feasible_exact.mp yes
  have a := (unit_holds first).mp (all p (by simp))
  have b := (unit_holds second).mp (all q (by simp))
  cases a.symm.trans b

private def unitNames (xs : List Piece) : List Nat := (unitLits xs).map Prod.fst

private theorem unit_names_unique {xs : List Piece} (good : Good xs)
    (no : ¬ ∃ v, (v,false) ∈ unitLits xs ∧ (v,true) ∈ unitLits xs) : (unitNames xs).Nodup := by
  apply (unitLits_unique good).map_on
  rintro ⟨v,b⟩ left ⟨w,c⟩ right eq
  change v = w at eq
  subst w
  cases b <;> cases c
  · rfl
  · exact (no ⟨v,left,right⟩).elim
  · exact (no ⟨v,right,left⟩).elim
  · rfl

private theorem names_bounded {xs : List Piece} (good : Good xs) : unitNames xs ⊆ List.range 3 := by
  intro v used
  obtain ⟨l,inUnits,rfl⟩ := List.mem_map.mp used
  obtain ⟨r,hr,one⟩ := mem_unitLits.mp inUnits
  exact List.mem_range.mpr (good.bounded r hr l (by simp [one]))

private theorem names_full {xs : List Piece} (good : Good xs) (unique : (unitNames xs).Nodup)
    (count : (units xs).length = 3) : List.range 3 ⊆ unitNames xs := by
  have subset : (unitNames xs).toFinset ⊆ (List.range 3).toFinset :=
    fun _ h => List.mem_toFinset.mpr (names_bounded good (List.mem_toFinset.mp h))
  have size : (unitNames xs).length = 3 := by simp [unitNames,unitLits_length,count]
  have same : (unitNames xs).toFinset = (List.range 3).toFinset := by
    apply Finset.eq_of_subset_of_card_le subset
    rw [List.toFinset_card_of_nodup unique,List.toFinset_card_of_nodup List.nodup_range,size]
    decide
  intro v used
  apply List.mem_toFinset.mp
  rw [same]
  exact List.mem_toFinset.mpr used

private def onlyName (r : Piece) : Nat := (r.1.headD (0,false)).1

private theorem map_unit_names (xs : List Piece) : (units xs).map onlyName = unitNames xs := by
  have sorted (ys : List Piece) (good : ∀ r ∈ ys, isUnit r = true) :
      ys.map onlyName = (slots ys).map Prod.fst := by
    induction ys with
    | nil => rfl
    | cons r ys ih =>
      obtain ⟨l,one⟩ := unit_row (good r (by simp))
      have tail := ih (fun a inside => good a (List.mem_cons_of_mem _ inside))
      simp [slots,onlyName,one,tail]
  exact sorted _ (fun r h => (mem_units.mp h).2)

private theorem cover_from_blocker {xs : List Piece} (good : Good xs) (unique : (unitNames xs).Nodup)
    (count : (units xs).length = 3) {s : Phase} (phaseOn : ∀ r ∈ units xs, holds s r = true)
    {blocker : Piece} (used : blocker ∈ xs) (fail : holds s blocker ≠ true) :
    ∃ ys, ys.Sublist xs ∧ (outside ys).length ≤ 6 ∧ feasible ys = false := by
  let needed := (units xs).filter (fun r => (blocker.1.map Prod.fst).contains (onlyName r))
  have source {r : Piece} (inside : r ∈ needed) : r ∈ units xs := (List.mem_filter.mp inside).1
  have distinct : blocker ∉ needed := fun h => fail (phaseOn _ (source h))
  have neededUnique : needed.Nodup := (good.rows_unique.filter _).filter _
  have totalUnique : (blocker :: needed).Nodup := List.nodup_cons.mpr ⟨distinct,neededUnique⟩
  have chosenUnique : (needed.map onlyName).Nodup := by
    apply ((List.filter_sublist ..).map onlyName).nodup
    rw [map_unit_names]
    exact unique
  have named : needed.map onlyName ⊆ blocker.1.map Prod.fst := by
    intro v found
    obtain ⟨u,present,rfl⟩ := List.mem_map.mp found
    exact List.contains_iff_mem.mp (List.mem_filter.mp present).2
  have atMost : needed.length ≤ blocker.1.length := by
    simpa using chosenUnique.length_le_of_subset named
  have weight := unit_weight good (fun _ h => source h)
  have cap := good.width blocker used
  have full := names_full good unique count
  have sourceAll : blocker :: needed ⊆ xs := by
    intro r inList
    rcases List.mem_cons.mp inList with rfl | rest
    · exact used
    · exact (mem_units.mp (source rest)).1
  apply enough_sublist totalUnique sourceAll (show (outside (blocker :: needed)).length ≤ 6 by
    simp only [outside,List.flatMap_cons,List.length_append] at weight ⊢
    omega)
  apply Bool.eq_false_iff.mpr
  ·
    intro yes
    obtain ⟨t,_,all⟩ := feasible_exact.mp yes
    obtain ⟨l,inBlocker,on⟩ := List.any_eq_true.mp (all blocker (by simp))
    have index : l.1 ∈ unitNames xs := full (List.mem_range.mpr (good.bounded blocker used l inBlocker))
    obtain ⟨p,inUnitLits,eq⟩ := List.mem_map.mp index
    obtain ⟨r,seen,one⟩ := mem_unitLits.mp inUnitLits
    have unit : r ∈ units xs := mem_units.mpr ⟨seen,by simp [isUnit,one]⟩
    have wanted : r ∈ needed := List.mem_filter.mpr ⟨unit,List.contains_iff_mem.mpr (by
      rw [onlyName,one]
      exact List.mem_map.mpr ⟨l,inBlocker,eq.symm⟩)⟩
    have first := (unit_holds one).mp (phaseOn r unit)
    have second := (unit_holds one).mp (all r (List.mem_cons_of_mem _ wanted))
    have unchanged : atPhase s l.1 = atPhase t l.1 := by rw [← eq,first,second]
    exact fail (List.any_eq_true.mpr ⟨l,inBlocker,by rwa [unchanged]⟩)

theorem six_witness {xs : List Piece} (good : Good xs) (bad : feasible xs = false) :
    ∃ ys, ys.Sublist xs ∧ (outside ys).length ≤ 6 ∧ feasible ys = false := by
  by_cases opposing : ∃ v, (v,false) ∈ unitLits xs ∧ (v,true) ∈ unitLits xs
  · obtain ⟨v,left,right⟩ := opposing
    exact opposite_units good left right
  have unique := unit_names_unique good opposing
  have maximum : (units xs).length ≤ 3 := by
    simpa [unitNames,unitLits_length] using unique.length_le_of_subset (names_bounded good)
  by_cases small : (units xs).length ≤ 2
  · exact ⟨xs,List.Sublist.refl _,small_units_width good small,bad⟩
  have count : (units xs).length = 3 := by omega
  cases unitFeasible : feasible (units xs)
  · exact ⟨units xs,List.filter_sublist ..,by simpa [count] using unit_weight good (fun _ h => h),unitFeasible⟩
  · obtain ⟨s,inPhases,covered⟩ := feasible_exact.mp unitFeasible
    have missing : ∃ p ∈ xs, holds s p ≠ true := by
      by_contra none
      have yes : feasible xs = true := feasible_exact.mpr ⟨s,inPhases,fun p h => by
        by_contra wrong
        exact none ⟨p,h,wrong⟩⟩
      simp [bad] at yes
    obtain ⟨r,used,fail⟩ := missing
    exact cover_from_blocker good unique count covered used fail

end CanonicalResidual.ComplementaryTriple.Boundary

#print axioms CanonicalResidual.ComplementaryTriple.Boundary.six_witness
