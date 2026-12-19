import ResidualTripleBoundaryWidth
import ResidualProjectionWidthNeighbors

/-! Compile all short failed-extension witnesses over the original boundary variables. -/
namespace CanonicalResidual.ComplementaryTriple.Boundary

open Cslib.Logic.PL

def masks : List (List Nat) := (List.range 6).sublists

def select (xs : List Piece) (mask : List Nat) : List Piece :=
  (xs.zipIdx.filter (fun p => mask.contains p.2)).map Prod.fst

def candidates (xs : List Piece) : List (List Piece) := (masks.map (select xs)).dedup

def accepted (xs : List Piece) : Bool := decide ((outside xs).length ≤ 6) && !feasible xs

def project (xs : List Piece) : CNF Nat := ((candidates xs).filter accepted).map outside

theorem accepted_exact {xs : List Piece} : accepted xs = true ↔ (outside xs).length ≤ 6 ∧ feasible xs = false := by
  simp [accepted]

theorem select_sublist (xs : List Piece) (mask : List Nat) : (select xs mask).Sublist xs := by
  have sub : (xs.zipIdx.filter (fun p => mask.contains p.2)).Sublist xs.zipIdx := List.filter_sublist
  have h := sub.map Prod.fst
  rw [List.zipIdx_map_fst] at h
  exact h

private theorem select_member {xs : List Piece} {mask : List Nat} {r : Piece} : r ∈ select xs mask ↔
    ∃ i ∈ mask, xs[i]? = some r := by
  constructor
  · intro used
    obtain ⟨⟨v,i⟩,h,eq⟩ := List.mem_map.mp used
    change v = r at eq
    subst v
    obtain ⟨inXs,admitted⟩ := List.mem_filter.mp h
    exact ⟨i,List.contains_iff_mem.mp admitted,List.mem_zipIdx_iff_getElem?.mp inXs⟩
  · rintro ⟨i,admitted,inXs⟩
    have pair : (r,i) ∈ xs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr inXs
    exact List.mem_map.mpr ⟨(r,i),List.mem_filter.mpr ⟨pair,List.contains_iff_mem.mpr admitted⟩,rfl⟩

theorem candidates_complete {xs ys : List Piece} (good : Good xs) (used : ys.Sublist xs) :
    ∃ zs ∈ candidates xs, zs.Perm ys := by
  let mask := (List.range 6).filter (fun j => (xs[j]?).any ys.contains)
  have present : mask ∈ masks := List.mem_sublists.mpr (List.filter_sublist ..)
  refine ⟨select xs mask,List.mem_dedup.mpr (List.mem_map_of_mem present),?_⟩
  apply (List.perm_ext_iff_of_nodup ((select_sublist xs mask).nodup good.rows_unique) (used.nodup good.rows_unique)).mpr
  intro r
  rw [select_member]
  constructor
  · rintro ⟨i,inMask,seen⟩
    have yes := (List.mem_filter.mp inMask).2
    simpa [seen] using yes
  · intro found
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp (used.subset found)
    obtain ⟨small,_⟩ := List.getElem?_eq_some_iff.mp atIndex
    have budget := good.rows_budget
    exact ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simp [atIndex,found]⟩,atIndex⟩

theorem outside_eval {xs : List Piece} (a : Nat → Bool) : Clause.eval a (outside xs) = true ↔
    ∃ r ∈ xs, Clause.eval a r.2 = true := by
  simp only [Clause.eval_eq_true_iff, outside,List.mem_flatMap]
  exact ⟨fun ⟨l,⟨r,used,hit⟩,yes⟩ => ⟨r,used,l,hit,yes⟩,
    fun ⟨r,used,l,hit,yes⟩ => ⟨l,⟨r,used,hit⟩,yes⟩⟩

theorem project_width (xs : List Piece) : ∀ c ∈ project xs, c.length ≤ 6 := by
  intro c used
  obtain ⟨ys,seen,rfl⟩ := List.mem_map.mp used
  exact (accepted_exact.mp (List.mem_filter.mp seen).2).1

theorem project_clause_count (xs : List Piece) : (project xs).length ≤ 64 := by
  have count : masks.length = 64 := by decide
  rw [project,List.length_map]
  have acceptedCount := List.length_filter_le accepted (candidates xs)
  have candidateCount := (List.dedup_sublist (masks.map (select xs))).length_le
  simp only [List.length_map,count] at candidateCount
  exact acceptedCount.trans candidateCount

def Extends (xs : List Piece) (a : Nat → Bool) : Prop :=
  ∃ s ∈ phases, ∀ r ∈ xs, holds s r = true ∨ Clause.eval a r.2 = true

theorem project_exact {xs : List Piece} (good : Good xs) (a : Nat → Bool) :
    (project xs).eval a = true ↔ Extends xs a := by
  classical
  constructor
  · intro model
    let active := xs.filter (fun r => !Clause.eval a r.2)
    have activeSmall : active.Sublist xs := List.filter_sublist ..
    have possibility : feasible active = true := by
      cases avoided : feasible active
      · obtain ⟨ys,sub,size,bad⟩ := six_witness (good.restrict activeSmall) avoided
        obtain ⟨zs,inCandidates,perm⟩ := candidates_complete good (sub.trans activeSmall)
        have shape : (outside zs).length ≤ 6 := (perm.flatMap_right Prod.snd).length_eq.le.trans size
        have no : feasible zs = false := by
          apply Bool.eq_false_iff.mpr
          intro yes
          obtain ⟨s,allowed,all⟩ := feasible_exact.mp yes
          have violates : feasible ys = true := feasible_exact.mpr ⟨s,allowed,fun r used => all r (perm.mem_iff.mpr used)⟩
          simp [bad] at violates
        have row : outside zs ∈ project xs :=
          List.mem_map_of_mem (List.mem_filter.mpr ⟨inCandidates,accepted_exact.mpr ⟨shape,no⟩⟩)
        obtain ⟨r,seen,on⟩ := (outside_eval a).mp ((CNF.eval_eq_true_iff ..).mp model _ row)
        have selected : r ∈ active := sub.subset (perm.mem_iff.mp seen)
        have off := (List.mem_filter.mp selected).2
        simp [on] at off
      · rfl
    obtain ⟨s,allowed,all⟩ := feasible_exact.mp possibility
    refine ⟨s,allowed,fun r used => ?_⟩
    cases h : Clause.eval a r.2
    · exact Or.inl (all r (List.mem_filter.mpr ⟨used,by simp [h]⟩))
    · exact Or.inr rfl
  · rintro ⟨s,allowed,all⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨ys,seen,rfl⟩ := List.mem_map.mp used
    obtain ⟨listed,accept⟩ := List.mem_filter.mp seen
    obtain ⟨mask,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp listed)
    have sub := select_sublist xs mask
    obtain ⟨_,bad⟩ := accepted_exact.mp accept
    apply (outside_eval a).mpr
    by_contra no
    have yes : feasible (select xs mask) = true := feasible_exact.mpr ⟨s,allowed,fun r h =>
      (all r (sub.subset h)).resolve_right (fun on => no ⟨r,h,on⟩)⟩
    simp [bad] at yes

def wide : List Piece := [([(0,true)],[(3,true),(4,true)]),([(1,true)],[(5,true),(6,true)]),
  ([(2,true)],[(7,true),(8,true)])]

def wideClause : Clause Nat := [(3,true),(4,true),(5,true),(6,true),(7,true),(8,true)]

theorem good_wide : Good wide := ⟨by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem wide_project : project wide = [wideClause] := by decide

theorem wide_exact (a : Nat → Bool) : Extends wide a ↔ Clause.eval a wideClause = true := by
  rw [← project_exact good_wide,wide_project,CNF.eval_cons,CNF.eval_nil,Bool.and_true]

private def extNames : Finset Nat := {3,4,5,6,7,8}

theorem width_six_required (summary : Key) (exact : ∀ a : Nat → Bool, Holds a summary ↔ Extends wide a) :
    ∃ r ∈ summary, 6 ≤ r.card := by
  let reject : Nat → Bool := fun _ => false
  have off : ¬ Holds reject summary := by
    rw [exact reject,wide_exact]
    decide
  have on (v : Nat) (mem : v ∈ extNames) :
      Holds (LocalWitnessRepair.overwrite reject v (!(reject v))) summary := by
    rw [exact _,wide_exact]
    simp only [extNames,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have count : extNames.card = 6 := by decide
  simpa [count] using width_of_accepting_neighbors summary reject extNames off on

end CanonicalResidual.ComplementaryTriple.Boundary

#print axioms CanonicalResidual.ComplementaryTriple.Boundary.project_exact
#print axioms CanonicalResidual.ComplementaryTriple.Boundary.width_six_required
