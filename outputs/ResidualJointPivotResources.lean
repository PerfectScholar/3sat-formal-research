import ResidualJointPivot
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Subperm

/-! The pair step respects the same finite literal alphabet and clause budget as the single step. -/
namespace CanonicalResidual.JointPivot

open Cslib.Logic.PL
open PairProjection (Input phase localRows outsideRows disjoin)

theorem pool_literals (p : Input) {f : CNF Nat} (raw : f ∈ pool p)
    {l : Literal Nat} (found : l ∈ f.flatten) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2.1 ∧ l.1 ≠ p.2.2 := by
  let good := l ∈ p.1.flatten ∧ l.1 ≠ p.2.1 ∧ l.1 ≠ p.2.2
  have fromPhase (x y : Bool) (found : l ∈ (phase p x y).flatten) : good := by
    obtain ⟨r,hr,hit⟩ := List.mem_flatten.mp found
    obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp hr
    have has := (List.mem_filter.mp hit).1
    obtain ⟨t,ht,_,shape⟩ := CNF.mem_restrict.mp hs
    have source : l ∈ t := (List.mem_filter.mp (shape ▸ has)).1
    refine ⟨List.mem_flatten.mpr ⟨t,(List.mem_filter.mp ht).1,source⟩,?_,?_⟩
    · intro eq
      have mem : l.1 ∈ ((localRows p).restrict p.2.1 x).vars := CNF.mem_vars.mpr ⟨s,hs,l.2,has⟩
      rw [eq] at mem
      exact CNF.notMem_vars_restrict (localRows p) p.2.1 x mem
    · intro eq
      have mem : l.1 ∈ (phase p x y).vars := CNF.mem_vars.mpr ⟨_,hr,l.2,hit⟩
      rw [eq] at mem
      exact CNF.notMem_vars_restrict ((localRows p).restrict p.2.1 x) p.2.2 y mem
  simp only [pool,List.mem_cons,List.not_mem_nil,or_false] at raw
  rcases raw with rfl | rfl | rfl | rfl
  · exact fromPhase false false found
  · exact fromPhase false true found
  · exact fromPhase true false found
  · exact fromPhase true true found

theorem emitted_literals (p : Input) (fs : List (CNF Nat)) (fromPool : fs ⊆ pool p)
    {l : Literal Nat} (hl : l ∈ (outsideRows p ++ (emit fs).map List.dedup).flatten) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2.1 ∧ l.1 ≠ p.2.2 := by
  let good := l ∈ p.1.flatten ∧ l.1 ≠ p.2.1 ∧ l.1 ≠ p.2.2
  have fromSlot (i : Nat) (found : l ∈ (slot fs i).flatten) : good := by
    rw [slot,List.getD_eq_getElem?_getD] at found
    cases h : fs[i]? with
    | none => simp [h] at found
    | some f =>
      simp only [h,Option.getD_some] at found
      exact pool_literals p (fromPool (List.mem_of_getElem? h)) found
  have joined (f g : CNF Nat) (left : l ∈ f.flatten → good) (right : l ∈ g.flatten → good)
      (found : l ∈ (disjoin f g).flatten) : good := by
    obtain ⟨r,hr,hit⟩ := List.mem_flatten.mp found
    obtain ⟨u,hu,other⟩ := List.mem_flatMap.mp hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp other
    rcases List.mem_append.mp hit with first | second
    · exact left (List.mem_flatten.mpr ⟨u,hu,first⟩)
    · exact right (List.mem_flatten.mpr ⟨v,hv,second⟩)
  obtain ⟨r,hr,inRow⟩ := List.mem_flatten.mp hl
  rcases List.mem_append.mp hr with keep | new
  · have hf := List.mem_filter.mp keep
    refine ⟨List.mem_flatten.mpr ⟨r,hf.1,inRow⟩,?_,?_⟩
    · intro eq
      have hit : PairProjection.touches p.2 r = true := List.any_eq_true.mpr ⟨l,inRow,by simp [eq]⟩
      have off := hf.2
      simp [hit] at off
    · intro eq
      have hit : PairProjection.touches p.2 r = true := List.any_eq_true.mpr ⟨l,inRow,by simp [eq]⟩
      have off := hf.2
      simp [hit] at off
  · obtain ⟨raw,seen,rfl⟩ := List.mem_map.mp new
    have found : l ∈ (emit fs).flatten :=
      List.mem_flatten.mpr ⟨raw,seen,List.mem_dedup.mp inRow⟩
    exact joined _ _ (joined _ _ (fromSlot 0) (fromSlot 1)) (joined _ _ (fromSlot 2) (fromSlot 3)) found

theorem output_literals (p : Input) {l : Literal Nat} (hl : l ∈ (output p).flatten) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2.1 ∧ l.1 ≠ p.2.2 :=
  emitted_literals p _ (prune_subset _) hl

theorem output_row_subperm {initial : CNF Nat} {p : Input} (rows : ∀ r ∈ p.1, r.Subperm initial.flatten)
    {r : Clause Nat} (hr : r ∈ output p) : r.Subperm initial.flatten := by
  rcases List.mem_append.mp hr with keep | new
  · exact rows r (List.mem_filter.mp keep).1
  · have unique : r.Nodup := by
      obtain ⟨raw,_,rfl⟩ := List.mem_map.mp new
      exact List.nodup_dedup raw
    apply unique.subperm
    intro l hl
    have occurs := (output_literals p (List.mem_flatten.mpr ⟨r,hr,hl⟩)).1
    obtain ⟨s,hs,hit⟩ := List.mem_flatten.mp occurs
    exact (rows s hs).subset hit

theorem removes_two_active (p : Input) (apart : p.2.1 ≠ p.2.2)
    (first : p.2.1 ∈ p.1.vars) (second : p.2.2 ∈ p.1.vars) :
    (output p).vars.toFinset.card + 2 ≤ p.1.vars.toFinset.card := by
  let old := p.1.vars.toFinset
  let next := (output p).vars.toFinset
  let gone : Finset Nat := {p.2.1,p.2.2}
  have vars (v : Nat) (hv : v ∈ next) : v ∈ old ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp hv)
    obtain ⟨inside,left,right⟩ := output_literals p (l := (v,b)) (List.mem_flatten.mpr ⟨r,hr,lit⟩)
    obtain ⟨s,hs,hit⟩ := List.mem_flatten.mp inside
    exact ⟨List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨s,hs,b,hit⟩),left,right⟩
  have split : Disjoint next gone := by
    apply Finset.disjoint_left.mpr
    intro v hv hg
    have blocked := vars v hv
    simp only [gone,Finset.mem_insert,Finset.mem_singleton] at hg
    exact hg.elim blocked.2.1 blocked.2.2
  have sub : next ∪ gone ⊆ old := by
    intro v hv
    rcases Finset.mem_union.mp hv with keep | erased
    · exact (vars v keep).1
    · simp only [gone,Finset.mem_insert,Finset.mem_singleton] at erased
      rcases erased with rfl | rfl
      · exact List.mem_toFinset.mpr first
      · exact List.mem_toFinset.mpr second
  have two : gone.card = 2 := by simp [gone,apart]
  have size := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint split,two] at size
  exact size

end CanonicalResidual.JointPivot

#print axioms CanonicalResidual.JointPivot.output_row_subperm
#print axioms CanonicalResidual.JointPivot.removes_two_active
