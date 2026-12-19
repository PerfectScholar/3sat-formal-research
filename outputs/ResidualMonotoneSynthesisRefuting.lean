import ResidualMonotoneSynthesisRows

/-! Every locally refuting source clause has a candidate in the finite enumeration. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis

open Cslib.Logic.PL

private theorem opposite_unique (x y z : Bool) (xy : x ≠ y) (xz : x ≠ z) : y = z := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem refuting_candidate {aux : Finset Nat} {blocks : Bool → Finset Nat} {k : Nat}
    (C : Chart aux blocks k) {raw : Clause Nat} {side : Bool} {q : Nat}
    (separate : Disjoint (blocks side) aux)
    (located : ∀ l ∈ raw, l.1 ∈ aux ∨ l.1 ∈ blocks side)
    (positive : ∀ l ∈ raw, l.1 ∉ aux → l.2 = true)
    (off : ∀ l ∈ raw, ∀ h : l.1 ∈ aux, C.phase q ⟨l.1,h⟩ ≠ l.2)
    (hiddenExists : ∃ l ∈ raw, l.1 ∈ aux) (width : raw.length ≤ 3) :
    ∃ c ∈ rows k side, c.activeAt q = true ∧ raw ⊆ C.decode c := by
  let p := (positions side).filter fun v => (C.name v,true) ∈ raw
  let entry (j : Nat) : Nat × Bool := (j,!q.testBit j)
  let u := (List.range k).filter fun j => C.decodeInner (entry j) ∈ raw
  let r : Row := ⟨p,u.map entry⟩
  have inP (i : Nat) (h : i ∈ p) : i ∈ positions side := (List.mem_filter.mp h).1
  have inU (j : Nat) (h : j ∈ u) : j < k := List.mem_range.mp (List.mem_filter.mp h).1
  have pSub : p.Sublist (positions side) := List.filter_sublist ..
  have uSub : u.Sublist (List.range k) := List.filter_sublist ..
  have chosenInner (l : Literal Nat) (seen : l ∈ raw) (inside : l.1 ∈ aux) :
      ∃ j ∈ u, C.decodeInner (entry j) = l := by
    let j := C.columns.symm ⟨l.1,inside⟩
    have name : C.columns j = ⟨l.1,inside⟩ := C.columns.apply_symm_apply _
    have atCol : C.phase q (C.columns j) ≠ (C.decodeInner (entry j.val)).2 :=
      (C.inner_off q j _).mpr (by cases q.testBit j.val <;> decide)
    have pol : (C.decodeInner (entry j.val)).2 = l.2 :=
      opposite_unique _ _ _ atCol (by simpa only [name] using off l seen inside)
    have same : C.decodeInner (entry j.val) = l := by
      apply Prod.ext
      · change (C.decodeInner (j.val,!q.testBit j.val)).1 = l.1
        rw [C.inner_decode,name]
      · exact pol
    refine ⟨j.val,List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt,?_⟩,same⟩
    exact decide_eq_true (same.symm ▸ seen)
  have decodedSub : raw ⊆ C.decode r := by
    intro l seen
    by_cases inside : l.1 ∈ aux
    · obtain ⟨j,present,read⟩ := chosenInner l seen inside
      exact List.mem_append_right _ (List.mem_map.mpr ⟨entry j,List.mem_map_of_mem present,read⟩)
    · have localName := (located l seen).resolve_left inside
      obtain ⟨i,inSide,equal⟩ := C.name_onto side localName
      have same : (C.name i,true) = l := Prod.ext equal (positive l seen inside).symm
      have inList : i ∈ p := List.mem_filter.mpr ⟨inSide,decide_eq_true (same.symm ▸ seen)⟩
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i,inList,same⟩)
  have sourceSub : C.decode r ⊆ raw := by
    intro l included
    rcases List.mem_append.mp included with outside | inside
    · obtain ⟨i,offered,rfl⟩ := List.mem_map.mp outside
      exact of_decide_eq_true (List.mem_filter.mp offered).2
    · obtain ⟨z,allowed,rfl⟩ := List.mem_map.mp inside
      obtain ⟨j,selected,rfl⟩ := List.mem_map.mp allowed
      exact of_decide_eq_true (List.mem_filter.mp selected).2
  have outerNodup : (p.map fun i => (C.name i,true)).Nodup := by
    apply List.Nodup.map_on _ (pSub.nodup (positions_nodup side))
    intro i inI j inJ same
    exact C.name_inj (inP i inI) (inP j inJ) (congrArg Prod.fst same)
  have innerNodup : (u.map fun j => C.decodeInner (entry j)).Nodup := by
    apply List.Nodup.map_on _ (uSub.nodup List.nodup_range)
    intro j inJ i inI equal
    let j' : Fin k := ⟨j,inU j inJ⟩
    let i' : Fin k := ⟨i,inU i inI⟩
    change C.decodeInner (j'.val, !q.testBit j'.val) = C.decodeInner (i'.val, !q.testBit i'.val) at equal
    rw [C.inner_decode,C.inner_decode] at equal
    exact congrArg Fin.val (C.columns.injective (Subtype.ext (congrArg Prod.fst equal)))
  have nodup : (C.decode r).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨outerNodup,by simpa only [r,List.map_map,Function.comp_def] using innerNodup,?_⟩
    intro l left right
    obtain ⟨v,inV,rfl⟩ := List.mem_map.mp left
    obtain ⟨z,atZ,readZ⟩ := List.mem_map.mp right
    obtain ⟨j,inJ,rfl⟩ := List.mem_map.mp atZ
    let idx : Fin k := ⟨j,inU j inJ⟩
    change C.decodeInner (idx.val,!q.testBit idx.val) = (C.name v,true) at readZ
    rw [C.inner_decode] at readZ
    have same : (C.columns idx).val = C.name v := congrArg Prod.fst readZ
    exact Finset.disjoint_left.mp separate (C.name_mem (inP v inV)) (same ▸ (C.columns idx).property)
  have length_le : p.length + u.length ≤ 3 := by
    have count := nodup.length_le_of_subset sourceSub
    change (p.map _ ++ (u.map entry).map _).length ≤ raw.length at count
    rw [List.length_append,List.length_map,List.length_map,List.length_map] at count
    omega
  obtain ⟨l,seen,inside⟩ := hiddenExists
  obtain ⟨j,used,_⟩ := chosenInner l seen inside
  have positiveLength := List.length_pos_of_mem used
  have indices : (r.interior.map Prod.fst) = u := by
    simp [r,entry,List.map_map,Function.comp_def]
  have enumerated : r ∈ rows k side := rows_iff.mpr
    ⟨pSub,indices.symm ▸ uSub,by simpa [r] using positiveLength,by simpa [r] using length_le⟩
  refine ⟨r,enumerated,?_,decodedSub⟩
  apply List.all_eq_true.mpr
  intro l used
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp used
  change (q.testBit j != !q.testBit j) = true
  cases q.testBit j <;> rfl

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis
