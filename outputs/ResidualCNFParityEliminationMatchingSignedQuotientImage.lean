import ResidualCNFParityEliminationMatchingSignedQuotient

/-! The signed gate accepts the cyclic split images on which the deficit equals the source row count. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open ChoicePair (Choice)

set_option maxHeartbeats 650000
set_option maxRecDepth 12500

theorem source_of_choice {f : CNF Nat} (w : WidthThree f) {a : Choice}
    (ha : a ∈ pool (guarded f)) : ∃ i, ∃ j : SlotIndex w i, sourceChoice w i j = a := by
  obtain ⟨i,numbered,offered⟩ := pool_menu_iff.mp ha
  obtain ⟨j,value⟩ := (menu_option_iff w i _).mp offered
  exact ⟨i,j,Prod.ext numbered.symm value.symm⟩

private theorem exact_conflict {f : CNF Nat} (w : WidthThree f) (clean : DistinctClauseNames f)
    {i q : MenuIndex f} {j : SlotIndex w i} {k : SlotIndex w q} :
    ChoiceMatching.conflict (labelFrame (guarded f)) (sourceChoice w i j) (sourceChoice w q k) =
      collision (sourceLit w i j) (sourceLit w q k) := by
  apply Bool.eq_iff_iff.mpr
  rw [collision,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  by_cases apart : i ≠ q
  · exact conflict_signs_exact w apart
  · have sameRow : i = q := not_ne_iff.mp apart
    subst q
    simp only [ChoiceMatching.conflict,sourceChoice,bne_self_eq_false,Bool.false_and,Bool.false_eq_true]
    refine ⟨False.elim,?_⟩
    rintro ⟨same,different⟩
    let row := f[(sourceRow w i).val]
    have nodup : (row.map Prod.fst).Nodup := clean _ (List.getElem_mem (sourceRow w i).isLt)
    have names : (row.map Prod.fst)[j.val]'(by rw [List.length_map]; exact j.isLt) =
        (row.map Prod.fst)[k.val]'(by rw [List.length_map]; exact k.isLt) := by
      rw [List.getElem_map,List.getElem_map]
      exact same
    have slots : j = k := Fin.ext (nodup.getElem_inj_iff.mp names)
    exact different (slots ▸ rfl)

theorem label_present {table : CNF Nat} {options : List Choice} {a : Choice} (used : a ∈ options) :
    ChoiceMatching.label table options a ∈ options := by
  unfold ChoiceMatching.label
  cases h : options.find? (ChoiceMatching.near table options a) with
  | none => simpa using used
  | some v => exact List.mem_of_find?_eq_some h

theorem projected_name (f : ParityCNF) (a : Choice) :
    (projected (labelFrame f) (pool f) a).1 = (componentLabel f a).2.1 := rfl

theorem passage {f : CNF Nat} (w : WidthThree f) (clean : DistinctClauseNames f)
    {i r : MenuIndex f} {j : SlotIndex w i} {t : SlotIndex w r}
    (root : componentLabel (guarded f) (sourceChoice w i j) = sourceChoice w r t) :
    (projected (labelFrame (guarded f)) (pool (guarded f)) (sourceChoice w i j)).2 =
      ((sourceLit w i j).2 == (sourceLit w r t).2) := by
  have key := source_label_decodes w i j
  rw [root,variableAt_eq w (sourceOccurrence_mem w r t) (v := (sourceChoice w r t).2.1) rfl] at key
  change (sourceLit w r t).1 = (sourceLit w i j).1 at key
  change (!ChoiceMatching.conflict (labelFrame (guarded f)) (sourceChoice w i j)
    (componentLabel (guarded f) (sourceChoice w i j))) = _
  rw [root,exact_conflict w clean (i := i) (q := r) (j := j) (k := t)]
  simp only [collision,key,beq_self_eq_true,Bool.true_and]
  cases (sourceLit w i j).2 <;> cases (sourceLit w r t).2 <;> rfl

theorem guarded_scheme {f : CNF Nat} (w : WidthThree f)
    (cap : ∀ v, f.vars.count v ≤ 3) (clean : DistinctClauseNames f) (both : BothSigns f) :
    Scheme (labelFrame (guarded f)) (pool (guarded f)) := by
  intro a ha b hb _
  obtain ⟨i,j,rfl⟩ := source_of_choice w ha
  obtain ⟨q,k,rfl⟩ := source_of_choice w hb
  rw [exact_conflict w clean (i := i) (q := q) (j := j) (k := k)]
  by_cases same : (sourceLit w i j).1 = (sourceLit w q k).1
  · have joined := source_same_label w cap clean both (i := i) (q := q) (j := j) (k := k) same
    obtain ⟨r,t,read⟩ := source_of_choice w
      (label_present (table := labelFrame (guarded f)) (sourceChoice_mem w i j))
    have first := passage w clean (i := i) (j := j) (r := r) (t := t) read.symm
    have second := passage w clean (i := q) (j := k) (r := r) (t := t) (joined.symm.trans read.symm)
    have ports : (projected (labelFrame (guarded f)) (pool (guarded f)) (sourceChoice w i j)).1 =
        (projected (labelFrame (guarded f)) (pool (guarded f)) (sourceChoice w q k)).1 := by
      rw [projected_name,projected_name,joined]
    simp only [collision,same,beq_self_eq_true,ports,first,second,Bool.true_and]
    cases (sourceLit w i j).2 <;> cases (sourceLit w q k).2 <;> cases (sourceLit w r t).2 <;> rfl
  · have ports : (projected (labelFrame (guarded f)) (pool (guarded f)) (sourceChoice w i j)).1 ≠
        (projected (labelFrame (guarded f)) (pool (guarded f)) (sourceChoice w q k)).1 := by
      rw [projected_name,projected_name]
      intro equal
      exact same ((source_label_decodes w i j).symm.trans
        ((congrArg (variableAt f) equal).trans (source_label_decodes w q k)))
    have sourceApart : ((sourceLit w i j).1 == (sourceLit w q k).1) = false :=
      Bool.eq_false_iff.mpr (fun hit => same (beq_iff_eq.mp hit))
    have projectedApart : ((projected (labelFrame (guarded f)) (pool (guarded f)) (sourceChoice w i j)).1 ==
        (projected (labelFrame (guarded f)) (pool (guarded f)) (sourceChoice w q k)).1) = false :=
      Bool.eq_false_iff.mpr (fun hit => ports (beq_iff_eq.mp hit))
    simp only [collision,sourceApart,projectedApart,Bool.false_and]

theorem repeated_image_reduces {f : CNF Nat} (w : WidthThree f) (repeated : RepeatedNames f) :
    reduce (boundedImage f) = some (BinaryQuotient.prepare (formula (boundedImage f))) := by
  obtain ⟨shape,ready,_⟩ := boundedImage_keeps_class f
  have ⟨splitWidth,cap⟩ := split_bounds f
  have scheme : Scheme (labelFrame (boundedImage f)) (pool (boundedImage f)) :=
    guarded_scheme splitWidth cap (split_distinct_clause_names w repeated) (split_both_signs w)
  have yes := (checked_exact ..).mpr scheme
  rw [reduce,ite_eq_left ((shapeCheck_exact _).mpr shape),ite_eq_left ready]
  change (if checked (labelFrame (boundedImage f)) (signedTags (labelFrame (boundedImage f))
      (pool (boundedImage f))) then some (formula (boundedImage f)) else none).map BinaryQuotient.prepare = _
  rw [ite_eq_left yes,Option.map_some]

theorem repeated_image_matches_source {f : CNF Nat} (w : WidthThree f) (repeated : RepeatedNames f) :
    (BinaryQuotient.prepare (formula (boundedImage f))).Satisfiable ↔ f ∈ ThreeSAT :=
  (reduce_exact (repeated_image_reduces w repeated)).trans (boundedImage_exact f)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
