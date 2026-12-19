import ResidualTwoPinChoiceNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 8000
set_option maxHeartbeats 1700000

private def firstSwitch : Clause Nat := [(0,true),(1,true),(2,true)]

private def secondSwitch : Clause Nat := [(3,true),(1,true),(2,true)]

private theorem first_mem (f : CNF Nat) : firstSwitch ∈ encoded f := by
  rw [← assemble_eq]
  exact List.mem_append_left _ (List.mem_map.mpr
    ⟨switchRow false false false,by decide,rfl⟩)

private theorem second_mem (f : CNF Nat) : secondSwitch ∈ encoded f := by
  rw [← assemble_eq]
  exact List.mem_append_left _ (List.mem_map.mpr
    ⟨switchRow true false false,by decide,rfl⟩)

private theorem normal_marker (f : CNF Nat) :
    [(5,true),(6,true),(7,true)] ∈ (compile (encoded f)).1 := by
  rw [compile_range]
  apply List.mem_map.mpr
  refine ⟨firstSwitch.relabel exterior,List.mem_map.mpr ⟨firstSwitch,?_,rfl⟩,rfl⟩
  apply List.mem_filter.mpr
  exact ⟨first_mem f,by decide⟩

theorem encoded_binary_refusal (f : CNF Nat) : decideResidual (compile (encoded f)) = none := by
  have no : binary (compile (encoded f)).1 = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (by decide : ¬ (3 ≤ 2)) ((binary_exact _).mp yes _ (normal_marker f))
  have same : (compile (encoded f)).1 = (compile (encoded f)).2 := by rw [compile_range]
  have noTwo : TwoSAT.solve (compile (encoded f)).1 = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have contradiction := (binary_exact _).mpr ((TwoSAT.solve_eq_true_iff _).mp hit).1
    rw [no] at contradiction
    cases contradiction
  have right : binary (compile (encoded f)).2 = false := same ▸ no
  have rightTwo : TwoSAT.solve (compile (encoded f)).2 = false := same ▸ noTwo
  simp [decideResidual,no,noTwo,right,rightTwo]

theorem positive_automatic_binary_refusal {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (sat : f.Satisfiable) : checkedCompactSolveAt (raw (encoded f)) = none := by
  rw [checkedCompactSolveAt_same,compactSolveAt,positive_automatic_residual shape sat]
  exact encoded_binary_refusal f

private def negativeGuards : Clause Nat := [(0,false),(3,false),(9,true)]

private theorem negative_guards_mem {f : CNF Nat} (hasRow : 0 < f.length) :
    negativeGuards ∈ encoded f := by
  rw [← assemble_eq]
  have pair : (f[0],0) ∈ f.zipIdx := by
    have valid : 0 < f.zipIdx.length := by simpa using hasRow
    have inList := List.getElem_mem (l := f.zipIdx) valid
    simpa only [List.getElem_zipIdx,Nat.zero_add] using inList
  have body : negativeGuards ∈ numberedCopy 0 f :=
    List.mem_flatMap.mpr ⟨(f[0],0),pair,List.mem_cons_self⟩
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ body))

theorem encoded_reserve_refusal {f : CNF Nat} (hasRow : 0 < f.length) :
    reserveGate (encoded f) = false := by
  have set0 : baseline (encoded f,0) = true := by
    apply List.any_eq_true.mpr
    exact ⟨firstSwitch,first_mem f,by change firstSwitch.contains (0,true) = true; decide⟩
  have set3 : baseline (encoded f,3) = true := by
    apply List.any_eq_true.mpr
    exact ⟨secondSwitch,second_mem f,by change secondSwitch.contains (3,true) = true; decide⟩
  have notThree : (satisfiedNames (encoded f,negativeGuards)).length < 3 := by
    have remaining : (satisfiedNames (encoded f,negativeGuards)).length =
        ((if baseline (encoded f,9) then [9] else []) : List Nat).length := by
      unfold satisfiedNames
      change (((negativeGuards.filter fun l => baseline (encoded f,l.1) == l.2).map Prod.fst).dedup).length = _
      cases last : baseline (encoded f,9) <;> simp [negativeGuards,set0,set3,last]
    rw [remaining]
    cases baseline (encoded f,9) <;> decide
  apply Bool.eq_false_iff.mpr
  intro accepted
  have three : 3 ≤ (satisfiedNames (encoded f,negativeGuards)).length :=
    of_decide_eq_true (List.all_eq_true.mp accepted _ (negative_guards_mem hasRow))
  omega

theorem positive_automatic_stall {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (hasRow : 0 < f.length) (sat : f.Satisfiable) : earlySolve (encoded f) = none := by
  simp [earlySolve,encoded_reserve_refusal hasRow,positive_automatic_binary_refusal shape sat]

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin
