import AffineConditionalSyndromeClosure

namespace BooleanWitnessAlgebra.Conditional.Syndrome.DensePair

open Cslib Cslib.BitString

set_option maxHeartbeats 1900000

theorem xor_list_read (m : Nat) (xs : Options) :
    ofList m (listXor m xs) = (xs.map (ofList m)).sum := by
  calc
    _ = ofList m (listXor m (List.ofFn fun j : Fin xs.length => xs[j])) :=
      congrArg (fun rows => ofList m (listXor m rows)) (@List.ofFn_getElem Bits xs).symm
    _ = _ := by
      rw [listXor_eq_ofFn_sum,ofList_ofFn,← List.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map xs (ofList m))

private theorem xor_self (m : Nat) (a : Bits) :
    listXor m [a,a] = List.replicate m false := by
  have rhs : (List.replicate m false : Bits).length = m := List.length_replicate
  have leftZero : ofList m (listXor m [a,a]) = 0 := by
    rw [ofList_listXor_pair]
    funext i
    change (ofList m a i + ofList m a i) = (0 : Bool)
    cases ofList m a i <;> rfl
  have rightZero : ofList m (List.replicate m false) = 0 := by
    funext i
    simp [ofList,Bool.zero_eq_false]
  exact (ofFn_ofList (length_listXor ..)).symm.trans
    ((congrArg List.ofFn (leftZero.trans rightZero.symm)).trans (ofFn_ofList rhs))

private theorem zero_inSpan (m : Nat) (cols : Options) :
    inSpan cols (List.replicate m false) = true := by
  have read : ofList m (List.replicate m false) = 0 := by
    funext i
    simp [ofList,Bool.zero_eq_false]
  rw [inSpan_exact,List.length_replicate,read]
  exact (span m cols).zero_mem

theorem dense_short_neutral (m : Nat) {xs : Options} (nonempty : xs ≠ []) (short : xs.length ≤ 2)
    (z : Bits) : dense m (xs,[z]) = true := by
  let nilWord : Bits := List.replicate m false
  have right : normalize m [z] = [nilWord] := by
    simp only [normalize,anchor,List.headD_cons,List.map_cons,List.map_nil,xor_self,nilWord]
    rfl
  cases xs with
  | nil => contradiction
  | cons a tail =>
    cases tail with
    | nil =>
      have left : normalize m [a] = [nilWord] := by
        simp only [normalize,anchor,List.headD_cons,List.map_cons,List.map_nil,xor_self,nilWord]
        rfl
      have basisNil : hull [nilWord,nilWord] = [] := by
        simp [hull,extend,nilWord,zero_inSpan]
      simp only [dense,summarize,left,right,List.cons_append,List.nil_append,basisNil]
      rfl
    | cons b more =>
      have empty : more = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at short
        omega
      subst more
      let v := listXor m [b,a]
      have left : normalize m [a,b] =
          ([nilWord,v] : Options).eraseDupsBy (fun a b => decide (a = b)) := by
        simp only [normalize,anchor,List.headD_cons,List.map_cons,List.map_nil,xor_self,nilWord,v]
      by_cases equal : v = nilWord
      · have only : normalize m [a,b] = [nilWord] := by
          rw [left,equal,List.eraseDupsBy_cons]
          simp
        have basisNil : hull [nilWord,nilWord] = [] := by
          simp [hull,extend,nilWord,zero_inSpan]
        simp only [dense,summarize,only,right,List.cons_append,List.nil_append,basisNil]
        rfl
      · have both : normalize m [a,b] = [nilWord,v] := by
          rw [left,List.eraseDupsBy_cons]
          simp only [List.filter_cons,decide_eq_false_iff_not,equal,List.filter_nil]
          rfl
        by_cases included : inSpan [] v = true
        · have basisNil : hull [nilWord,v,nilWord] = [] := by
            simp [hull,extend,nilWord,zero_inSpan,included]
          simp only [dense,summarize,both,right,List.cons_append,List.nil_append,basisNil]
          rfl
        · have basisOne : hull [nilWord,v,nilWord] = [v] := by
            simp [hull,extend,nilWord,zero_inSpan,included]
          simp only [dense,summarize,both,right,List.cons_append,List.nil_append,basisOne]
          rfl

end BooleanWitnessAlgebra.Conditional.Syndrome.DensePair
