import ResidualPhaseBudgetResolution

/-! Exact local cost for four pairwise distinct crossings without duplicate literals. -/
namespace CanonicalResidual.PhaseJoin.Neighbourhood.Budget

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

abbrev encRow := BatchBinary.encRow
abbrev encLit := BatchBinary.encLit

def pivotCost (v : Nat) : Nat := 2 * (encLit (v,true)).length + 1

private theorem enc_perm {f g : CNF Nat} (eq : f.Perm g) :
    (encCNF f).length = (encCNF g).length := by
  change (encList encRow f).length = (encList encRow g).length
  rw [length_encList,length_encList]
  exact (eq.map _).sum_eq

private theorem row_cons (v : Nat) (s : Bool) (r : Clause Nat) :
    (encRow ((v,s) :: r)).length = pivotCost v + (encRow r).length := by
  simp only [encRow,BatchBinary.encRow,encList_cons,List.length_append,length_frame,pivotCost]
  have same : (encLit (v,s)).length = (encLit (v,true)).length := by
    simp [encLit,BatchBinary.encLit]
  rw [same]

private theorem row_append (l r : Clause Nat) :
    (encRow (l ++ r)).length = (encRow l).length + (encRow r).length := by
  change (encList encLit (l ++ r)).length = _
  rw [encList_append,List.length_append]

private theorem four_rows (body : CNF Nat) (a b c d : Clause Nat) :
    (encCNF (body ++ [a,b,c,d])).length =
      (encCNF body).length + 2 * ((encRow a).length + (encRow b).length + (encRow c).length + (encRow d).length) + 4 := by
  change (encList encRow (body ++ [a,b,c,d])).length = _
  simp only [encList_append,encList_cons,encList_nil,List.length_append,length_frame,List.length_nil]
  have same : (encList encRow body).length = (encCNF body).length := rfl
  omega

theorem crossing_cost {f : CNF Nat} {v : Nat} {a b c d : Clause Nat}
    (rows : f.Perm (BoundedPivot.outsideRows (f,v) ++ [(v,true)::a,(v,true)::b,(v,false)::c,(v,false)::d]))
    (positive : BoundedPivot.phase (f,v) false = [a,b])
    (negative : BoundedPivot.phase (f,v) true = [c,d])
    (ac : (a++c).Nodup) (ad : (a++d).Nodup) (bc : (b++c).Nodup) (bd : (b++d).Nodup) :
    admissible (ofCNF f,v) = true ↔
      (encRow a).length + (encRow b).length + (encRow c).length + (encRow d).length ≤ 4 * pivotCost v := by
  have shape : BoundedPivot.output (f,v) = BoundedPivot.outsideRows (f,v) ++ [a++c,a++d,b++c,b++d] := by
    simp only [BoundedPivot.output,BoundedPivot.summary,positive,negative,CrossingProjection.resolve,
      List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.dedup_eq_self.mpr ac,List.dedup_eq_self.mpr ad,List.dedup_eq_self.mpr bc,List.dedup_eq_self.mpr bd]
  rw [admissible_ofCNF,shape,enc_perm rows,four_rows,four_rows]
  simp only [row_cons,row_append]
  omega

theorem four_disjoint_binary_tails_refused {f : CNF Nat} {v : Nat} {a b c d : Clause Nat}
    (rows : f.Perm (BoundedPivot.outsideRows (f,v) ++ [(v,true)::a,(v,true)::b,(v,false)::c,(v,false)::d]))
    (positive : BoundedPivot.phase (f,v) false = [a,b])
    (negative : BoundedPivot.phase (f,v) true = [c,d])
    (ac : (a++c).Nodup) (ad : (a++d).Nodup) (bc : (b++c).Nodup) (bd : (b++d).Nodup)
    (costA : (encRow a).length = 2 * pivotCost v) (costB : (encRow b).length = 2 * pivotCost v)
    (costC : (encRow c).length = 2 * pivotCost v) (costD : (encRow d).length = 2 * pivotCost v) :
    admissible (ofCNF f,v) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have budget := (crossing_cost rows positive negative ac ad bc bd).mp ok
  have nonzero : 0 < pivotCost v := by simp [pivotCost]
  omega

end CanonicalResidual.PhaseJoin.Neighbourhood.Budget

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Budget.crossing_cost
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Budget.four_disjoint_binary_tails_refused
