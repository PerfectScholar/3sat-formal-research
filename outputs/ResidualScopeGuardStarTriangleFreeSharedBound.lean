import ResidualScopeGuardStarTriangleFreeSharedNative
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem classOf_zip_le {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3)
    (s : Site) (slot : s.2 < 3) (k : Nat) :
    ((f.zipIdx k).flatMap fun p => (slots p).filter (samePosition s)).length ≤
      f.vars.count (reads s).1 := by
  induction f generalizing k with
  | nil => simp [CNF.vars]
  | cons r f ih =>
    have tail := ih (fun q h => width q (by simp [h])) (k+1)
    have one : ((slots (r,k)).filter (samePosition s)).length ≤
        (r.map Prod.fst).count (reads s).1 := by
      have inside : s.2 < r.length := (width r (by simp)) ▸ slot
      have get := reads_get (p := (r,k)) (j := s.2) inside
      have two : ((slots (r,k)).filter (samePosition s)).length =
          if (reads ((r,k),s.2)).1 = (reads s).1 then 1 else 0 := by
        obtain ⟨q,j⟩ := s
        change j < 3 at slot
        have three : List.range 3 = [0,1,2] := by decide +kernel
        by_cases equal : (reads ((r,k),j)).1 = (reads (q,j)).1
        · rw [ite_eq_left equal]
          interval_cases j <;> simp [slots,three,samePosition,equal.symm]
        · interval_cases j <;> simp [slots,three,samePosition,beq_iff_eq,equal,Ne.symm equal]
      rw [two]
      split
      · rename_i sameRead
        have inRow := List.getElem_mem inside
        have mem : (reads s).1 ∈ r.map Prod.fst := by
          rw [get] at sameRead
          exact List.mem_map.mpr ⟨r[s.2],inRow,sameRead⟩
        exact Nat.succ_le_of_lt (List.count_pos_iff.mpr mem)
      · exact Nat.zero_le _
    simpa [CNF.vars,List.zipIdx_cons,List.flatMap_cons,List.length_append,List.count_append] using
      Nat.add_le_add one tail

theorem classOf_le_occurrences {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3)
    {s : Site} (used : s ∈ sites f) : (classOf f s).length ≤ f.vars.count (reads s).1 := by
  simpa [classOf,sites,List.filter_flatMap] using classOf_zip_le width s (site_mem.mp used).2 0

private theorem clause_occurrences {r : Clause Nat} (width : r.length = 3) (v : Nat) :
    (EUThreeSAT.clause r).vars.count v = 5*(r.map Prod.fst).count v := by
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp width
  rcases a with ⟨x,px⟩
  rcases b with ⟨y,py⟩
  rcases c with ⟨z,pz⟩
  simp [EUThreeSAT.clause,Clause.oneThreeEncoding,CNF.vars,List.count_cons,Std.Sat.Literal.negate]
  omega

private theorem encoded_occurrences {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) (v : Nat) :
    (CNF.vars (f.flatMap EUThreeSAT.clause)).count v = 5*f.vars.count v := by
  induction f with
  | nil => simp [CNF.vars]
  | cons r tail ih =>
    have headCount := clause_occurrences (width r (by simp)) v
    have tailCount := ih (fun q h => width q (by simp [h]))
    simp only [CNF.vars,List.flatMap_cons,List.flatten_cons,List.flatten_append,List.map_append,List.count_append] at headCount tailCount ⊢
    omega

def boundedSource (f : CNF Nat) : CNF Nat :=
  toEUThreeSAT (toPositiveOneInExactThreeSATThree f)

theorem boundedSource_shape (f : CNF Nat) : (boundedSource f).IsExactThreeDistinct := by
  have width := exactClauses_toPositiveOneInExactThreeSATThree f
  have pos := positive_toPositiveOneInExactThreeSATThree f
  have ready := PositiveOneInExactThreeSAT.syntaxCheck_iff _ |>.mpr
    ⟨width,pos⟩
  rw [boundedSource,toEUThreeSAT,ite_eq_left ready]
  intro r hr
  obtain ⟨c,hc,used⟩ := List.mem_flatMap.mp hr
  exact EUThreeSAT.exact_clause c (width _ hc) r used

theorem boundedSource_occurrences (f : CNF Nat) (v : Nat) :
    (boundedSource f).vars.count v ≤ 15 := by
  have width := exactClauses_toPositiveOneInExactThreeSATThree f
  have pos := positive_toPositiveOneInExactThreeSATThree f
  have ready := PositiveOneInExactThreeSAT.syntaxCheck_iff _ |>.mpr
    ⟨width,pos⟩
  rw [boundedSource,toEUThreeSAT,ite_eq_left ready,encoded_occurrences (fun r hr => (width r hr).1)]
  have small := count_vars_toPositiveOneInExactThreeSATThree_le f v
  omega

def compactThreeSAT (g : Padding.Gadget) (f : CNF Nat) : CNF Nat := compress g (boundedSource f)

theorem compactThreeSAT_poly (g : Padding.Gadget) :
    ComputableInPolyTime (compactThreeSAT g) encCNF encCNF :=
  (compress_poly g).comp (computableInPolyTime_toEUThreeSAT.comp computableInPolyTime_toPositiveOneInExactThreeSATThree)

theorem compactThreeSAT_shape (g : Padding.Gadget) (f : CNF Nat) :
    Padding.Shape (compactThreeSAT g f) := compress_shape (boundedSource_shape f)

theorem compactThreeSAT_exact (g : Padding.Gadget) (f : CNF Nat) :
    (compactThreeSAT g f).Satisfiable ↔ f ∈ ThreeSAT := by
  have width (r : Clause Nat) (hr : r ∈ boundedSource f) : r.length = 3 := (boundedSource_shape f r hr).1
  have mem : (boundedSource f).Satisfiable ↔ boundedSource f ∈ EUThreeSAT :=
    ⟨fun h => ⟨boundedSource_shape f,h⟩,And.right⟩
  exact (sat_iff _ _ width).trans (mem.trans ((mem_EUThreeSAT_toEUThreeSAT_iff _).trans
    (mem_PositiveOneInExactThreeSAT_toPositiveOneInExactThreeSATThree_iff f)))

theorem compactThreeSAT_pad_bound (f : CNF Nat) :
    (palette (colour (boundedSource f)) (boundedSource f)).length ≤ 45 := by
  apply palette_length_le (bound := 15)
  intro s hs
  exact (classOf_le_occurrences (fun r hr => (boundedSource_shape f r hr).1) hs).trans
    (boundedSource_occurrences f (reads s).1)

theorem compactThreeSAT_rows_le (g : Padding.Gadget) (f : CNF Nat) :
    (compactThreeSAT g f).length ≤ 4*(boundedSource f).length + 45*g.formula.length := by
  rw [compactThreeSAT,compress,encode_rows]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (compactThreeSAT_pad_bound f)) _

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads

