import ResidualCNFParityEliminationIsolatedTrianglesSettledNative

/-! Exact one-step frequency transfer when the two-by-one projection keeps width three. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

open Cslib.Logic.PL Cslib.Complexity
open BoundedPivot (outsideRows phase output)

private theorem twoByOne_rows {f : CNF Nat} {v : Nat} {a b c : Clause Nat}
    (positive : phase (f,v) false = [a,b]) (negative : phase (f,v) true = [c])
    (ac : (a++c).Nodup) (bc : (b++c).Nodup) :
    output (f,v) = outsideRows (f,v) ++ [a++c,b++c] := by
  simp only [BoundedPivot.output,BoundedPivot.summary,positive,negative,CrossingProjection.resolve,
    List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.dedup_eq_self.mpr ac,List.dedup_eq_self.mpr bc]

theorem twoByOne_weight {f : CNF Nat} {v : Nat} {a b c : Clause Nat}
    (rows : f.Perm (outsideRows (f,v) ++ [(v,true)::a,(v,true)::b,(v,false)::c]))
    (positive : phase (f,v) false = [a,b]) (negative : phase (f,v) true = [c])
    (ac : (a++c).Nodup) (bc : (b++c).Nodup) (weight : Literal Nat → Nat) :
    ((output (f,v)).flatten.map weight).sum + (2 * weight (v,true) + weight (v,false)) =
      (f.flatten.map weight).sum + (c.map weight).sum := by
  have before := (rows.flatten.map weight).sum_nat
  rw [before,twoByOne_rows positive negative ac bc]
  simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

theorem twoByOne_occurrences {f : CNF Nat} {v w : Nat} {a b c : Clause Nat}
    (rows : f.Perm (outsideRows (f,v) ++ [(v,true)::a,(v,true)::b,(v,false)::c]))
    (positive : phase (f,v) false = [a,b]) (negative : phase (f,v) true = [c])
    (ac : (a++c).Nodup) (bc : (b++c).Nodup) (other : v ≠ w) :
    (output (f,v)).vars.count w = f.vars.count w + (c.map Prod.fst).count w := by
  let indicator := fun l : Literal Nat => if l.1 = w then 1 else 0
  have count (lits : List (Literal Nat)) : (lits.map indicator).sum = (lits.map Prod.fst).count w := by
    induction lits with
    | nil => rfl
    | cons l ls ih =>
      by_cases matchName : l.1 = w <;> simp [indicator,matchName,ih,Nat.add_comm]
  have names (h : CNF Nat) : h.vars = h.flatten.map Prod.fst := by simp only [CNF.vars,List.map_flatten]
  have change := twoByOne_weight rows positive negative ac bc indicator
  rw [count,count,count] at change
  simpa only [indicator,other,↓reduceIte,Nat.mul_zero,Nat.zero_add,Nat.add_zero,← names] using change

theorem twoByOne_resplit_length {f : CNF Nat} {v : Nat} {a b c : Clause Nat}
    (rows : f.Perm (outsideRows (f,v) ++ [(v,true)::a,(v,true)::b,(v,false)::c]))
    (positive : phase (f,v) false = [a,b]) (negative : phase (f,v) true = [c])
    (ac : (a++c).Nodup) (bc : (b++c).Nodup) (width : ∀ r ∈ output (f,v), r.length ≤ 3) :
    (toThreeSATThree (output (f,v))).length + 4 = f.length + f.vars.length + c.length := by
  have before := rows.length_eq
  have after := congrArg List.length (twoByOne_rows positive negative ac bc)
  simp only [List.length_append,List.length_cons,List.length_nil] at before after
  have varsLength (g : CNF Nat) : g.vars.length = g.flatten.length := by
    have names : g.vars = g.flatten.map Prod.fst := by simp only [CNF.vars,List.map_flatten]
    rw [names,List.length_map]
  have ones (l : List (Literal Nat)) : (l.map fun _ => (1 : Nat)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [Nat.add_comm]
  have letters : (output (f,v)).vars.length + 3 = f.vars.length + c.length := by
    have weight := twoByOne_weight rows positive negative ac bc (fun _ => 1)
    rw [ones,ones,ones,← varsLength (output (f,v)),← varsLength f] at weight
    exact weight
  rw [length_toThreeSATThree _ width]
  omega

theorem twoByOne_preserves_cap_iff {f : CNF Nat} {v : Nat} {a b c : Clause Nat}
    (rows : f.Perm (outsideRows (f,v) ++ [(v,true)::a,(v,true)::b,(v,false)::c]))
    (positive : phase (f,v) false = [a,b]) (negative : phase (f,v) true = [c])
    (ac : (a++c).Nodup) (bc : (b++c).Nodup) (cap : ∀ w, f.vars.count w ≤ 3) :
    (∀ w, (output (f,v)).vars.count w ≤ 3) ↔
      ∀ w ∈ c.map Prod.fst, w ≠ v → f.vars.count w + (c.map Prod.fst).count w ≤ 3 := by
  constructor
  · intro capped w _ different
    rw [← twoByOne_occurrences rows positive negative ac bc different.symm]
    exact capped w
  · intro localCap w
    by_cases same : w = v
    · subst w
      rw [List.count_eq_zero.mpr (BoundedPivot.output_notMem (f,v))]
      decide
    · rw [twoByOne_occurrences rows positive negative ac bc (fun equal => same equal.symm)]
      by_cases used : w ∈ c.map Prod.fst
      · exact localCap w used same
      · simpa only [List.count_eq_zero.mpr used,Nat.add_zero] using cap w

def alternatingFixture : CNF Nat :=
  [[(3,false),(5,false)],[(1,true),(2,false),(5,true)],[(1,true),(2,true),(4,true)],
   [(1,false),(2,false),(4,false)],[(2,true),(3,false)],[(1,true),(3,true),(5,true)]]

theorem alternatingFixture_above_cap : alternatingFixture.vars.count 1 = 4 := by decide

theorem alternatingFixture_one_pass : (resolveTwoReads alternatingFixture).length = 3 ∧
    [] ∉ resolveTwoReads alternatingFixture := by decide

theorem alternatingFixture_closed : settleSource alternatingFixture = [] := by decide

theorem alternatingFixture_raw_answer : solveRawSettled (materialize (encode alternatingFixture)) = some true := by
  rw [solveRawSettled_reached _ (by decide)]
  decide

def capEscape : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(3,false),(4,false),(5,false)],
   [(0,true),(3,true)],[(3,true),(1,true)],[(1,true),(4,true)],
   [(4,true),(2,true)],[(2,true),(5,true)],[(5,true),(0,true)]]

def groupNeighbor (v : Nat) : Nat := 3 * (v / 3) + (v+1) % 3

theorem capEscape_fixed : settleSource capEscape = capEscape := by decide

theorem capEscape_counts (v : Nat) (used : v ∈ capEscape.vars) : capEscape.vars.count v = 3 := by
  have inside := (show ∀ u ∈ capEscape.vars, u < 6 by decide) v used
  interval_cases v <;> decide

theorem capEscape_every_pivot (v : Nat) (used : v ∈ capEscape.vars) :
    BoundedPivot.admissible (capEscape,v) = true ∧
    (output (capEscape,v)).length + 1 = capEscape.length ∧
    (∀ row ∈ output (capEscape,v), row.length ≤ 3) ∧
    groupNeighbor v ≠ v ∧ capEscape.vars.count (groupNeighbor v) = 3 ∧
    (output (capEscape,v)).vars.count (groupNeighbor v) = 4 := by
  have inside := (show ∀ u ∈ capEscape.vars, u < 6 by decide) v used
  interval_cases v <;> decide

theorem capEscape_sat : capEscape.Satisfiable :=
  ⟨fun v => v ≠ 0 && v ≠ 4,by decide⟩

theorem capEscape_resplit_size (v : Nat) (used : v ∈ capEscape.vars) :
    (toThreeSATThree (output (capEscape,v))).length = 24 ∧
    (toThreeSATThree (output (capEscape,v))).vars.length = 51 := by
  have inside := (show ∀ u ∈ capEscape.vars, u < 6 by decide) v used
  have width := (capEscape_every_pivot v used).2.2.1
  rw [length_toThreeSATThree _ width,length_vars_toThreeSATThree _ width]
  interval_cases v <;> decide

end CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.twoByOne_occurrences
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.twoByOne_resplit_length
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.twoByOne_preserves_cap_iff
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.alternatingFixture_raw_answer
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.capEscape_every_pivot
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.capEscape_fixed
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.capEscape_sat
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.capEscape_resplit_size
