import ResidualColourNeighbourhoodBoundaryNAEWeightedTriangleRelation

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.TriangleClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open MassClosure (Rule RuleSpec)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def join (first second : Rule) : Rule := fun t f=>(first t f).orElse fun _=>second t f

theorem join_choice (first second : Rule) (t : Int) (f out : WeightedFormula)
    (hit : join first second t f=some out) :
    first t f=some out ∨ second t f=some out := by
  cases h : first t f with
  | none => exact .inr (by simpa [join,h] using hit)
  | some c => exact .inl (by simpa [join,h] using hit)

theorem join_spec {first second : Rule} (a : RuleSpec first) (b : RuleSpec second) : RuleSpec (join first second) := by
  constructor
  · intro t f out g hit
    rcases join_choice first second t f out hit with h | h
    · exact a.preservesAnswer t f out g h
    · exact b.preservesAnswer t f out g h
  · intro t f out g hit
    rcases join_choice first second t f out hit with h | h
    · exact a.strict t f out g h
    · exact b.strict t f out g h
  · intro t f out g hit
    rcases join_choice first second t f out hit with h | h
    · exact a.rows t f out g h
    · exact b.rows t f out g h
  · intro t f out g hit
    rcases join_choice first second t f out hit with h | h
    · exact a.weight t f out g h
    · exact b.weight t f out g h
  · intro t f out g hit
    rcases join_choice first second t f out hit with h | h
    · exact a.massBound t f out g h
    · exact b.massBound t f out g h
  · intro t f out g hit
    rcases join_choice first second t f out hit with h | h
    · exact a.nameBound t f out g h
    · exact b.nameBound t f out g h

def next : Rule := join TriangleRelation.next BudgetClosure.next

theorem next_spec : RuleSpec next := join_spec TriangleRelation.next_spec BudgetClosure.next_spec

abbrev core (f : WeightedFormula) (t : Int) : WeightedFormula := MassClosure.core next f t

theorem core_fixed (f : WeightedFormula) (t : Int) : next t (core f t)=none :=
  MassClosure.core_fixed next_spec f t

theorem core_exact (f : WeightedFormula) (t : Int) (ok : valid f=true) :
    FeasibleAt (core f t) t↔FeasibleAt f t := MassClosure.core_exact next_spec f t ok

def finish (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  if 2*t<TriangleLower.scaledLower f then some false else Sharing.solveCompacted k f t

theorem finish_exact (k : Nat) (f : WeightedFormula) (t : Int) (g : Good f) (b : Bool)
    (hit : finish k f t=some b) : b=true↔FeasibleAt f t := by
  by_cases h : 2*t<TriangleLower.scaledLower f
  · have bf : b=false := by simpa [finish,h] using hit.symm
    subst b
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨a,paid⟩
    have lower := TriangleLower.scaled_lower f a g
    omega
  · exact Sharing.solve_compacted_exact k _ _ _ (by simpa [finish,h] using hit)

def solveTriangle (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  if valid f then (finish k (core f t) t).orElse fun _=>BudgetClosure.solveBudget k f t else none

theorem solve_triangle_exact (k : Nat) (f : WeightedFormula) (t : Int) (b : Bool)
    (hit : solveTriangle k f t=some b) : b=true↔FeasibleAt f t := by
  by_cases ok : valid f=true
  · cases h : finish k (core f t) t with
    | none => exact BudgetClosure.solve_budget_exact k _ _ _ (by simpa [solveTriangle,ok,h] using hit)
    | some c =>
      have answer : finish k (core f t) t=some b := by simpa [solveTriangle,ok,h] using hit
      have good := MassClosure.rounds_good next_spec f t (Opposed.positions f)
      exact (finish_exact k _ _ good _ answer).trans (core_exact f t ok)
  · simp [solveTriangle,ok] at hit

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W
private abbrev X := encPair Ws I
private abbrev O := encOption Ws

theorem join_poly {first second : Rule}
    (a : ComputableInPolyTime (fun p : WeightedFormula×Int=>first p.2 p.1) X O)
    (b : ComputableInPolyTime (fun p : WeightedFormula×Int=>second p.2 p.1) X O) :
    ComputableInPolyTime (fun p : WeightedFormula×Int=>join first second p.2 p.1) X O := by
  refine (optionElimWithInput (body:=fun (_ : WeightedFormula×Int) out=>some out)
    a b ((optionSome Ws).comp (snd X Ws))).of_enc_eq ?_
  intro p
  cases h : first p.2 p.1 <;> simp [join,h]

theorem next_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>next p.2 p.1) X O :=
  join_poly TriangleRelation.next_poly BudgetClosure.next_poly

theorem core_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>core p.1 p.2) X Ws :=
  MassClosure.core_poly next_spec next_poly

theorem finish_poly (k : Nat) :
    ComputableInPolyTime (fun p : WeightedFormula×Int=>finish k p.1 p.2) X (encOption B) :=
  (intBin_lt' (intBin_mul' (const 2) (snd Ws I)) (TriangleLower.scaled_lower_poly.comp (fst Ws I))).ite_decide
    (const (some false)) (Sharing.solve_compacted_poly k)

theorem solve_triangle_poly (k : Nat) : ComputableInPolyTime
    (fun p : WeightedFormula×Int=>solveTriangle k p.1 p.2) X (encOption B) := by
  let first := (finish_poly k).comp (core_poly.prod (snd Ws I))
  let both := optionElimWithInput (body:=fun (_ : WeightedFormula×Int) b=>some b)
    first (BudgetClosure.solve_budget_poly k) ((optionSome B).comp (snd X B))
  refine ((valid_poly.comp (fst Ws I)).ite both (const none)).of_enc_eq ?_
  intro p
  cases h : finish k (core p.1 p.2) p.2 <;> simp [solveTriangle,Function.comp_apply,h]

#print axioms join_spec
#print axioms core_fixed
#print axioms core_exact
#print axioms core_poly
#print axioms solve_triangle_exact
#print axioms solve_triangle_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.TriangleClosure
