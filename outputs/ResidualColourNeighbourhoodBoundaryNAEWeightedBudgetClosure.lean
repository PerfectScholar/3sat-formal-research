import ResidualColourNeighbourhoodBoundaryNAEWeightedMassClosure
import ResidualColourNeighbourhoodBoundaryNAEWeightedBudgetRelation

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.BudgetClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Opposed (positions)
open MassClosure (RuleSpec)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def rawAt (f : WeightedFormula) (v : Nat) (t : Int) : Option WeightedFormula :=
  (BudgetRelation.rawAt f v t).orElse fun _=>Relations.rawAt f v

theorem raw_choice (f out : WeightedFormula) (v : Nat) (t : Int) (hit : rawAt f v t=some out) :
    BudgetRelation.rawAt f v t=some out ∨ Relations.rawAt f v=some out := by
  cases h : BudgetRelation.rawAt f v t with
  | none => exact .inr (by simpa [rawAt,h] using hit)
  | some c => exact .inl (by simpa [rawAt,h] using hit)

theorem raw_spec (v : Nat) : RuleSpec (fun t f=>rawAt f v t) := by
  constructor
  · intro t f out g hit
    rcases raw_choice f out v t hit with h | h
    · exact BudgetRelation.raw_exact f out v t g h
    · exact Relations.raw_exact f out v g h t
  · intro t f out _ hit
    rcases raw_choice f out v t hit with h | h
    · exact BudgetRelation.raw_positions f out v t h
    · exact Relations.raw_positions_strict f out v h
  · intro t f out _ hit
    rcases raw_choice f out v t hit with h | h
    · exact BudgetRelation.raw_length f out v t h
    · exact Relations.raw_length f out v h
  · intro t f out g hit q qm
    let K := SharedMeasure.mass f
    have bound := SharedMeasure.row_le_mass f (fun r rm=>(g r rm).2.2)
    rcases raw_choice f out v t hit with h | h
    · exact (BudgetRelation.raw_weight f out v t g h K bound q qm).1
    · exact (Relations.raw_weight f out v g h K bound q qm).1
  · intro t f out g hit
    rcases raw_choice f out v t hit with h | h
    · exact BudgetRelation.raw_mass f out v t g h
    · exact SharedMeasure.relations_mass f out v g h
  · intro t f out g hit x xm
    by_contra no
    rcases raw_choice f out v t hit with h | h
    · exact BudgetRelation.raw_names f out v x t g h no xm
    · exact Relations.raw_names f out v x g h no xm

def next (t : Int) (f : WeightedFormula) : Option WeightedFormula :=
  (names f).findSome? (fun v=>rawAt f v t)

theorem next_some (t : Int) (f out : WeightedFormula) (hit : next t f=some out) :
    ∃ v∈names f,rawAt f v t=some out := List.exists_of_findSome?_eq_some hit

theorem next_spec : RuleSpec next := by
  constructor
  · intro t f out g hit
    obtain ⟨v,_,h⟩ := next_some t f out hit
    exact (raw_spec v).preservesAnswer t f out g h
  · intro t f out g hit
    obtain ⟨v,_,h⟩ := next_some t f out hit
    exact (raw_spec v).strict t f out g h
  · intro t f out g hit
    obtain ⟨v,_,h⟩ := next_some t f out hit
    exact (raw_spec v).rows t f out g h
  · intro t f out g hit
    obtain ⟨v,_,h⟩ := next_some t f out hit
    exact (raw_spec v).weight t f out g h
  · intro t f out g hit
    obtain ⟨v,_,h⟩ := next_some t f out hit
    exact (raw_spec v).massBound t f out g h
  · intro t f out g hit
    obtain ⟨v,_,h⟩ := next_some t f out hit
    exact (raw_spec v).nameBound t f out g h

abbrev core (f : WeightedFormula) (t : Int) : WeightedFormula := MassClosure.core next f t

theorem core_fixed (f : WeightedFormula) (t : Int) : next t (core f t)=none :=
  MassClosure.core_fixed next_spec f t

theorem core_exact (f : WeightedFormula) (t : Int) (ok : valid f=true) :
    FeasibleAt (core f t) t↔FeasibleAt f t := MassClosure.core_exact next_spec f t ok

def solveBudget (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  if valid f then (Sharing.solveCompacted k (core f t) t).orElse fun _=>Relations.solveRelations k f t
  else none

theorem solve_budget_exact (k : Nat) (f : WeightedFormula) (t : Int) (b : Bool)
    (hit : solveBudget k f t=some b) : b=true↔FeasibleAt f t := by
  by_cases ok : valid f=true
  · cases h : Sharing.solveCompacted k (core f t) t with
    | none => exact Relations.solve_relations_exact k _ _ _ (by simpa [solveBudget,ok,h] using hit)
    | some c =>
      have answer : Sharing.solveCompacted k (core f t) t=some b := by simpa [solveBudget,ok,h] using hit
      exact (Sharing.solve_compacted_exact k _ _ _ answer).trans (core_exact f t ok)
  · simp [solveBudget,ok] at hit

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W
private abbrev O := encOption Ws
private abbrev X := encPair Ws I

theorem raw_at_poly : ComputableInPolyTime (fun p : (WeightedFormula×Int)×Nat=>rawAt p.1.1 p.2 p.1.2)
    (encPair X N) O := by
  let Y := encPair X N
  let f := (fst X N).fst'
  let t := (fst X N).snd'
  let v := snd X N
  let framed := f.prod v
  let first := BudgetRelation.raw_at_poly.comp (framed.prod t)
  let second := Relations.raw_at_poly.comp framed
  refine (optionElimWithInput (body:=fun (_ : (WeightedFormula×Int)×Nat) out=>some out)
    first second ((optionSome Ws).comp (snd Y Ws))).of_enc_eq ?_
  intro p
  cases h : BudgetRelation.rawAt p.1.1 p.2 p.1.2 <;> simp [rawAt,h]

theorem next_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>next p.2 p.1) X O :=
  findSome_poly (names_poly.comp (fst Ws I)) raw_at_poly

theorem core_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>core p.1 p.2) X Ws :=
  MassClosure.core_poly next_spec next_poly

theorem solve_budget_poly (k : Nat) : ComputableInPolyTime
    (fun p : WeightedFormula×Int=>solveBudget k p.1 p.2) X (encOption B) := by
  let first := (Sharing.solve_compacted_poly k).comp (core_poly.prod (snd Ws I))
  let both := optionElimWithInput (body:=fun (_ : WeightedFormula×Int) b=>some b)
    first (Relations.solve_relations_poly k) ((optionSome B).comp (snd X B))
  refine ((valid_poly.comp (fst Ws I)).ite both (const none)).of_enc_eq ?_
  intro p
  cases h : Sharing.solveCompacted k (core p.1 p.2) p.2 <;> simp [solveBudget,Function.comp_apply,h]

#print axioms next_spec
#print axioms core_fixed
#print axioms core_exact
#print axioms core_poly
#print axioms solve_budget_exact
#print axioms solve_budget_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.BudgetClosure
