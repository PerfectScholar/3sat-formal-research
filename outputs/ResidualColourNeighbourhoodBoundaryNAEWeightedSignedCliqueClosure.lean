import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedCliqueBatch
import ResidualColourNeighbourhoodBoundaryNAEWeightedParityEventClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedCliqueClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open MassClosure (Rule RuleSpec)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def next : Rule := TriangleClosure.join SignedCliqueBatch.next TriangleClosure.next

theorem next_spec : RuleSpec next := TriangleClosure.join_spec SignedCliqueBatch.next_spec TriangleClosure.next_spec

abbrev core (f : WeightedFormula) (t : Int) : WeightedFormula := MassClosure.core next f t

theorem core_fixed (f : WeightedFormula) (t : Int) : next t (core f t)=none :=
  MassClosure.core_fixed next_spec f t

theorem fixed_has_no_forced_pins (f : WeightedFormula) (t : Int) :
    SignedCliqueAccount.pins (core f t) t=[] := by
  have fixed := core_fixed f t
  cases h : SignedCliqueBatch.next t (core f t) with
  | none => exact (SignedCliqueBatch.next_none_iff _ _).mp h
  | some out => simp [next,TriangleClosure.join,h] at fixed

theorem core_exact (f : WeightedFormula) (t : Int) (ok : valid f=true) :
    FeasibleAt (core f t) t↔FeasibleAt f t := MassClosure.core_exact next_spec f t ok

def finish (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  if 2*t<SignedCliqueAccount.scaledLower f then some false else Sharing.solveCompacted k f t

theorem finish_exact (k : Nat) (f : WeightedFormula) (t : Int) (g : Good f) (b : Bool)
    (hit : finish k f t=some b) : b=true↔FeasibleAt f t := by
  by_cases h : 2*t<SignedCliqueAccount.scaledLower f
  · have bf : b=false := by simpa [finish,h] using hit.symm
    subst b
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨a,paid⟩
    have lower := SignedCliqueAccount.lower_bound f a g
    omega
  · exact Sharing.solve_compacted_exact k _ _ _ (by simpa [finish,h] using hit)

def solveClique (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  if valid f then
    if 2*t<SignedCliqueAccount.scaledLower (MassClosure.start f) then some false
    else (finish k (core f t) t).orElse fun _=>ParityEventClosure.solveClosed k f t
  else none

theorem solve_clique_exact (k : Nat) (f : WeightedFormula) (t : Int) (b : Bool)
    (hit : solveClique k f t=some b) : b=true↔FeasibleAt f t := by
  by_cases ok : valid f=true
  · by_cases early : 2*t<SignedCliqueAccount.scaledLower (MassClosure.start f)
    · have bf : b=false := by simpa [solveClique,ok,early] using hit.symm
      subst b
      simp only [Bool.false_eq_true,false_iff]
      intro feasible
      have eq : FeasibleAt (MassClosure.start f) t↔FeasibleAt f t := by
        simpa only [MassClosure.start,ok,ite_true] using MassClosure.normalize_exact f t
      obtain ⟨a,paid⟩ := eq.mpr feasible
      have lower := SignedCliqueAccount.lower_bound (MassClosure.start f) a (MassClosure.start_good f)
      omega
    · cases h : finish k (core f t) t with
      | none => exact ParityEventClosure.solve_closed_exact k _ _ _ (by simpa [solveClique,ok,early,h] using hit)
      | some c =>
        have answer : finish k (core f t) t=some b := by simpa [solveClique,ok,early,h] using hit
        have good := MassClosure.rounds_good next_spec f t (Opposed.positions f)
        exact (finish_exact k _ _ good _ answer).trans (core_exact f t ok)
  · simp [solveClique,ok] at hit

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W
private abbrev X := encPair Ws I
private abbrev O := encOption Ws

theorem next_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>next p.2 p.1) X O :=
  TriangleClosure.join_poly SignedCliqueBatch.next_poly TriangleClosure.next_poly

theorem core_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>core p.1 p.2) X Ws :=
  MassClosure.core_poly next_spec next_poly

theorem finish_poly (k : Nat) :
    ComputableInPolyTime (fun p : WeightedFormula×Int=>finish k p.1 p.2) X (encOption B) :=
  (intBin_lt' (intBin_mul' (const 2) (snd Ws I)) (SignedCliqueAccount.lower_poly.comp (fst Ws I))).ite_decide
    (const (some false)) (Sharing.solve_compacted_poly k)

theorem solve_clique_poly (k : Nat) : ComputableInPolyTime
    (fun p : WeightedFormula×Int=>solveClique k p.1 p.2) X (encOption B) := by
  let first := (finish_poly k).comp (core_poly.prod (snd Ws I))
  let both := optionElimWithInput (body:=fun (_ : WeightedFormula×Int) b=>some b)
    first (ParityEventClosure.solve_closed_poly k) ((optionSome B).comp (snd X B))
  let early := intBin_lt' (intBin_mul' (const 2) (snd Ws I))
    (SignedCliqueAccount.lower_poly.comp (MassClosure.start_poly.comp (fst Ws I)))
  refine ((valid_poly.comp (fst Ws I)).ite (early.ite_decide (const (some false)) both)
    (const none)).of_enc_eq ?_
  intro p
  cases h : finish k (core p.1 p.2) p.2 <;> simp [solveClique,Function.comp_apply,h]

#print axioms core_fixed
#print axioms fixed_has_no_forced_pins
#print axioms core_exact
#print axioms core_poly
#print axioms solve_clique_exact
#print axioms solve_clique_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedCliqueClosure

