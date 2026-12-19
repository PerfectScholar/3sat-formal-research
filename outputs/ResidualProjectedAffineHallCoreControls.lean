import ResidualProjectedAffineHallCoreNative
import ResidualProjectedAffineHallConsequence
import ResidualProjectedScopeAffineFeedbackNative

namespace CanonicalResidual.CNFPinHall.AffineHallCore

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.CNFPinHall.CofactorKeys

private abbrev C := encCNF
private abbrev Ns := encList encNat
private abbrev I := encPair C C
private abbrev O := encOption encBool

def compact (p : CNF Nat × CNF Nat) : CNF Nat :=
  (extract (p.1,p.2.flatMap names)).getD p.1 ++ p.2

theorem compact_exact (p : CNF Nat × CNF Nat) : (compact p).Satisfiable ↔ (p.1 ++ p.2).Satisfiable := by
  cases entry : extract (p.1,p.2.flatMap names) with
  | none => simp [compact,entry]
  | some r =>
    have equivalent : (r ++ p.2).Satisfiable ↔ (p.1 ++ p.2).Satisfiable :=
      extract_context_exact entry (fun c hc v hv => List.mem_flatMap.mpr ⟨c,hc,hv⟩)
    simpa [compact,entry] using equivalent

theorem compact_poly : ComputableInPolyTime compact I C := by
  let boundary := collect_poly.comp (snd C C)
  let find := extract_poly.comp ((fst C C).prod boundary)
  exact listAppend' (optionGetDWithInput find (fst C C)) (snd C C)

def solve (p : CNF Nat × CNF Nat) : Option Bool := ScopePeel.AffineFeedback.raw (compact p)

theorem solve_exact {p : CNF Nat × CNF Nat} {b : Bool} (found : solve p = some b) :
    b = true ↔ (p.1 ++ p.2).Satisfiable :=
  (ScopePeel.AffineFeedback.raw_exact found).trans (compact_exact p)

theorem solve_poly : ComputableInPolyTime solve I O := ScopePeel.AffineFeedback.raw_poly.comp compact_poly

#print axioms compact_exact
#print axioms solve_exact
#print axioms solve_poly

namespace Controls

/-- Two ternary rows overlap on one name, as in a clause tree. -/
def tree : CNF Nat := [[(0,true),(1,true),(2,true)],[(2,false),(3,true),(4,false)]]

/-- This incidence graph contains a cycle, and its two rows have only three different names. -/
def cycleWithSlack : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

def parityCore : CNF Nat := [[(0,true),(1,true)],[(0,false),(1,false)]]

def cycleWithTightCore : CNF Nat := parityCore ++ [[(1,false),(2,true),(3,false)]]

theorem tight_parity : Implies cycleWithTightCore ⟨[0,1],true⟩ := by
  intro a model
  have pair := (Bool.and_eq_true_iff.mp (CNF.eval_append a parityCore _ ▸ model)).1
  cases h0 : a 0 <;> cases h1 : a 1 <;>
    simp_all [parityCore,CNF.eval_cons,Clause.eval_cons,Literal.eval,AffineEquation.Holds,
      Bool.add_eq_xor,Bool.zero_eq_false]

private def readings :=
  (marked tree,marked cycleWithSlack,marked cycleWithTightCore,
   (extract (tree,[])).map List.length,(extract (cycleWithSlack,[0])).map List.length,
   (extract (cycleWithTightCore,[3])).map List.length,(extract (cycleWithTightCore,[2,3])).map List.length)

#guard readings == ([],[],[0,1],some 0,some 0,some 2,none)
#eval readings

private def positive : CNF Nat := [[(3,true)]]
private def contradiction : CNF Nat := [[(0,true)],[(1,true)]]

private def solved :=
  ((compact (cycleWithTightCore,positive)).length,solve (cycleWithTightCore,positive),
    (compact (cycleWithTightCore,contradiction)).length,solve (cycleWithTightCore,contradiction))

#guard solved == (3,some true,4,some false)
#eval solved

#print axioms tight_parity

end Controls

end CanonicalResidual.CNFPinHall.AffineHallCore
