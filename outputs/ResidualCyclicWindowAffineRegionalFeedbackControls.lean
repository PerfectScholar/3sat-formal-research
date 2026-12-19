import ResidualCyclicWindowAffineRegionalFeedbackRounds

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.RegionalFeedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)

def tie (x y : Nat) : CNF Nat :=
  [[(x,false),(y,true)],[(x,true),(y,false)]]

/-- A pins the first bit of B. B then forces equality of its two other
ports. Together the two ordinary clauses force the first bit of C. -/
def chain (seed clash : Bool) : State :=
  ([⟨[0,1,2],false⟩,⟨[3,4,5],false⟩,⟨[6,7,8],false⟩],
    tie 2 3 ++ [[(4,false),(6,true)],[(5,true),(6,true)]] ++
    tie 7 9 ++ tie 8 10 ++ (if seed then [[(0,false)],[(1,false)]] else []) ++
    (if clash then tie 9 10 else []))

def sampleAssignment (v : Nat) : Bool :=
  v == 6 || v == 7 || v == 9

theorem chain_sat (seed : Bool) : AffineClauseVolume.Satisfiable (chain seed false) := by
  refine ⟨sampleAssignment,?_,?_⟩
  · intro e h
    simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
  · cases seed <;> rfl

theorem clashing_chain_unsat : ¬ AffineClauseVolume.Satisfiable (chain true true) := by
  rintro ⟨a,aff,binary⟩
  have row (c : Clause Nat) (listed : c ∈ (chain true true).2) :
      c.eval a = true := (CNF.eval_eq_true_iff ..).mp binary c listed
  have pin (v : Nat) (listed : [(v,false)] ∈ (chain true true).2) : a v = false := by
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using row _ listed
  have pair (x y : Nat) (left : [(x,false),(y,true)] ∈ (chain true true).2)
      (right : [(x,true),(y,false)] ∈ (chain true true).2) : a x = a y := by
    cases hx : a x <;> cases hy : a y
    · rfl
    · exfalso
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,hx,hy] using row _ right
    · exfalso
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,hx,hy] using row _ left
    · rfl
  have e₁ := aff ⟨[0,1,2],false⟩ (by decide)
  have a2 : a 2 = false := by
    simpa [AffineEquation.Holds,pin 0 (by decide),pin 1 (by decide),
      Bool.zero_eq_false,Bool.add_eq_xor] using e₁
  have a3 : a 3 = false := (pair 2 3 (by decide) (by decide)).symm.trans a2
  have e₂ := aff ⟨[3,4,5],false⟩ (by decide)
  have eq45 : a 4 = a 5 := by
    cases h₄ : a 4 <;> cases h₅ : a 5 <;>
      simp_all [AffineEquation.Holds,Bool.zero_eq_false,Bool.add_eq_xor]
  have a6 : a 6 = true := by
    have u := row [(4,false),(6,true)] (by decide)
    have v := row [(5,true),(6,true)] (by decide)
    cases h₅ : a 5 <;>
      simp_all [Clause.eval_cons,Clause.eval_nil,Literal.eval]
  have eq78 := (pair 7 9 (by decide) (by decide)).trans
    ((pair 9 10 (by decide) (by decide)).trans (pair 8 10 (by decide) (by decide)).symm)
  have e₃ := aff ⟨[6,7,8],false⟩ (by decide)
  simp [AffineEquation.Holds,a6,eq78,Bool.zero_eq_false,Bool.add_eq_xor] at e₃

#print axioms chain_sat
#print axioms clashing_chain_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.RegionalFeedback.Controls
