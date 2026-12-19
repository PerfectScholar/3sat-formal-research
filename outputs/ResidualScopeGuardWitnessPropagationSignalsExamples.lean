import ResidualScopeGuardWitnessPropagationSignals
import ResidualScopeGuardWitnessPropagationEnvelopeExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Signals.Examples

open Cslib.Logic.PL Cslib.Complexity

def gapProjected (b : Bool) : CNF Nat :=
  [[(3,true),(2,true)],[(3,false),((2 : Nat),!b)],[(3,true),((2 : Nat),b)],[(3,false),(2,false)]]

theorem gap_recovered (b : Bool) :
    compile (Envelope.Examples.gap b,[0,1]) = some (Envelope.Examples.gapBoard b) ∧
    project (Envelope.Examples.gapBoard b) = some (gapProjected b) ∧ TwoSAT.solve (gapProjected b) = b := by
  cases b <;> decide +kernel

def independent : CNF Nat := [[(2,true),(0,false)],[(3,true),(1,false)],[(0,true),(1,true)],[(2,false),(3,false)]]

def independentBoard : Board := independent.map (part [0,1])

theorem independent_scopes_share_trials :
    compile (independent,[0,1]) = some independentBoard ∧
    (catalog independentBoard).2.all (fun t => !(certified t 0 && certified t 1)) = true ∧
    project independentBoard = some [[(2,true),(3,true)],[(2,false),(3,false)]] := by
  decide +kernel

def twoGuards : CNF Nat := [[(2,true),(0,false)],[(3,true),(0,false)],[(0,true)]]

def twoGuardBoard : Board := twoGuards.map (part [0])

def flipAt (x v : Nat) : Bool := v != x

theorem two_guards_decline : compile (twoGuards,[0]) = some twoGuardBoard ∧ project twoGuardBoard = none := by
  decide +kernel

theorem needs_two_names (t : Term) :
    ¬ ∀ a : Nat → Bool, value t a = HornSAT.assignment (Envelope.liveRules twoGuardBoard a) 0 := by
  have base : HornSAT.assignment (Envelope.liveRules twoGuardBoard (fun _ => true)) 0 = false := by decide +kernel
  have left : HornSAT.assignment (Envelope.liveRules twoGuardBoard (flipAt 2)) 0 = true := by decide +kernel
  have right : HornSAT.assignment (Envelope.liveRules twoGuardBoard (flipAt 3)) 0 = true := by decide +kernel
  intro all
  have refute (x : Nat) (on : HornSAT.assignment (Envelope.liveRules twoGuardBoard (flipAt x)) 0 = true)
      (same : value t (fun _ => true) = value t (flipAt x)) : False := by
    exact Bool.false_ne_true ((all _ |>.trans base).symm.trans (same.trans ((all _).trans on)))
  obtain ⟨lit,d⟩ := t
  cases lit with
  | none => exact refute 2 left rfl
  | some l =>
    by_cases name : l.1 = 2
    · exact refute 3 right (by simp [value,Literal.eval,flipAt,name])
    · have unchanged : flipAt 2 l.1 = true := bne_iff_ne.mpr name
      exact refute 2 left (by simp [value,Literal.eval,unchanged])

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Signals.Examples
