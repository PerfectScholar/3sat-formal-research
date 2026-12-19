import ResidualProjectedScopePeelNative
import ResidualCNFPinHallGuardProjectionImageControls

namespace CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel.Controls

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Examples

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

def twin (l r : Literal Nat) (v : Nat) : CNF Nat :=
  [[l,r,(v,true)],[l,r,(v,false)]]

theorem twin_eval (a : Nat → Bool) (l r : Literal Nat) (v : Nat) :
    (twin l r v).eval a = true ↔ (Clause.eval a [l,r]) = true := by
  have positive : Literal.eval a (v,true) = a v := by simp [Literal.eval]
  have negative : Literal.eval a (v,false) = !a v := by simp [Literal.eval]
  simp only [twin,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Bool.or_false,
    Bool.and_true,positive,negative]
  cases Literal.eval a l <;> cases Literal.eval a r <;> cases a v <;> decide

def edge (u v w : Nat) (equal : Bool) : CNF Nat :=
  twin (u,true) (v,!equal) w ++ twin (u,false) (v,equal) w

theorem edge_eval (a : Nat → Bool) (u v w : Nat) (equal : Bool) :
    (edge u v w equal).eval a = true ↔ (a u == a v) = equal := by
  unfold edge
  rw [CNF.eval_append,Bool.and_eq_true,twin_eval,twin_eval]
  cases equal <;> cases h : a u <;> cases k : a v <;>
    simp [Clause.eval_cons,Literal.eval,h,k]

def triangle (lastEqual : Bool) : CNF Nat :=
  edge 0 1 3 false ++ edge 1 2 4 false ++ edge 2 0 5 lastEqual

theorem cycle_sign_matters : (triangle true).Satisfiable ∧ ¬ (triangle false).Satisfiable := by
  constructor
  · refine ⟨fun v => v == 1,?_⟩
    rw [triangle,CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨(edge_eval _ _ _ _ _).mpr rfl,(edge_eval _ _ _ _ _).mpr rfl⟩,(edge_eval _ _ _ _ _).mpr rfl⟩
  · rintro ⟨a,model⟩
    rw [triangle,CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true] at model
    have x := (edge_eval ..).mp model.1.1
    have y := (edge_eval ..).mp model.1.2
    have z := (edge_eval ..).mp model.2
    cases xa : a 0 <;> cases ya : a 1 <;> cases za : a 2 <;> simp_all

private def cycleReadout :=
  (Join.raw (triangle true),Join.raw (triangle false),
    allBinary (run (Join.fromCNF (triangle true))),allBinary (run (Join.fromCNF (triangle false))),
    raw (triangle true),raw (triangle false))

-- Full kernel normalization of these traces can be much larger than the explicit tables.
#guard cycleReadout == (none,none,true,true,some true,some false)
#eval cycleReadout

private def projectedReadout :=
  (runProjected (GuardProjectionImage.encodeImage oneSignFlip),
    runProjected (GuardProjectionImage.encodeImage allEight))

#guard projectedReadout == (some true,some false)
#eval projectedReadout

#print axioms twin_eval
#print axioms edge_eval
#print axioms cycle_sign_matters

end CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel.Controls
