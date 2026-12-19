import ResidualCyclicWindowRelativeBinarySemanticSectionNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SemanticSection.Control

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open SeparatorRank (candidates)

namespace Syntactic
export CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit (selected)
end Syntactic

set_option maxRecDepth 17000
set_option maxHeartbeats 4800000

def equality (u v : Nat) : CNF Nat :=
  [[(u,false),(v,true)],[(u,true),(v,false)]]

def frame (flipped : Bool) : CNF Nat :=
  equality 0 1 ++ equality 1 2 ++ [[(0,flipped),(2,true)],[(3,true),(4,true)]]

def exampleState (flipped : Bool) : State := ([⟨[0,1,2],false⟩],frame flipped)

def survivor : State := ([⟨[0,1,3,4],false⟩],frame false)

theorem periodic_satisfiable : Satisfiable (exampleState false) := by
  let a (v : Nat) := v == 3
  refine ⟨a,?_,?_⟩
  · simp [exampleState,AffineSystem.Holds,AffineEquation.Holds,a]
    decide +kernel
  · decide +kernel

theorem pinned_unsatisfiable : ¬ Satisfiable (exampleState true) := by
  rintro ⟨a,aff,ordinary⟩
  have row := aff ⟨[0,1,2],false⟩ (by simp [exampleState])
  change (([a 0,a 1,a 2] : List Bool).sum) = false at row
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    simp [exampleState,frame,equality,CNF.eval_cons,Clause.eval_cons,Literal.eval,h₀,h₁,h₂] at ordinary
  simp [h₀,h₁,h₂] at row
  exact (show (true + (true + true) : Bool) ≠ false by decide +kernel) row

#eval ([false,true] : List Bool).map fun flip =>
  let s := exampleState flip
  let output := normalize s
  (flip,Syntactic.selected s,anchors s,candidates output,output.1.length,
    AffineRelativeBasis.solveRank 0 s,quotientAttempt 0 s)

#eval let s := survivor
  (anchors s,candidates (normalize s),AffineRelativeBasis.solveRank 0 (normalize s),
    quotientAttempt 2 s)

#print axioms periodic_satisfiable
#print axioms pinned_unsatisfiable

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SemanticSection.Control
