import ResidualCyclicWindowRelativeBinaryConditionalPeriodSolve

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.Control

open Cslib.Logic.PL
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open SeparatorRank (candidates)
open AffineTriangularPivots (pivots)

set_option maxRecDepth 15000
set_option maxHeartbeats 3200000

def equality (u v : Nat) : CNF Nat :=
  [[(u,false),(v,true)],[(u,true),(v,false)]]

def site (a a' b b' : Nat) : CNF Nat :=
  equality a a' ++ equality b b' ++ [[(0,true),(a,true)],[(0,false),(b,true)]]

def frame : CNF Nat := site 1 2 3 4 ++ site 5 6 7 8 ++ [[(9,true)],[(10,true)]]

def exampleState (conflict : Bool) : State :=
  ([⟨[1,3,9],false⟩,⟨[2,4,9],conflict⟩,⟨[5,7,9],false⟩,⟨[6,8,9],false⟩],frame)

theorem fixture_sat : Satisfiable (exampleState false) := by
  let a (v : Nat) := v ∈ ([1,2,5,6,9,10] : List Nat)
  refine ⟨fun v => decide (a v),?_,?_⟩
  · simp [exampleState,AffineSystem.Holds,AffineEquation.Holds,a]
    decide +kernel
  · decide +kernel

private theorem alias_eq {a : Nat → Bool} {u v : Nat} (h : (equality u v).eval a = true) :
    a u = a v := by
  cases hu : a u <;> cases hv : a v <;>
    simp [equality,CNF.eval_cons,Clause.eval_cons,Literal.eval,hu,hv] at h ⊢

theorem fixture_unsat : ¬ Satisfiable (exampleState true) := by
  rintro ⟨a,aff,ordinary⟩
  have clauses : (equality 1 2 ++ equality 3 4 ++ [[(0,true),(1,true)],[(0,false),(3,true)]] ++
        site 5 6 7 8 ++ [[(9,true)],[(10,true)]] : CNF Nat).eval a = true := ordinary
  simp only [CNF.eval_append,Bool.and_eq_true] at clauses
  have aeq := alias_eq clauses.1.1.1.1
  have beq := alias_eq clauses.1.1.1.2
  have p := aff ⟨[1,3,9],false⟩ (by simp [exampleState])
  have q := aff ⟨[2,4,9],true⟩ (by simp [exampleState])
  change ([a 1,a 3,a 9] : List Bool).sum = false at p
  change ([a 2,a 4,a 9] : List Bool).sum = true at q
  rw [aeq,beq,q] at p
  contradiction

#eval ([false,true] : List Bool).map fun conflict =>
  let s := exampleState conflict
  let c := cache s.2
  let phase (value : Bool) :=
    let pin := (0,value)
    (pivots (directions c pin) (candidates s),
      AffineRelativeBasis.solveRank 0 (Grounding.rewrite s [pin]),tryPhase 0 s c pin)
  (conflict,SemanticSection.anchors s,phase false,phase true,
    SemanticSection.quotientAttempt 0 s,SemanticSection.solveMixed 0 s,tryPivot 0 s c 0,solveMixed 0 s)

#print axioms fixture_sat
#print axioms fixture_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.Control
