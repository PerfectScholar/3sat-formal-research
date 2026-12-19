import ResidualIncidencePhaseIdentificationDirectedBatch
import ResidualIncidencePhaseIdentificationContextualControls
import ResidualSharedBinaryProbeClosureNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Contextual (denialPins)
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 19500
set_option maxHeartbeats 2400000

def chain : Rows := [[(0,false),(1,false)],[(1,true),(2,true)]]

def expected : List Rule := [(0,1,true),(1,2,true)]

theorem genuine_chain : plan chain = expected :=
  beq_iff_eq.mp (by decide +kernel)

theorem chain_collapses : table (plan chain) = [(1,0,true),(2,0,false)] ∧ batch chain = [] := by
  constructor
  · exact beq_iff_eq.mp (by decide +kernel)
  · exact beq_iff_eq.mp (by decide +kernel)

theorem phase_need_not_hold_in_source :
    ∃ a : Nat → Bool, chain.eval a = true ∧ a 1 ≠ signedValue (a 0) true := by
  refine ⟨fun v => v == 2,?_,?_⟩ <;> decide +kernel

def nae : Rows := [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

def path : List Rule := [(0,1,false),(1,2,false)]

theorem symmetric_individually_ready :
    canIdentify (prepare nae 0 1) false = true ∧ canIdentify (prepare nae 1 2) false = true := by
  decide +kernel

theorem simultaneous_symmetric_invalid :
    nae.Satisfiable ∧ ¬ (rewrite path nae).Satisfiable := by
  constructor
  · exact ⟨fun v => v == 1,by decide +kernel⟩
  · rintro ⟨a,h⟩
    have shape : rewrite path nae = [[(0,true),(0,true),(0,true)],[(0,false),(0,false),(0,false)]] :=
      beq_iff_eq.mp (by decide +kernel)
    rw [shape] at h
    cases b : a 0 <;> simp [CNF.eval_cons,Clause.eval,Literal.eval,b] at h

theorem directional_avoids_bad_path :
    certifies nae (0,1,false) = false ∧ certifies nae (1,2,false) = false := by
  decide +kernel

def tailA : Clause' := [(10,true),(11,true)]

def tailB : Clause' := [(12,true),(13,true)]

def twins : Rows :=
  [0,1,2,3].flatMap fun v => [(v,true) :: tailA,(v,false) :: tailB]

def twinsEdges : List Rule := [(0,1,false),(0,2,false),(0,3,false)]

theorem three_twins_shared :
    (plan twins).take 3 = twinsEdges ∧
      rewrite twinsEdges twins = [[(0,true),(10,true),(11,true)],[(0,false),(12,true),(13,true)]] := by
  exact ⟨beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel)⟩

theorem old_projection_misses_twins :
    WidthDescent.offer twins 0 = none ∧ WidthDescent.offer twins 1 = none ∧
      WidthDescent.offer twins 2 = none ∧ WidthDescent.offer twins 3 = none := by
  decide +kernel

namespace Prior
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Contextual.Controls (splitExample)
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure (prepared)

theorem split_denial_after_binary_shortening :
    TwoSAT.solve (prepared Contextual.Controls.joint [Contextual.Controls.gate]
      (Contextual.Controls.left ++ Contextual.Controls.right)) = false := by
  decide +kernel

theorem split_requires_changing_anchor :
    ¬ Safe splitExample (0,1,false) ∧ ¬ Safe splitExample (1,0,false) := by
  constructor
  · intro safe
    let a : Nat → Bool := fun v => [0,3,5].contains v
    have holds : splitExample.eval a = true := by decide +kernel
    have fails : splitExample.eval (move (0,1,false) a) = false := by decide +kernel
    exact Bool.false_ne_true (fails.symm.trans (safe a holds))
  · intro safe
    let a : Nat → Bool := fun v => [0,4,5,6].contains v
    have holds : splitExample.eval a = true := by decide +kernel
    have fails : splitExample.eval (move (1,0,false) a) = false := by decide +kernel
    exact Bool.false_ne_true (fails.symm.trans (safe a holds))

end Prior

#print axioms genuine_chain
#print axioms chain_collapses
#print axioms phase_need_not_hold_in_source
#print axioms symmetric_individually_ready
#print axioms simultaneous_symmetric_invalid
#print axioms directional_avoids_bad_path
#print axioms three_twins_shared
#print axioms old_projection_misses_twins
#print axioms Prior.split_denial_after_binary_shortening
#print axioms Prior.split_requires_changing_anchor

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Controls
