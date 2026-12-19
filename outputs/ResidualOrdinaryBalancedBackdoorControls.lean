import ResidualOrdinaryBalancedBackdoorNative
import ResidualOrdinaryBalancedBackdoorCapacity

namespace CanonicalResidual.OrdinaryBalancedBackdoor

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections (boards)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor
  (supports)

set_option maxRecDepth 28000
set_option maxHeartbeats 46000000

private def shape (cycle : Bool) : Formula :=
  (List.range 8).map (fun i => [(i,false),((if cycle then (i+1)%8 else i+1),true),(9+i,true)])

private def line : Formula := shape false
private def ring : Formula := shape true

private theorem no_direct (cycle : Bool) : leaf (packet (shape cycle)) = none := by
  have each : ∀ v ∈ (shape cycle).distinctVars, incidence (supports (shape cycle)) v ≤ 2 := by
    cases cycle <;> decide +kernel
  apply leaf_refuses_by_degree (degree := 2)
  · intro v
    by_cases live : v ∈ (shape cycle).distinctVars
    · exact each v live
    · rw [incidence_zero_of_absent live]
      decide
  · cases cycle <;> decide +kernel

theorem path_split_recovers_sat :
    leaf (packet line) = none ∧ choose (packet line) = some 4 ∧
    ((boards (restrictSection (packet line) 4 false)).map size) = [7,8] ∧
    ((boards (restrictSection (packet line) 4 true)).map size) = [8,7] ∧
    run line = some true ∧ solve 0 line = some true := by
  have found : run line = some true := by decide +kernel
  exact ⟨no_direct false,by decide +kernel,by decide +kernel,by decide +kernel,found,by simp [solve,found]⟩

theorem cycle_remains_uncovered :
    leaf (packet ring) = none ∧ choose (packet ring) = none ∧ run ring = none ∧ ring.Satisfiable := by
  have base : ∃ a : Nat → Bool,ring.eval a = true := ⟨fun v => 9 ≤ v,by decide +kernel⟩
  exact ⟨no_direct true,by decide +kernel,by decide +kernel,base⟩

private def chartMiss : Formula := [[(0,true),(1,true),(2,true)],[(0,false),(1,true),(2,true)]]
private def bothSigns : Formula :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)],
   [(0,false),(1,true),(2,true)],[(0,true),(1,false),(2,false)]]

theorem chart_miss_recovered :
    (∀ a, bothSigns.eval a = chartMiss.evalNAE a) ∧
    ConditionedComponents.assess 0 1 (Propagation.init chartMiss) = some false ∧
    run bothSigns = some true := by
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  intro a
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp [bothSigns,chartMiss,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
      Literal.eval,x,y,z]

private def obstruction : Formula :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].map fun c => [(0,a),(1,b),(2,c)]

theorem ordinary_unsat_certificate : run obstruction = some false ∧ ¬ obstruction.Satisfiable := by
  have found : run obstruction = some false := by decide +kernel
  exact ⟨found,fun sat => Bool.false_ne_true ((run_exact found).mpr sat)⟩

#eval (leaf (packet line),choose (packet line),run line,
  (boards (restrictSection (packet line) 4 false)).map size,
  (boards (restrictSection (packet line) 4 true)).map size,
  choose (packet ring),run ring,run bothSigns,run obstruction)

#print axioms path_split_recovers_sat
#print axioms cycle_remains_uncovered
#print axioms chart_miss_recovered
#print axioms ordinary_unsat_certificate

end CanonicalResidual.OrdinaryBalancedBackdoor
