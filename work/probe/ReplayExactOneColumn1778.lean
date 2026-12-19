import ResidualExactOneColumnAffineNative

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ColumnQuotient.Replay

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

private def triple (a b c : Nat) : Clause Nat := [(a,true),(b,true),(c,true)]

private def shared : CNF Nat :=
  [triple 0 1 2,triple 0 1 3,triple 4 5 2,triple 4 5 6]

private def split : CNF Nat :=
  [triple 0 1 2,triple 0 1 3,triple 4 5 2,triple 4 7 6]

private def fourFaces : CNF Nat :=
  [triple 0 1 2,triple 0 1 3,triple 0 2 3,triple 1 2 3]

theorem column_controls :
    (quotient shared).numVars = 5 ∧ (mixed (quotient shared)).2 = [] ∧ judge shared = some true ∧
    (quotient split).numVars = 6 ∧ (mixed (quotient split)).2 = [denyAll (triple 4 5 2)] ∧
    judge split = some true := by
  decide +kernel

theorem separated_control :
    quotient fourFaces = fourFaces ∧ (mixed (quotient fourFaces)).2.length = 4 ∧
    judge fourFaces = some false := by
  decide +kernel

theorem forced_denial_control :
    CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.solve
      (mixed (quotient fourFaces)) = none ∧
    individuallyLive (mixed (quotient fourFaces)) = false := by
  decide +kernel

private def packed (p : CNF Nat) : CNF Nat :=
  (pad (LinearEncoding.reduce (toEUThreeSAT p))).dedup

theorem raw_route : solveRecovered (packed shared) = some true ∧ solveRecovered (packed fourFaces) = some false := by
  have first : recoverPositive (packed shared) = some shared := recover_compiled (by decide +kernel)
  have second : recoverPositive (packed fourFaces) = some fourFaces := recover_compiled (by decide +kernel)
  refine ⟨?_,?_⟩
  · simp [solveRecovered,first,compactSolve,column_controls.2.2.1]
  · simp [solveRecovered,second,compactSolve,separated_control.2.2]

private def barrier : CNF Nat :=
  [triple 0 1 4,triple 0 3 6,triple 0 2 3,triple 4 5 6,triple 1 3 5,triple 1 2 6]

private def valuation (b0 b1 b2 b3 b4 b5 b6 : Bool) : Nat → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | 5 => b5
  | 6 => b6
  | _ => false

private def bits : List Bool := [false,true]

private theorem bit_mem (b : Bool) : b ∈ bits := by cases b <;> decide

private theorem barrier_unsat : ¬ barrier.OneSatisfiable := by
  rintro ⟨a,model⟩
  have all :
      (bits.all fun b0 => bits.all fun b1 => bits.all fun b2 => bits.all fun b3 =>
        bits.all fun b4 => bits.all fun b5 => bits.all fun b6 =>
          !(barrier.evalOne (valuation b0 b1 b2 b3 b4 b5 b6))) = true := by decide +kernel
  have h0 := List.all_eq_true.mp all _ (bit_mem (a 0))
  have h1 := List.all_eq_true.mp h0 _ (bit_mem (a 1))
  have h2 := List.all_eq_true.mp h1 _ (bit_mem (a 2))
  have h3 := List.all_eq_true.mp h2 _ (bit_mem (a 3))
  have h4 := List.all_eq_true.mp h3 _ (bit_mem (a 4))
  have h5 := List.all_eq_true.mp h4 _ (bit_mem (a 5))
  have off := List.all_eq_true.mp h5 _ (bit_mem (a 6))
  have bounded : barrier.vars.all (fun v => decide (v < 7)) = true := by decide +kernel
  have agree (v : Nat) (live : v ∈ barrier.vars) :
      valuation (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) v = a v := by
    have small := of_decide_eq_true (List.all_eq_true.mp bounded v live)
    interval_cases v <;> rfl
  rw [CNF.evalOne_congr agree,model] at off
  contradiction

theorem individual_compatibility_incomplete :
    PositiveOneInExactThreeSATThree.syntaxCheck barrier = true ∧
    quotient barrier = barrier ∧ individuallyLive (mixed (quotient barrier)) = true ∧
    ¬ barrier.OneSatisfiable :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,barrier_unsat⟩

private def barrierQuery := mixed (quotient barrier)

private def witnessSeeds : List (List Nat) := [[0,1,4],[1,3,5],[1,2,6]]

theorem pair_compatibility_incomplete :
    (∀ c ∈ barrierQuery.2, ∀ d ∈ barrierQuery.2,
      ∃ a : Nat → Bool, barrierQuery.1.Holds a ∧ c.eval a = true ∧ d.eval a = true) ∧
    ¬ barrier.OneSatisfiable := by
  refine ⟨?_,barrier_unsat⟩
  have valid : (witnessSeeds.all fun ns => barrierQuery.1.all fun e => decide (e.Holds ns.contains)) = true := by
    decide +kernel
  have cover : (barrierQuery.2.all fun c => barrierQuery.2.all fun d =>
      witnessSeeds.any fun ns => c.eval ns.contains && d.eval ns.contains) = true := by
    decide +kernel
  intro c hc d hd
  obtain ⟨ns,seen,both⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cover c hc) d hd)
  simp only [Bool.and_eq_true] at both
  refine ⟨ns.contains,fun e he => ?_,both⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp valid ns seen) e he)

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ColumnQuotient.Replay
