import ResidualAffinePhaseMaskFeedback
import ResidualAffinePhaseMaskMinimumClauseControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Feedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)

set_option maxRecDepth 26000
set_option maxHeartbeats 40000000

def seed : CNF Nat :=
  AffineCertificate.rows (1,2,3,false) ++
  AffineCertificate.rows (30,31,32,false) ++
  AffineCertificate.rows (31,33,34,false) ++
  AffineCertificate.rows (32,33,34,false)

def starter (b : Bool) : CNF Nat :=
  MinimumClause.Controls.padding (ImplicationAbsorption.Controls.rail 40 41 42 b)

def target (b : Bool) : CNF Nat :=
  (MinimumClause.Controls.rawBody b).map fun r => r ++ [(40,false)]

def raw (startLast targetLast : Bool) : CNF Nat := seed ++ starter startLast ++ target targetLast

def input (startLast targetLast : Bool) : Query := MinimumClause.ofCNF (raw startLast targetLast)

private def pin (v : Nat) := AffineClauseLearning.pin (v,true)

def first (b : Bool) : Query :=
  (pin 40 :: pin 40 :: (input true b).1, [(41,false),(42,true)] :: target b)

def terminal (b : Bool) : Query :=
  if b then
    ([⟨[],false⟩,⟨[],false⟩,⟨[],false⟩,⟨[],false⟩,pin 1,pin 1,pin 2,pin 2,pin 3,pin 3] ++ (first b).1,[])
  else
    ([pin 1,pin 1,pin 2,pin 2,⟨[3,14],true⟩,⟨[14,15],false⟩,⟨[15,3],true⟩] ++ (first b).1,
      [[(41,false),(42,true)],[(10,false),(11,true)],[(12,false),(13,true)]])

theorem raw_is_ternary (startLast targetLast : Bool) : ∀ r ∈ raw startLast targetLast, r.length = 3 := by
  have fits : (raw startLast targetLast).all (fun c => decide (c.length = 3)) = true := by
    cases startLast <;> cases targetLast <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp fits r hr)

theorem first_round (b : Bool) : step (input true b) = first b := by cases b <;> decide +kernel

theorem first_unlocks (b : Bool) : (MinimumClause.normalize (first b)).2 =
    [(41,false),(42,true)] :: MinimumClause.Controls.rawBody b := by cases b <;> decide +kernel

theorem starter_flip_stalls : (MinimumClause.normalize (step (input false true))).2 = target true := by
  decide +kernel

theorem second_round (b : Bool) : step (first b) = terminal b := by cases b <;> decide +kernel

theorem terminal_fixed (b : Bool) : Fixed (terminal b) := by
  apply (step_fixed _).mp
  cases b <;> decide +kernel

theorem close_rounds (b : Bool) : close (input true b) = terminal b := by
  have count : 2 ≤ mass (input true b).2 := by cases b <;> decide +kernel
  have twice : step^[2] (input true b) = terminal b := by
    rw [Function.iterate_succ_apply',Function.iterate_one,first_round,second_round]
  exact (close_at_fixed _ _ count (twice.symm ▸ terminal_fixed b)).trans twice

theorem mass_trace :
    (mass (input true true).2,mass (first true).2,mass (terminal true).2) = (112,39,0) ∧
    (mass (input true false).2,mass (first false).2,mass (terminal false).2) = (112,39,9) :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem raw_decided : solveCNF (raw true true) = some false ∧ solveCNF (raw true false) = some true := by
  have negative : PlaneWords.solve (terminal true) = some false := by decide +kernel
  have positive : PlaneWords.solve (terminal false) = some true := by decide +kernel
  change solve (input true true) = some false ∧ solve (input true false) = some true
  simp [solve,close_rounds,negative,positive]

theorem raw_answers : ¬ (raw true true).Satisfiable ∧ (raw true false).Satisfiable :=
  ⟨fun sat => Bool.false_ne_true ((solveCNF_exact raw_decided.1).mpr sat),
    (solveCNF_exact raw_decided.2).mp rfl⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Feedback.Controls
