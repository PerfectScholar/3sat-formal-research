import ResidualAffinePhaseMaskQuartetScan

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

def packet (x y z w : Nat) (last : Bool) : CNF Nat :=
  [[(x,true),(y,true),(z,true)],[(x,true),(y,true),(z,false)],
   [(x,true),(y,false),(w,true)],[(x,last),(y,false),(w,false)]]

def general (b : Bool) : Query := ([],packet 1 2 3 4 b)

theorem same_rank_and_disjoint (b : Bool) :
    (general b).2.all (fun c => eligible ((general b).1,c)) = true ∧
      AffineClauseVolume.partitioned (general b) = true := by
  cases b <;> exact ⟨by decide +kernel,by decide +kernel⟩

theorem tight_found : inspect (general true) = some (AffineClauseLearning.pin (1,true)) := by
  decide +kernel

theorem tight_exact (a : Nat → Bool) : (general true).2.eval a = true ↔ a 1 = true := by
  have result := inspect_exact tight_found a (by simp [general,AffineSystem.Holds])
  rw [AffineClauseLearning.pin_exact] at result
  simpa using result.symm

theorem flipped_misses : inspect (general false) = none := by decide +kernel

theorem flipped_cannot_entail_nonconstant {e : Eqn} (pos : XORSAT.Satisfiable [e])
    (neg : XORSAT.Satisfiable [AffineWidthTwo.negate e]) :
    ¬ DenialRank.Entails [] (general false).2 e := by
  intro law
  have found := inspect_complete (q := general false) (e := e) rfl
    (List.all_eq_true.mp (same_rank_and_disjoint false).1) pos neg law
  simp [flipped_misses] at found

theorem prior_fixed (b : Bool) : Feedback.Fixed (general b) := by
  apply (Feedback.step_fixed _).mp
  cases b <;> decide +kernel

theorem positive_compression :
    (Feedback.close (general true)).2.length = 4 ∧ (Feedback.close (prepare (general true))).2 = [] :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem raw_decided : solveCNF (general true).2 = some true := by decide +kernel

theorem raw_answer : (general true).2.Satisfiable := (solveCNF_exact raw_decided).mp rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet.Controls
