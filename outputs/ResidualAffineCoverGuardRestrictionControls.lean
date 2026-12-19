import ResidualAffineCoverGuardRestrictionLinear
import ResidualScopeGuardStarLinearEncoding

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open DistinctSupports (support_mem)
open Linear (Nonzero query)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (shift shift_good)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

private abbrev encodeFamily :=
  CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

theorem encoded_rank_two_guard_open {f : CNF Nat} (linear : HornPair.LinearThree f)
    {h : Equations} (small : rank [] h ≤ 2) (live : XORSAT.Satisfiable h) :
    impossible ([],encodeFamily f) h = false := by
  have shifted : HornPair.LinearThree (shift f) :=
    CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.relabel_linear
      linear (name := (· + 1)) (fun _ _ eq => Nat.add_right_cancel eq)
  have nz : Nonzero (shift f) := by
    have good := shift_good (CoveredPivot.Linear.exact_three linear)
    intro c hc zero
    obtain ⟨lit,used,eq⟩ := support_mem.mp zero
    have valid := List.all_eq_true.mp (good.2 c hc) lit used
    simp [eq] at valid
  exact rank_two_guard_open shifted nz small live

namespace Controls

def raw (live : Bool) : CNF Nat :=
  [[(0,true),(1,true),(3,true)],[(0,true),(2,true),(4,true)],
    [(1,true),(2,true),(5,true)],[(3,live),(4,false),(5,false)]]

def probe : Equations := [⟨[0,1],false⟩,⟨[0,2],false⟩,⟨[0,3],false⟩]

theorem same_linear_supports :
    HornPair.LinearThree (raw false) ∧ HornPair.LinearThree (raw true) ∧
      (raw false).map DistinctSupports.support = (raw true).map DistinctSupports.support := by
  unfold HornPair.LinearThree
  decide +kernel

theorem probe_rank_and_first_moves :
    rank [] probe = 3 ∧
      ((encodeFamily (raw false)).map (rank probe)) = [1,1,1,3] ∧
      ((encodeFamily (raw false)).map (fun d => XORSAT.solve (d ++ probe))) = [true,true,true,true] := by
  decide +kernel

theorem opposite_three_rank_trials :
    impossible ([],encodeFamily (raw false)) probe = true ∧
      impossible ([],encodeFamily (raw true)) probe = false := by
  decide +kernel

theorem unrestricted_pair_satisfiable :
    (raw false).Satisfiable ∧ (raw true).Satisfiable := by
  refine ⟨⟨fun v => decide (v < 3),by decide +kernel⟩,⟨fun v => decide (v < 3),by decide +kernel⟩⟩

theorem sharp_on_unsatisfiable_slice :
    (∀ h : Equations,rank [] h ≤ 2 → XORSAT.Satisfiable h →
      impossible ([],encodeFamily (raw false)) h = false) ∧
      rank [] probe = 3 ∧ XORSAT.Satisfiable probe ∧ impossible ([],encodeFamily (raw false)) probe = true := by
  exact ⟨fun _ small live => encoded_rank_two_guard_open same_linear_supports.1 small live,
    probe_rank_and_first_moves.1,⟨fun _ => false,by
      simp [probe,AffineSystem.Holds,AffineEquation.Holds]
      decide⟩,
    opposite_three_rank_trials.1⟩

end Controls
end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
