import ResidualAffineBoundarySyndromeChartsNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 2200000
set_option maxRecDepth 17000

def fixture (opposed : Bool) : State :=
  ([⟨[0,3],false⟩,⟨[0,2],true⟩],
    [[(0,true),(1,true)],[(3,!opposed),(1,false)],[(2,true)]])

def initial (opposed : Bool) : Plan := makePlan (trim (fixture opposed))

theorem width_three_uses_only_charts {p : State} (short : ∀ c ∈ p.2, c.length ≤ 3) :
    uncovered p = [] := by
  cases h : uncovered p with
  | nil => rfl
  | cons c cs =>
    have found : c ∈ uncovered p := h.symm ▸ List.mem_cons_self
    have ⟨used,missed⟩ := uncovered_exact.mp found
    obtain ⟨s,hs,member⟩ := small_is_covered used (short c used)
    exact (missed s hs (List.mem_filter.mp member).2).elim

theorem bridge_comparison (opposed : Bool) :
    (initial opposed).1.length = 1 ∧ (Repair.reduce (initial opposed)).1.length = 1 ∧
    (reduce (initial opposed)).1.length = (if opposed then 0 else 1) := by
  cases opposed <;> decide +kernel

def localBoard : State := ([⟨[0,3],false⟩],[[(0,true),(1,true)],[(3,false),(1,false)]])

def flip : Assignment := fun v => [0,1,3].contains v

theorem different_scopes :
    chartScope [(0,true),(1,true)] ≠ chartScope [(3,false),(1,false)] := by decide

theorem cross_scope_period : (directions localBoard).Holds flip := by
  exact (AffineRows.test_exact ..).mp (by decide +kernel)

theorem prior_semantic_missed : ¬ (Repair.directions localBoard).Holds flip := by
  rw [← AffineRows.test_exact]
  decide +kernel

theorem prior_syntactic_missed : ¬ (Adaptive.Orbit.periods localBoard).Holds flip := by
  rw [← AffineRows.test_exact]
  decide +kernel

theorem fixture_exact (b : Bool) : Satisfiable (fixture b) ↔ b = true := by
  constructor
  · rintro ⟨a,board,body⟩
    have equations : (a 0 ^^ a 3) = false ∧ (a 0 ^^ a 2) = true := by
      simpa [fixture,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false] using board
    have clauses : (a 0 = true ∨ a 1 = true) ∧ (a 3 = !b ∨ a 1 = false) ∧ a 2 = true := by
      simpa [fixture,CNF.eval_cons,Clause.eval_cons,Literal.eval] using body
    have first : a 0 = false := by simpa [clauses.2.2] using equations.2
    have last : a 3 = false := by simpa [first] using equations.1
    have middle : a 1 = true := clauses.1.resolve_left (by simp [first])
    cases b <;> simp_all
  · rintro rfl
    refine ⟨fun v => v == 1 || v == 2,?_,?_⟩
    · simp [fixture,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]
    · rfl

theorem enters_zero_budget : tryDirect 0 (fixture true) = some true := by
  decide +kernel

def masked : State :=
  ([],[[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],[(0,false),(1,false)]])

def maskedFlip : Assignment := fun v => v == 0 || v == 1

theorem masked_global_period (a : Assignment) :
    masked.2.eval (FlipNormalization.xor a maskedFlip) = masked.2.eval a := by
  cases ha : a 0 <;> cases hb : a 1 <;> cases hc : a 2 <;>
    simp [masked,maskedFlip,FlipNormalization.xor,CNF.eval_cons,Clause.eval_cons,Literal.eval,ha,hb,hc]

theorem masked_missed : ¬ (directions masked).Holds maskedFlip := by
  rw [← AffineRows.test_exact]
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Controls
