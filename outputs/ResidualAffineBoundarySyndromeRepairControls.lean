import ResidualAffineBoundarySyndromeRepairNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def fixture (redundant : Bool) : State :=
  ([⟨[0,1],true⟩,⟨[0,2],true⟩],[[(0,true),(1,redundant)],[(2,true)]])

def initialPlan (redundant : Bool) : Plan := makePlan (trim (fixture redundant))

theorem bridge_before (b : Bool) : (initialPlan b).1.length = 1 := by
  cases b <;> decide +kernel

theorem bridge_after (b : Bool) : (reduce (initialPlan b)).1.length = (if b then 0 else 1) := by
  cases b <;> decide +kernel

theorem singleton_blocks (b : Bool) : ∀ p ∈ (initialPlan b).2, p.2.length ≤ 1 := by
  cases b <;> decide +kernel

theorem strict_width_saves_profiles (p : Plan) (strict : (reduce p).1.length < p.1.length) :
    2 * 2 ^ (reduce p).1.length ≤ 2 ^ p.1.length := by
  simpa only [pow_succ,Nat.mul_comm] using
    (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.succ_le_of_lt strict) :
      2 ^ ((reduce p).1.length+1) ≤ 2 ^ p.1.length)

theorem fixture_exact (b : Bool) : Satisfiable (fixture b) ↔ b = true := by
  constructor
  · rintro ⟨a,board,body⟩
    have equations : (a 0 ^^ a 1) = true ∧ (a 0 ^^ a 2) = true := by
      simpa [fixture,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false] using board
    have clauses : (a 0 = true ∨ a 1 = b) ∧ a 2 = true := by
      simpa [fixture,CNF.eval_cons,Clause.eval_cons,Literal.eval] using body
    have first : a 0 = false := by simpa [clauses.2] using equations.2
    have second : a 1 = true := by simpa [first] using equations.1
    exact (clauses.1.resolve_left (by simp [first])).symm.trans second
  · rintro rfl
    refine ⟨fun v => v != 0,?_,?_⟩
    · simp [fixture,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]
    · rfl

attribute [local irreducible] makePlan trim reduce inspect in
theorem enters_zero_budget : tryDirect 0 (fixture true) = some true := by
  let p := initialPlan true
  let r := reduce p
  have smaller : r.1.length < p.1.length := by
    change (reduce (initialPlan true)).1.length < (initialPlan true).1.length
    rw [bridge_after,bridge_before]
    decide
  have under : r.1.length ≤ 0 := by
    change (reduce (initialPlan true)).1.length ≤ 0
    rw [bridge_after]
    decide
  have sameBlocks : r.2 = (initialPlan true).2 := by unfold r reduce; rfl
  have ready := inspect_single 0 r under (sameBlocks.symm ▸ singleton_blocks true)
  have run : tryDirect 0 (fixture true) = inspect 0 r := by
    have changePlan : tryDirect 0 (fixture true) = if r.1.length < p.1.length then inspect 0 r else none := rfl
    exact changePlan.trans (ite_eq_left smaller)
  rw [← run] at ready
  cases h : tryDirect 0 (fixture true) with
  | none => simp [h] at ready
  | some answer =>
    exact congrArg some ((tryDirect_exact h).mpr ((fixture_exact true).mpr rfl))

attribute [local irreducible] makePlan trim reduce inspect in
theorem changed_sign_blocks_repair : tryDirect 0 (fixture false) = none := by
  have missed : ¬ (reduce (initialPlan false)).1.length < (initialPlan false).1.length := by
    rw [bridge_after,bridge_before]
    decide
  change (if (reduce (initialPlan false)).1.length < (initialPlan false).1.length
    then inspect 0 (reduce (initialPlan false)) else none) = none
  exact ite_eq_right missed

def interchange : State := ([],[[(0,true),(1,true)],[(0,false),(1,false)]])

def swapBits : Assignment := fun v => v == 0 || v == 1

theorem interchange_global_period (a : Assignment) :
    interchange.2.eval (FlipNormalization.xor a swapBits) = interchange.2.eval a := by
  cases ha : a 0 <;> cases hb : a 1 <;>
    simp [interchange,swapBits,FlipNormalization.xor,CNF.eval_cons,Clause.eval_cons,Literal.eval,ha,hb]

theorem interchange_missed : ¬ (directions interchange).Holds swapBits := by
  intro fit
  have stable := (directions_exact interchange swapBits).mp fit
  have yes := stable.2 [(0,true),(1,true)] (by simp [interchange])
    (fun _ => false) (by simp [interchange,AffineSystem.Holds])
  exact Bool.noConfusion yes

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Controls
