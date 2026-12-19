import ResidualAffineBoundarySyndromeChartNormalizeNative
import ResidualAffineBoundarySyndromeChartCoverControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open BinaryTorsoPath.TwoCut.ScopedFlips (words)

set_option maxHeartbeats 5500000
set_option maxRecDepth 23000

theorem uniform_slot_count : 2 * words.length * words.length = 128 := by decide

def split := Prune.Controls.splitSupports

theorem split_reframes_together : (normalized split).map Prod.fst = [(0,1,1),(0,1,1)] := by
  decide +kernel

theorem split_one_observation : (observations split).length = 1 := by
  simp only [observations,merged,List.length_map,split_reframes_together] <;> decide

theorem split_period_recovered : (directions split).Holds Charts.Controls.maskedFlip :=
  (AffineRows.test_exact ..).mp (by decide +kernel)

def tied : Equations := [⟨[0,1],false⟩]

def xView : Entry := mark (tied,[[(0,true)]]) (0,0,0)

theorem affine_support_can_change : uniform tied xView (1,1,1) = true ∧
    uniform [] xView (1,1,1) = false := by
  decide +kernel

def chain : State :=
  ([],[[(0,true),(1,true)],[(0,true),(1,false),(2,true)],
    [(0,true),(2,false),(3,true)],[(0,true),(3,false)]])

def chainFlip : Assignment := fun v => v == 1

theorem chain_formula (a : Assignment) : chain.2.eval a = a 0 := by
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    simp [chain,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h1,h2,h3]

theorem chain_global_period (a : Assignment) :
    chain.2.eval (FlipNormalization.xor a chainFlip) = chain.2.eval a := by
  rw [chain_formula,chain_formula]
  simp [FlipNormalization.xor,chainFlip]

theorem chain_observation_count : (observations chain).length = 2 := by
  decide +kernel

theorem chain_period_missed : ¬ (directions chain).Holds chainFlip := by
  rw [← AffineRows.test_exact]
  decide +kernel

def bridgeFixture : State := ([⟨[0,4],true⟩],split.2 ++ [[(4,true)]])

private def fixturePlan : Plan := makePlan (trim bridgeFixture)

private theorem original_width : fixturePlan.1.length = 1 := by decide +kernel

private theorem local_zero_ready : ∀ p ∈ fixturePlan.2, (checkLocal [] p []).isSome = true := by
  decide +kernel

theorem bridge_comparison :
    let p := makePlan (trim bridgeFixture)
    (Prune.reduce p).1.length = 1 ∧ (reduce p).1.length = 0 := by
  decide +kernel

theorem bridge_fixture_sat : Satisfiable bridgeFixture := by
  refine ⟨fun v => v == 1 || v == 4,?_,?_⟩
  · simp [bridgeFixture,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]
  · rfl

attribute [local irreducible] makePlan trim reduce inspect checkLocal in
theorem enters_zero_budget : tryDirect 0 bridgeFixture = some true := by
  let r := reduce fixturePlan
  have width : r.1.length = 0 := bridge_comparison.2
  have empty : r.1 = [] := List.length_eq_zero_iff.mp width
  have sameBlocks : r.2 = fixturePlan.2 := by unfold r reduce reduceWith; rfl
  have smaller : r.1.length < fixturePlan.1.length := by rw [width,original_width]; decide
  have ready : (inspect 0 r).isSome = true := by
    apply inspect_complete 0 r width.le
    intro p hp w hw
    rw [width] at hw
    have only : w = [] := by
      simpa [CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.words] using hw
    rw [empty,only]
    exact local_zero_ready p (sameBlocks ▸ hp)
  have run : tryDirect 0 bridgeFixture = inspect 0 r := by
    change (if r.1.length < fixturePlan.1.length then inspect 0 r else none) = _
    exact ite_eq_left smaller
  rw [← run] at ready
  cases h : tryDirect 0 bridgeFixture with
  | none => simp [h] at ready
  | some a => exact congrArg some ((tryDirect_exact h).mpr bridge_fixture_sat)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Controls
