import ResidualAffineBoundarySyndromeChartCoverNative
import ResidualAffineBoundarySyndromeChartsControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)

set_option maxHeartbeats 4500000
set_option maxRecDepth 23000

theorem masked_survivor :
    retained Charts.Controls.masked = [mark Charts.Controls.masked (0,1,2)] := by
  decide +kernel

theorem masked_period_recovered : (directions Charts.Controls.masked).Holds Charts.Controls.maskedFlip := by
  apply (singleton_directions_exact masked_survivor (by decide +kernel) _).mpr
  refine ⟨by simp [Charts.Controls.masked,Adaptive.Orbit.kernel,AffineSystem.Holds],?_⟩
  intro a _
  rw [Charts.Controls.masked_global_period]

def collective : State :=
  ([],[[(0,true),(1,true)],[(0,true),(2,true)],[(1,true),(2,false)]])

private def subject : Entry := mark collective (0,1,1)
private def left : Entry := mark collective (0,2,2)
private def right : Entry := mark collective (1,2,2)

theorem two_charts_strictly_stronger :
    covers [] subject left right = true ∧ covers [] subject left left = false ∧
      covers [] subject right right = false := by
  decide +kernel

theorem collective_sweep_removes_one : (retained collective).length = 2 := by
  decide +kernel

def splitSupports : State :=
  ([],[[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
    [(0,false),(1,false),(3,true)],[(0,false),(1,false),(3,false)]])

private def splitLeft : Entry := mark splitSupports (0,1,2)
private def splitRight : Entry := mark splitSupports (0,1,3)

theorem split_pool : pool splitSupports = [splitLeft,splitRight] := by decide +kernel

theorem split_has_private_points {e : Entry} (member : e ∈ pool splitSupports) :
    ∃ a : Assignment, BlocksAt e a ∧ ∀ other ∈ pool splitSupports, other ≠ e → ¬ BlocksAt other a := by
  rw [split_pool] at member ⊢
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · refine ⟨fun _ => false,by unfold BlocksAt; decide +kernel,?_⟩
    intro other present ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with same | rfl
    · exact (ne same).elim
    · unfold BlocksAt
      decide +kernel
  · refine ⟨fun _ => true,by unfold BlocksAt; decide +kernel,?_⟩
    intro other present ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl | same
    · unfold BlocksAt
      decide +kernel
    · exact (ne same).elim

theorem split_global_period (a : Assignment) :
    splitSupports.2.eval (FlipNormalization.xor a Charts.Controls.maskedFlip) = splitSupports.2.eval a := by
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    simp [splitSupports,Charts.Controls.maskedFlip,FlipNormalization.xor,CNF.eval_cons,Clause.eval_cons,
      Literal.eval,h0,h1,h2,h3]

theorem split_both_survive : (retained splitSupports).length = 2 := by
  decide +kernel

theorem split_still_missed : ¬ (directions splitSupports).Holds Charts.Controls.maskedFlip := by
  rw [← AffineRows.test_exact]
  decide +kernel

def bridgeFixture : State :=
  ([⟨[0,3],true⟩],Charts.Controls.masked.2 ++ [[(3,true)]])

theorem bridge_comparison :
    let p := makePlan (trim bridgeFixture)
    (Charts.reduce p).1.length = 1 ∧ (reduce p).1.length = 0 := by
  decide +kernel

theorem enters_zero_budget : tryDirect 0 bridgeFixture = some true := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Controls
