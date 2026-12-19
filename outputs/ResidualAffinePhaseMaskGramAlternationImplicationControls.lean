import ResidualAffinePhaseMaskGramAlternationImplicationNative
import ResidualAffinePhaseMaskGramAlternationImplicationCycleOrder
import ResidualAffinePhaseMaskGramAlternationOrderBarrier

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Implication.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open Implication.Cycle (ring edge)
open OrderBarrier (triangle triangleBoard)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

theorem triangle_learned_rows :
    learn triangle = ([⟨[0,0],false⟩,⟨[1,0],true⟩,⟨[2,0],false⟩] : Equations) := by
  decide +kernel

theorem triangle_learned_exact (a : Assignment) :
    (learn triangle).Holds a ↔ triangle.eval a = true := by
  refine ⟨fun on => (OrderBarrier.triangle_exact a).mp ?_,learn_sound⟩
  rw [triangle_learned_rows] at on
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp_all [triangleBoard,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]

theorem triangle_decides : ∃ b, Implication.decide (([] : Equations),triangle) = some b := by
  apply decides_of_implied
  intro a h
  exact (triangle_learned_exact a).mp ((AffineRelativeBasis.holds_append ..).mp h).1

def guarded (n : Nat) : CNF Nat := (ring n).map ((n,true) :: ·)

theorem guarded_binary_empty (n : Nat) : binary (guarded n) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c inFilter
  obtain ⟨present,small⟩ := List.mem_filter.mp inFilter
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp present
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  simp [AffineBinaryAbsorption.binary,edge] at small

theorem guarded_learn_empty (n : Nat) : learn (guarded n) = [] := by
  unfold learn
  rw [guarded_binary_empty]
  rfl

-- Compare the previous route, the shared learner, and a guarded input with no binary rows.
#guard (Closure.decide (([] : Equations),triangle)).isNone
#guard Implication.decide (([] : Equations),triangle) == some true
#guard (Closure.decide (([] : Equations),ring 8)).isNone
#guard Implication.decide (([] : Equations),(ring 8).reverse) == some true
#guard (learn (ring 8)).length == 8
#guard (learn (guarded 8)).isEmpty

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Implication.Controls
