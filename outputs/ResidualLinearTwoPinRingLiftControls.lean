import ResidualLinearTwoPinRingLiftNative
import ResidualLinearTwoPinRingLiftQuotient
import ResidualLinearTwoPinRingNative

namespace CanonicalResidual.LinearTwoPinMinimum.RingLift

open Cslib.Logic.PL DistinctSupports
open CanonicalResidual.SemanticSupport
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core

theorem binary_finish_declines {f : CNF Nat} (shape : DistinctThree f) (nonempty : f ≠ []) :
    Ring.compact (cofactor f) = none := by
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil f nonempty
  have row : r.relabel (classRep f) ∈ (f.relabel (classRep f)).dedup :=
    List.mem_dedup.mpr (List.mem_map_of_mem used)
  have wide : (r.relabel (classRep f)).length = 3 := by
    simpa [Clause.relabel] using (shape.1 r used).1
  have notBinary : AffineSignalProjection.fits ((f.relabel (classRep f)).dedup) = false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    have short := of_decide_eq_true (List.all_eq_true.mp accepted _ row)
    rw [wide] at short
    omega
  simp [Ring.compact,SignedCount.binary,quotient_exact shape,notBinary]

namespace Controls

def fixture (flipped : Bool) : CNF Nat :=
  [[(0,false),(1,true),(3,true)],[(0,true),(1,true),(5,true)],[(0,false),(3,false),(5,true)],
   [(1,false),(2,true),(3,true)],[(1,false),(2,false),(4,false)],[(1,true),(2,false),(5,false)],
   [(1,false),(3,false),(4,true)],[(1,true),(4,true),(5,false)],[(2,false),(3,true),(4,true)],
   [(2,true),(4,false),(5,false)],[(3,flipped),(4,false),(5,true)]]

theorem fixture_shape (flipped : Bool) : DistinctThree (fixture flipped) := by
  apply (SupportBlindReduction.nativeShapeCheck_iff _).mp
  cases flipped <;> decide +kernel

theorem same_supports : (fixture true).map (List.map Prod.fst) = (fixture false).map (List.map Prod.fst) := rfl

private def sixValues (a b c d e f : Bool) : Nat → Bool
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => false

theorem fixture_sat (flipped : Bool) : (fixture flipped).Satisfiable ↔ flipped = true := by
  cases flipped with
  | true => exact ⟨fun _ => rfl,fun _ => ⟨sixValues false true false true true false,by decide +kernel⟩⟩
  | false =>
    have all : ∀ a b c d e f : Bool, (fixture false).eval (sixValues a b c d e f) = false := by decide +kernel
    have names : ((fixture false).vars.all fun v => decide (v < 6)) = true := by decide +kernel
    refine ⟨?_,fun no => Bool.false_ne_true no |>.elim⟩
    rintro ⟨a,model⟩
    have agrees (v : Nat) (used : v ∈ (fixture false).vars) :
        a v = sixValues (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) v := by
      have small := of_decide_eq_true (List.all_eq_true.mp names v used)
      have enum : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 := by omega
      rcases enum with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [CNF.eval_congr agrees,all] at model
    exact model

theorem paired_quotient (flipped : Bool) :
    (BinaryQuotient.prepare ((lift (fixture flipped)).restrictList pins)).Satisfiable ↔ flipped = true := by
  rw [lift_pins,BinaryQuotient.prepare_sat,cofactor_sat,fixture_sat]

theorem paired_binary_declines (flipped : Bool) : Ring.solvePinned (lift (fixture flipped),pins) = none := by
  change Ring.compact ((lift (fixture flipped)).restrictList pins) = none
  rw [lift_pins]
  exact binary_finish_declines (fixture_shape flipped) (by cases flipped <;> decide)

end Controls
end CanonicalResidual.LinearTwoPinMinimum.RingLift
