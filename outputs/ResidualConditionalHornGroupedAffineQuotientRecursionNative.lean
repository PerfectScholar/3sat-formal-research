import ResidualConditionalHornGroupedAffineQuotientRecursion
import ResidualConditionalHornGroupedAffineQuotientHeadCoverNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 19500
set_option maxHeartbeats 4700000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev O := encOption B

theorem rank_poly : ComputableInPolyTime rank C encUnary :=
  (length_list R).comp (filter (unary_lt' (const 2) (length_list L)))

theorem run_poly (n : Nat) : ComputableInPolyTime (run n) C O := by
  induction n with
  | zero => exact HeadCover.attemptWith_poly (const none)
  | succ n ih => exact HeadCover.attemptWith_poly ih

theorem fixed_depth_admits {n : Nat} {f : Rows} (width : WidthThree f) (bound : rank f ≤ n) :
    ∃ b, run n f = some b := by
  have ready := run_total width bound
  cases answer : run n f with
  | none => simp [answer] at ready
  | some b => exact ⟨b,rfl⟩

#print axioms rank_poly
#print axioms run_poly
#print axioms fixed_depth_admits

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion
