import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedCliqueSaturation
import ResidualNAEQuadraticParityCoreSignedCliqueConstraint

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedCliqueConstraint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar.Batch
open ParityCore.SignedClique.Constraint (Models)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def prepare (f : WeightedFormula) : ParityCore.SignedClique.Constraint.Config :=
  ParityCore.SignedClique.Constraint.prepare (ParitySaturation.initial f)

theorem saturation_exact (f : WeightedFormula) (t : Int) (g : Good f)
    (atFloor : 2*t=SignedCliqueAccount.scaledLower f) :
    FeasibleAt f t↔∃ a,Models (prepare f) a ∧ cost (ParitySaturation.wide f) a=0 := by
  rw [SignedCliqueSaturation.saturation_exact f t g atFloor]
  apply exists_congr
  intro a
  have eq := ParityCore.SignedClique.Constraint.prepare_exact (ParitySaturation.initial f)
    (ParityCore.initial_valid (TriangleLower.couplings f)) a
  change Models (prepare f) a↔_ at eq
  change (_ ∧ _ ∧ _)↔_
  rw [←and_assoc]
  exact and_congr eq.symm Iff.rfl

private abbrev N := encNat
private abbrev Ws := encList (encPair (encClause N) encIntBin)

theorem prepare_poly : ComputableInPolyTime prepare Ws ParityCore.SignedClique.Constraint.encConfig :=
  ParityCore.SignedClique.Constraint.prepare_poly.comp (ParityCore.initial_poly.comp TriangleLower.couplings_poly)

#print axioms saturation_exact
#print axioms prepare_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedCliqueConstraint



