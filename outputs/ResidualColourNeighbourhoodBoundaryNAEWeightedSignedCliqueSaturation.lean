import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedCliqueAccount
import ResidualColourNeighbourhoodBoundaryNAEWeightedParitySaturation
import ResidualNAEQuadraticParityCoreSignedCliqueInvoiceNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedCliqueSaturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar.Batch

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev wide := ParitySaturation.wide
abbrev initial := ParitySaturation.initial
abbrev Invoice := ParityCore.SignedClique.Invoice.State

def trace (f : WeightedFormula) : Invoice := ParityCore.SignedClique.Invoice.run (initial f)

theorem exact_decomposition (f : WeightedFormula) (a : Nat→Bool) (g : Good f) :
    2*cost f a=SignedCliqueAccount.scaledLower f+
      (ParityCore.cost (ParityCore.badPin a) (SignedCliqueAccount.account f).2:Int)+
      (ParityCore.SignedClique.Invoice.excess a (trace f).2:Int)+2*cost (wide f) a := by
  have e := ParityCore.SignedClique.Invoice.exact_surplus (initial f) (ParityCore.initial_valid (TriangleLower.couplings f)) a
  have cast : (ParityCore.cost (ParityCore.badPin a) (initial f):Int)=
      ((SignedCliqueAccount.account f).1:Int)+
      (ParityCore.cost (ParityCore.badPin a) (SignedCliqueAccount.account f).2:Int)+
      (ParityCore.SignedClique.Invoice.excess a (trace f).2:Int) := by exact_mod_cast e
  have split := ParitySaturation.split_cost f a g
  change 2*cost f a=2*debit f+(ParityCore.cost (ParityCore.badPin a) (initial f):Int)+2*cost (wide f) a at split
  rw [split,cast]
  unfold SignedCliqueAccount.scaledLower
  ring

/-- At exact saturation, each paid obstruction attains its own lower bound, while the residual capacities and wide rows contribute no additional cost. -/
theorem saturation_exact (f : WeightedFormula) (t : Int) (g : Good f)
    (atFloor : 2*t=SignedCliqueAccount.scaledLower f) :
    FeasibleAt f t↔∃ a,
      ParityCore.cost (ParityCore.badPin a) (SignedCliqueAccount.account f).2=0 ∧
      (∀ e∈(trace f).2,ParityCore.Trace.badCount (ParityCore.badPin a) e.2.1=ParityCore.SignedClique.Invoice.lower e) ∧
      cost (wide f) a=0 := by
  have admissible (a : Nat→Bool) := (ParityCore.SignedClique.Invoice.run_invariants (initial f)
    (ParityCore.initial_valid (TriangleLower.couplings f)) a).2.2
  have nn : ∀ r∈wide f,0≤r.2 := fun r rm=>(g r (List.mem_filter.mp rm).1).2.2
  constructor
  · rintro ⟨a,paid⟩
    have eq := exact_decomposition f a g
    have wideNN := ThresholdRelation.cost_nonnegative (wide f) a nn
    have residualNN : (0:Int)≤(ParityCore.cost (ParityCore.badPin a) (SignedCliqueAccount.account f).2:Int) := Int.natCast_nonneg _
    have excessNN : (0:Int)≤(ParityCore.SignedClique.Invoice.excess a (trace f).2:Int) := Int.natCast_nonneg _
    have rz : ParityCore.cost (ParityCore.badPin a) (SignedCliqueAccount.account f).2=0 := by omega
    have ez : ParityCore.SignedClique.Invoice.excess a (trace f).2=0 := by omega
    exact ⟨a,rz,(ParityCore.SignedClique.Invoice.zero_excess a _ (admissible a)).mp ez,by omega⟩
  · rintro ⟨a,residual,events,wideZero⟩
    have zero : ParityCore.SignedClique.Invoice.excess a (trace f).2=0 :=
      (ParityCore.SignedClique.Invoice.zero_excess a _ (admissible a)).mpr events
    have eq := exact_decomposition f a g
    rw [residual,zero,wideZero] at eq
    exact ⟨a,by omega⟩

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W
private abbrev S := encPair ParityCore.encAccount
  (encList (encPair N (encPair ParityCore.encPins (encOption (encList (encPair N encBool))))))

theorem trace_poly : ComputableInPolyTime trace Ws S :=
  ParityCore.SignedClique.Invoice.run_poly.comp (ParityCore.initial_poly.comp TriangleLower.couplings_poly)

#print axioms exact_decomposition
#print axioms saturation_exact
#print axioms trace_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedCliqueSaturation

