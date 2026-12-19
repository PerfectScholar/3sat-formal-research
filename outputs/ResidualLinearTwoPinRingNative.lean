import ResidualLinearTwoPinRing
import ResidualAffineSignalExteriorSupportCliqueCoreSignedCount
import ResidualSemanticSupportFloodClosureNative

namespace CanonicalResidual.LinearTwoPinMinimum.Ring

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core

def compact (f : CNF Nat) : Option Bool := SignedCount.binary (BinaryQuotient.prepare f)

def solvePinned (p : CNF Nat × Clause Nat) : Option Bool := compact (p.1.restrictList p.2)

theorem compact_exact {f : CNF Nat} {b : Bool} (answer : compact f = some b) : b = true ↔ f.Satisfiable :=
  (SignedCount.binary_exact answer).trans (BinaryQuotient.prepare_sat f)

theorem solvePinned_exact {p : CNF Nat × Clause Nat} {b : Bool} (answer : solvePinned p = some b) :
    b = true ↔ (p.1.restrictList p.2).Satisfiable := compact_exact answer

theorem solvePinned_models {f : CNF Nat} {pins : Clause Nat} {b : Bool} (unique : (pins.map Prod.fst).Nodup)
    (answer : solvePinned (f,pins) = some b) :
    b = true ↔ ∃ a : Nat → Bool, (∀ l ∈ pins, a l.1 = l.2) ∧ f.eval a = true :=
  (solvePinned_exact answer).trans (CNF.satisfiable_restrictList_iff f unique)

theorem compact_ring_total {n : Nat} {tail : CNF Nat} (nonempty : 0 < n) (localNames : Local n tail) :
    ∃ b, compact (ring n ++ tail) = some b := by
  let f : CNF Nat := BinaryQuotient.prepare (ring n ++ tail)
  have fits : AffineSignalProjection.fits f = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (ring_quotient_binary nonempty localNames r hr)
  exact ⟨TwoSAT.solve f, by simp only [compact,SignedCount.binary,show
    BinaryQuotient.prepare (ring n ++ tail) = f from rfl,fits,ite_true]⟩

theorem solvePinned_poly :
    ComputableInPolyTime solvePinned (encPair encCNF BatchBinary.encRow) (encOption encBool) :=
  SignedCount.binary_poly.comp (BinaryQuotient.prepare_poly.comp FloodClosure.restrictList_poly)

end CanonicalResidual.LinearTwoPinMinimum.Ring
