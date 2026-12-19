import ResidualAffineCoverSlackPadding
import Mathlib.Algebra.Polynomial.Roots

namespace CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure.Padding

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverMultiplicity (hits tally_le)

set_option maxRecDepth 13000
set_option maxHeartbeats 1400000

/-- With 2d+1 fresh units, even a degree-d polynomial of the whole
violation count cannot restrict the affine hull of its nonzero support. -/
theorem polynomial_support_spans (d : Nat) (f : CNF Nat) {p : Polynomial Int}
    (nonzero : p ≠ 0) (degree : p.natDegree ≤ d) (g : Equations)
    (cover : ∀ a : Assignment,p.eval (hits a (query (padded (2*d+1) f)).2 : Int) ≠ 0 → g.Holds a) :
    ∀ a : Assignment,g.Holds a := by
  let q := query (padded (2*d+1) f)
  let excluded : Finset Nat := (Finset.range (q.2.length+1)).filter fun (v : Nat) => p.eval (v : Int) = 0
  have countRoots : excluded.card ≤ p.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun n : Nat => (n : Int))
    · intro n seen
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nonzero).mpr (Finset.mem_filter.mp seen).2)
    · intro a _ b _ equal
      change (a : Int) = (b : Int) at equal
      omega
  have bound := countRoots.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans degree))
  apply bounded_exclusions_span d f excluded bound g
  intro a outside
  apply cover
  intro vanish
  have cap : hits a q.2 ≤ q.2.length := tally_le _ _
  exact outside (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le cap),vanish⟩)

#print axioms polynomial_support_spans

end CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure.Padding
