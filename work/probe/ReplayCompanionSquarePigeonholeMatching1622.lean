import ResidualCompanionSquarePigeonholeMatching
import ReplayAffineEmptyThreeOuterProjection1620

namespace CanonicalResidual.CompanionSquare.PigeonholeMatching.Tests

open Cslib.Logic.PL
open AffineEmptyThreeEncoding.Padding (family)
open AffineEmptyThreeEncoding.OuterProjection.Tests (shuffled shuffled_arranged)

theorem zero_holes_now_rejected :
    let f := shuffled (family 1 0)
    collapseForMatching f = [[]] ∧ ChainMatching.reject (collapseForMatching f) = false ∧
      refutes f = true ∧ solve f = some false := by
  decide +kernel

theorem shuffled_family_exact (m n : Nat) :
    refutes (shuffled (family m n)) = true ↔ n < m :=
  family_refutes_iff AffineEmptyThreeEncoding.OuterProjection.Tests.rename (shuffled_arranged _)

#eval do
  let f := shuffled (family 7 6)
  let prepared := collapseForMatching f
  let counts := (f.length,prepared.length,(ChainMatching.demands prepared).map List.length)
  let result := solve f
  let balanced := refutes (shuffled (family 6 6))
  IO.println s!"raw rows, prepared rows, demand sizes: {repr counts}"
  IO.println s!"overloaded solver verdict, balanced rejection: {repr (result,balanced)}"
  if counts != (1050,182,[6,6,6,6,6,6,6]) || result != some false || balanced then
    throw (IO.userError "Unexpected outcome for a padded pigeonhole input.")

end CanonicalResidual.CompanionSquare.PigeonholeMatching.Tests
