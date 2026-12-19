import ResidualCompanionSquarePaddingPigeonholeExact
import ReplayAffineEmptyThreeOuterProjection1620

namespace CanonicalResidual.CompanionSquare.PaddingExactTests

open Cslib.Logic.PL
open AffineEmptyThreeEncoding.Padding (padded family)
open AffineEmptyThreeEncoding.OuterProjection.Tests (shuffled)

def nativeSquare : CNF Nat :=
  [[(10,true),(4,false),(7,false)],[(10,true),(4,false),(7,true)],
   [(10,true),(4,true),(7,false)],[(10,true),(4,true),(7,true)]]

/-- Without an unsigned-support restriction, a native ternary group can force
a new unit even when the source has no unit rows. -/
theorem native_square_adds_unit :
    [(10,true)] ∉ nativeSquare ∧ [(20,true)] ∈ contract (padded nativeSquare) := by
  decide +kernel

/-- The follow-up companion pass correctly derives the empty clause from the
two restored endpoint units. The matching-only check currently misses it. -/
theorem zero_holes_matcher_misses_empty :
    let g := shuffled (family 1 0)
    let inner := OrientedLinkBatch.reduce (CompanionCollapse.collapse g)
    (contract inner).length = 2 ∧ collapseForMatching g = [[]] ∧
      ChainMatching.reject (collapseForMatching g) = false := by
  decide +kernel

#eval do
  let g := shuffled (family 7 6)
  let inner := OrientedLinkBatch.reduce (CompanionCollapse.collapse g)
  let reduced := contract inner
  let sizes := (inner.length,reduced.length,(reduced.filter (fun (r : Clause Nat) => r.length == 1)).length,
    (reduced.filter (fun (r : Clause Nat) => r.length == 3)).length)
  IO.println s!"inner rows, contracted rows, units, retained triple rows: {repr sizes}"
  if sizes != (350,308,14,294) then
    throw (IO.userError "The padded pigeonhole square stage produced unexpected row counts.")
  let empty := shuffled (family 1 0)
  IO.println s!"zero-hole matching input and rejection: {repr
    (collapseForMatching empty,ChainMatching.reject (collapseForMatching empty))}"

end CanonicalResidual.CompanionSquare.PaddingExactTests
