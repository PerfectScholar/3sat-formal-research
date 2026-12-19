import ResidualPinnedProjectionNative

namespace CanonicalResidual.PinnedProjection

open Cslib.Logic.PL
open PhaseRefinement (pinned next prepare localQuery)

private def shared : CNF Nat := [
  [(10,true),(11,true),(12,true)],
  [(10,true),(13,false),(14,true)],
  [(10,false),(15,true),(16,false)]]

private def solveProjected (f : CNF Nat) : CNF Nat :=
  match next (prepare (pinned f)) with
  | .inl _ => []
  | .inr t => project (localQuery (pinned f) t)

#guard (phaseZero shared).length = 7
#guard project (phaseZero shared) = shared
#guard solveProjected shared = shared
#guard project (solveProjected shared) = shared
#guard project (phaseZero [[]]) = ([[]] : CNF Nat)
#guard project (phaseZero [[(2^80,true),(3,false)]]) = ([[(2^80,true),(3,false)]] : CNF Nat)
#guard project [[(2,true)]] = ([[(2,true)]] : CNF Nat)
#guard project ((phaseZero shared).reverse) = (phaseZero shared).reverse

end CanonicalResidual.PinnedProjection
