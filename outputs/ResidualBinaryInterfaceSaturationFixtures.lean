import ResidualBinaryInterfaceSaturation
import ResidualBinaryInterfaceCycleMinimum

namespace CanonicalResidual.BinaryInterfaceSaturation

open Cslib.Logic.PL
open BinaryInterface.OddCycle (frame body)

private def remainder : CNF Nat := frame.relabel (·+2)

private def coupled : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,false),(1,false),(3,false)]] ++ remainder ++ body 1

#guard (PivotChainClosure.advance (false,coupled)).1

-- The boundary summary makes two pivots available on the subsequent scans.
#guard
  let first := advance (false,coupled)
  let second := advance first
  let third := advance second
  let done := advance third
  (coupled.length,first.2.length,second.2.length,third.2.length,done) ==
    (18,13,12,10,(true,remainder))

-- Removing one of the closing edge's two clauses admits the forbidden phase.
#guard
  let removed := BinaryInterface.OddCycle.row 1 2 true
  let a := BinaryInterface.OddCycle.omissionWitness 2 true
  !a 0 && !a 1 && !(frame ++ body 1 : CNF Nat).eval a &&
    (frame ++ (body 1).erase removed : CNF Nat).eval a

example : fixed (prepare coupled) := prepare_fixed coupled

example : (prepare coupled).Satisfiable ↔ coupled.Satisfiable := prepare_sat coupled

example {g : CNF Nat} (subset : g ⊆ body 64)
    (excludes : BinaryInterface.OddCycle.excludesFalseFalse (frame ++ g)) : 258 ≤ g.length :=
  BinaryInterface.OddCycle.minimum_incident_rows subset excludes

end CanonicalResidual.BinaryInterfaceSaturation
