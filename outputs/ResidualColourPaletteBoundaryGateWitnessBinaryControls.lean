import ResidualColourPaletteBoundaryGateWitnessBinarySeparator

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBinary

open Cslib.Logic.PL
open Support (Scope)
open WitnessPairSeparator (Cut Pins)

set_option maxRecDepth 6500
set_option maxHeartbeats 2300000

private def row (a b : Bool) : Clause Nat := [(0,a),(1,b),(2,true)]

private def packed (repair : Bool) : CNF Nat :=
  [row false false,row false true,row true false,row (!repair) true]

private def third : Clause Nat := [(3,true)]
private def roots : WitnessPairSeparator.Roots := ([(2,false)],third)

private def other : Clause Nat := [(3,false),(3,true)]

private def splitCut (repair : Bool) : Cut :=
  let source := packed repair
  let table := (Support.setup ([(3,true),(3,false),(2,true)] :: source)).1.1
  ((table,roots.1 :: roots.2 :: (source ++ [other])),roots)

private def pins : Pins := ((2,false),(3,true))

theorem conditioning_exposes_binary_options :
    fits (packed false) = false ∧
    fits (WitnessPairSeparator.pairPinned (((splitCut false).1.1,pins),packed false)) = true ∧
    (WitnessPairSeparator.sides (splitCut false)).length = 2 := by
  decide +kernel

theorem conditioned_cut_refutes_previous_unknown :
    WitnessQuotient.test (splitCut false) = none ∧ test (splitCut false) = some false := by
  decide +kernel

theorem matched_polarity_cut :
    (WitnessPairSeparator.sides (splitCut true)).length = 2 ∧
    test (splitCut true) = some true := by
  decide +kernel

private def impossible : Scope := ([],[[(0,true)]])

theorem forbidden_self_pair_refutes_nonempty_row :
    impossible.2.contains [] = false ∧ WitnessSeparator.localAnswer impossible = none ∧
    decideLocal impossible = some false := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBinary
