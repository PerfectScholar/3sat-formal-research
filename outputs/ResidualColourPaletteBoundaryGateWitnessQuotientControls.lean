import ResidualColourPaletteBoundaryGateWitnessQuotient

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessQuotient

open Cslib.Logic.PL
open WitnessPairSeparator (Frame)

set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

private def leftRoot : Clause Nat := [(0,true),(1,true)]
private def rightRoot : Clause Nat := [(2,true)]
private def sides : List (CNF Nat) := [[[(3,true)]]]

private def boardInput (s : Bool) : CNF Nat :=
  [[(0,s),(2,false)],[(1,true),(1,false),(3,true)]]

private def frame (s : Bool) : Frame :=
  (((Support.setup (boardInput s)).1.1,(leftRoot,rightRoot)),sides)

private def exteriorOnly (q : Frame) : Frame :=
  ((q.1.1,(representatives ((q.1.1,q.1.2.1),exterior q.2),q.1.2.2)),q.2)

theorem opposite_row_is_necessary :
    (reduced (frame false)).1.2.1.length = 2 ∧
    (reduced (frame true)).1.2.1.length = 1 ∧
    answer (frame false) = some true ∧
    answer (frame true) = some true ∧
    WitnessPairSeparator.answer (exteriorOnly (frame false)) = some false := by
  decide +kernel

private def threeLeft : Clause Nat := [(0,true),(1,true),(2,true)]
private def threeRight : Clause Nat := [(3,true),(4,true),(5,true)]
private def pureInput : CNF Nat := [threeLeft,threeRight,[(6,true),(6,false),(6,true)]]

private def pureFrame : Frame :=
  (((Support.setup pureInput).1.1,(threeLeft,threeRight)),[[[(6,true)]]])

theorem nine_pairs_to_one :
    (WitnessPairSeparator.admissible pureFrame.1).length = 9 ∧
    (WitnessPairSeparator.admissible (reduced pureFrame).1).length = 1 ∧
    answer pureFrame = some true := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessQuotient
