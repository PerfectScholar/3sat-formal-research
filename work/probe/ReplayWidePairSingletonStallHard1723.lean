import ResidualWidePairSingletonStallHardness
import ResidualHornPairLinearFixtures

namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame.StallPadding.Replay

open Cslib.Logic.PL

theorem one_group_does_not_stall : stallsAtInput (rows 1) = false := by decide +kernel

theorem two_groups_stall : stallsAtInput (pad []) = true := by decide +kernel

theorem padded_negative_control :
    IndexedProbing.Closure.finish (pad HornPair.exampleUnsat) = (true,none,pad HornPair.exampleUnsat) ∧
      ¬ (pad HornPair.exampleUnsat).Satisfiable :=
  ⟨pad_stalls HornPair.example_linear,fun yes => HornPair.example_unsat ((pad_sat _).mp yes)⟩

theorem padded_positive_control :
    IndexedProbing.Closure.finish (pad HornPair.exampleSat) = (true,none,pad HornPair.exampleSat) ∧
      (pad HornPair.exampleSat).Satisfiable :=
  ⟨pad_stalls HornPair.example_sat_linear,(pad_sat _).mpr HornPair.example_sat⟩

#eval do
  let one := stallsAtInput (rows 1)
  let two := certified (pad [])
  let afterPin := cofactorObstruction (rows 1,(1,true))
  if one || !two || afterPin then
    throw (IO.userError s!"Unexpected padding replay: {repr (one,two,afterPin)}")
  IO.println "One group loses its obstruction on pin (1,true). Two disjoint groups certify a singleton stall."

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame.StallPadding.Replay

