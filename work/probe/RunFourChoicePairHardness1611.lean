import ResidualFourChoicePairHardnessNative

open Cslib.Logic.PL
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.PairHardness
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement

private def checkPair (f : CNF Nat) : Option Bool :=
  let edges := read (query f)
  let live := initial edges
  PairLearning.probe edges live
    ((leftIndex (checked f),(false,false)),(rightIndex (checked f),(false,false)))

#eval do
  let positive : CNF Nat := [[(2^70+5,true)]]
  let negative : CNF Nat := [[]]
  let overlap := (checkPair positive,checkPair negative)
  if overlap != (some true,some false) then
    throw (IO.userError s!"Unexpected pair answers: {repr overlap}")
  IO.println s!"joint pins: {repr overlap}"
  let parent := (solveTable (query positive),solveTable (query negative))
  if parent != (some true,some true) then
    throw (IO.userError s!"Unexpected parent answers: {repr parent}")
  IO.println s!"unpinned parents: {repr parent}"
