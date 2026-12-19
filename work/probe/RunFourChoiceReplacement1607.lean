import ReplayFourChoiceReplacement1607

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.Tests

#eval (obstructs (threeBlockers false) (initial (threeBlockers false)) target alternatives false,
  obstructs (threeBlockers false) (initial (threeBlockers false)) target alternatives true,
  obstructs (threeBlockers true) (initial (threeBlockers true)) target alternatives true)

#eval (ThinTorso.solveCascade (threeBlockers false), solveWithReplacement (threeBlockers false))

#eval (ThinTorso.solveCascade threeColourClique, solveWithReplacement threeColourClique)

