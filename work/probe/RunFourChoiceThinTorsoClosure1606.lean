import ReplayFourChoiceThinTorsoClosure1606

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso.Tests

#eval (observe 3 (pairedLevels 2 false), observe 3 (pairedLevels 2 true))
#eval (solveAfterTransport (pairedLevels 2 false), solveAfterTransport (pairedLevels 2 true))
#eval (solveCascade (pairedLevels 2 false), solveCascade (pairedLevels 2 true))
#eval observe 5 (pairedLevels 4 false)

