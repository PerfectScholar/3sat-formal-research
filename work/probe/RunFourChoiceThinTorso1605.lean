import ReplayFourChoiceThinTorso1605

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Transport
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso.Tests

#eval (reduceFirst (challenges false), reduceFirst (challenges true))
#eval (solveAfterTransport (challenges false), solveAfterTransport (challenges true))
#eval (menu (projected (challenges false)) 0, menu (projected (challenges true)) 0)
#eval ((menu (projected separated) 0).length, (menu (projected separated) 3).length,
  projected separated 0 3 (false,false) (true,false), projected separated 0 3 (false,false) (false,true))

