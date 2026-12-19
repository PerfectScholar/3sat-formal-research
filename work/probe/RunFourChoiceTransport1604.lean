import ReplayFourChoiceTransport1604

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Tests
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Transport
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Transport.Tests

#eval (solveRecoded twistedTriangle, reduceFirst twistedTriangle, reduceFirst twistedWithBan)
#eval (exposedDomains twistedTriangle, exposedDomains twistedWithBan)
#eval (exposedDomains (twoCycles false), exposedDomains (twoCycles true))
#eval (reduceFirst (twoCycles false), reduceFirst (twoCycles true))

