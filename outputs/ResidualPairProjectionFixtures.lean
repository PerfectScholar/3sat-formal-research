import ResidualNAEPairProjection
import ResidualPairGuardedCounts

namespace CanonicalResidual.PairProjection

open Cslib.Logic.PL
open NAEBlock

private def frame : CNF Nat := [[(2,true),(4,true)]]

#guard ¬ Admissible (encode shared.1) 0
#guard ¬ Admissible (encode shared.1) 1
#guard (project shared).length = 36
#guard (sharedProject shared).length = 6
#guard minimal (encode (sharedProject shared)) = sharedSummary
#guard minimal (encode (sharedProject separated)) = separatedSummary
#guard project (frame ++ shared.1,shared.2) = frame ++ project shared

private def source : CNF Nat := [[(2,true)],[(3,false)],[(4,true)]]

#guard (project (guarded source)).length = 81
#guard sharedProject (guarded source) = source
#guard sharedProject ([[ (0,true) ],[ (0,false) ]],(0,0)) = ([[]] : CNF Nat)

end CanonicalResidual.PairProjection
