import FourColumnMissingMatching

namespace CanonicalResidual.Coverage.FourColumnMissingMatching

open Cslib.Logic.PL ProjectionWidth SemanticSupport ConflictTransversal
open ConflictTransversal.ClassRelaxation ChoiceCapacity.Transversal.Deficit BundleSelection

set_option maxRecDepth 10000

def q : Input := labeled selective

#eval (selective.length,ConflictFanout.positiveCount selective,wellGrouped q)
#eval (List.range 8).map (fun k => within q k)
#eval let board := PairClosure.prepare (family q)
  if wellGrouped q then some (board.all PairClosure.passes,board.any PairClosure.Anchor.reject)
  else none

end CanonicalResidual.Coverage.FourColumnMissingMatching
