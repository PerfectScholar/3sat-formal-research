import ResidualSameScopeBinaryLeafControls

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.Leaf

open Cslib.Logic.PL

#eval [chain,NAE.fano ++ pendant,almostFano ++ pendant].map fun f =>
  let fixed := close (tables f)
  let core := peel fixed
  (fixed.length,core.length,solveClosed fixed,solvePrepared fixed)

#eval runRecovered (PairEraseSemantic.guarded chain)

end CanonicalResidual.SameScopeTrim.BinaryClosure.Leaf

