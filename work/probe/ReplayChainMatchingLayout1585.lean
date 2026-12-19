import ResidualChainMatchingLayout
import ResidualAffineEmptyThreePaddingPigeonhole

open Cslib.Logic.PL CanonicalResidual

set_option maxRecDepth 22000

#eval
  let raw := ((AffineEmptyThreeEncoding.Padding.family 7 6).relabel (fun v => 3*v+1)).reverse.map List.reverse
  let reduced := OrientedLinkBatch.Reduction.prepare raw
  let cleaned := ChainMatching.Layout.clean reduced
  let ready := ChainMatching.Layout.layout cleaned
  let ns := ChainMatching.network ready
  let ds := ChainMatching.demands ready
  (raw.length,reduced.length,cleaned.length,ns.1.length,ds.map List.length,
    ChainMatching.aligned ready ds,ChainMatching.Layout.run raw)
