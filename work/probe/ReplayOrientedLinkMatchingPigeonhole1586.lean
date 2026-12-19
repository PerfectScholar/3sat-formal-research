import ResidualOrientedLinkMatching
import ResidualAffineEmptyThreePaddingPigeonhole

open Cslib.Logic.PL CanonicalResidual
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 22000

#eval
  let raw := ((AffineEmptyThreeEncoding.Padding.family 7 6).relabel (fun v => 3*v+1)).reverse.map List.reverse
  let paired := CompanionCollapse.collapse raw
  let ready := Matching.prepare raw
  (raw.length,(proposed paired).length,(selected paired).length,(Matching.jobs paired).length,
    ready.length,Matching.run raw)
