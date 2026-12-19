import ResidualOrientedLinkBatch
import ResidualAffineEmptyThreePaddingPigeonhole

open Cslib.Logic.PL CanonicalResidual
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls (pigeonhole)

set_option maxRecDepth 22000

#eval
  let raw := ((AffineEmptyThreeEncoding.Padding.family 7 6).relabel (fun v => 3*v+1)).reverse.map List.reverse
  let paired := CompanionCollapse.collapse raw
  let jobs := OrientedLinkBatch.selected paired
  let linked := OrientedLinkBatch.reduce paired
  let middle := CompanionCollapse.collapse linked
  let reduced := CompanionCollapse.collapse middle
  let intended := (pigeonhole 7 6).relabel (fun v => 12*v+1)
  let labels := ThreeLiteralClosure.alphabet (intended ++ reduced)
  let target := intended.map (ThreeLiteralClosure.ordered labels)
  let actual := reduced.map (ThreeLiteralClosure.ordered labels)
  let keptAll := target.all actual.contains
  let extras := (actual.filter fun r => !(target.contains r))
  let unitCovered := extras.all fun r => target.any fun s => (s.length == 1) && s.all r.contains
  (raw.length,paired.length,jobs.length,linked.length,middle.length,reduced.length,keptAll,extras.length,unitCovered)
