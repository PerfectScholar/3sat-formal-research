import BicliqueAutoControls
import BicliqueSelective
import ResidualChoiceBundleAnchorCapacityNative
import ResidualAffineCertificateNative

namespace CanonicalResidual.Coverage.FourColumnStarQuickRewrite

open Cslib.Logic.PL ProjectionWidth SemanticSupport ConflictTransversal
open ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit.BundleSelection

set_option maxRecDepth 5000

def f : CNF Nat := ChoiceHelly.forbidColors 0 1 false ++ ChoiceHelly.forbidColors 0 2 false ++
  (List.range 3).map ChoiceHelly.row

def g : CNF Nat := (BicliqueAuto.make f).getD []

#eval (BicliqueAuto.make f).map List.length
#eval (BicliqueAuto.Selective.make f).map List.length
#eval BicliqueAuto.make f == BicliqueAuto.Selective.make f
#eval (g.length, wellGrouped (labeled g), (pool (labeled g)).length)
#eval let cells := family (labeled g)
  let boards := PairClosure.prepare cells
  ((Support.normalize cells).all (fun a => !a.2.isEmpty),
    boards.all PairClosure.passes,boards.any PairClosure.Anchor.reject)

end CanonicalResidual.Coverage.FourColumnStarQuickRewrite
