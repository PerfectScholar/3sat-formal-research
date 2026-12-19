
import BicliqueSelective
import BicliqueAutoControls

namespace CanonicalResidual.Coverage.BicliqueAuto.Selective

open Cslib.Logic.PL

def triangle : CNF Nat :=
  [[(18,false),(19,false)],[(19,false),(20,false)],[(18,false),(20,false)]]

def mixedExample : CNF Nat := K33.formula ++ triangle

theorem full_repair_rejects_mixture : (BicliqueAuto.make mixedExample).isNone = true := by decide +native

theorem selective_keeps_triangle : (make mixedExample).map
    (fun g => triangle.all g.contains && (g.length == 42)) = some true := by decide +native

end CanonicalResidual.Coverage.BicliqueAuto.Selective

#print axioms CanonicalResidual.Coverage.BicliqueAuto.Selective.selective_keeps_triangle
