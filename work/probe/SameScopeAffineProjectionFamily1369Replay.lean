import ResidualSameScopeAffineProjectionFamilyControls

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family

open Cslib.Logic.PL
open PairEraseSemantic (emptyCube liveCube)

private def fixtureCount (ds : Denials) : Nat :=
  (words.filter fun w =>
    let a := fun v => if v = 0 then false else value [1,2,3] w v
    ds.all fun d => !(d.all fun e => decide (e.Holds a))).length

#eval [emptyCube,liveCube].map fun f =>
  let ds := encode f
  (ds.length,allIndividual ds,allExtracted f,fixtureCount ds,fixtureCount (compileFamily f))

#eval (decode (encode emptyCube) == shift emptyCube,decode (encode liveCube) == shift liveCube)

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family

