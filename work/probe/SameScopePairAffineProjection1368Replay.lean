import ResidualSameScopePairAffineProjectionControls

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection

#eval extract fixtureBlock

#eval [false,true].map fun x => fromCNF ((fixtureFrame,PairBoundary.wideFormula),fixtureContext x)

#eval (extract asymmetric).isSome

#eval fromCNF ((fixtureFrame,PairBoundary.wideFormula),[⟨[0],false⟩])

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection

