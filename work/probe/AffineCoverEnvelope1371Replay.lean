import ResidualAffineCoverEnvelopeControls

namespace CanonicalResidual.PhaseJoin.AffineCoverEnvelope

#eval [splitQuery,threeDenials true,threeDenials false,coveredPrefix true,coveredPrefix false].map fun q =>
  let pair := candidate q
  (pair.1.length,pair.2.length,crossing q pair.2,
    (compress q).map (fun b => (volume q.1 b,2^(budget b))),run q)

#eval (AffineCoverLeaf.runCNF AffineCoverLeaf.splitCNF,runCNF AffineCoverLeaf.splitCNF)

end CanonicalResidual.PhaseJoin.AffineCoverEnvelope

