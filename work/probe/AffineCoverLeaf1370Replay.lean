import ResidualAffineCoverLeafControls

namespace CanonicalResidual.PhaseJoin.AffineCoverLeaf

private abbrev encFamily := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

#eval [full,half,shiftedParity,([],encFamily overlapCNF),([],encFamily splitCNF)].map fun q =>
  let st := sweep q
  (q.2.length,st.1.2.length,total (budget q) q.1 st.2,2^(budget q),run q)

#eval (runCNF overlapCNF,runCNF splitCNF)

end CanonicalResidual.PhaseJoin.AffineCoverLeaf

