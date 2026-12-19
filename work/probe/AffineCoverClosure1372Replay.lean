import ResidualAffineCoverClosureControls
import ResidualAffineCoverClosureSolve

namespace CanonicalResidual.PhaseJoin.AffineCoverClosure

#eval [false,true].map fun b =>
  let q := cascade b
  let (h,final) := prepare q
  (h.length,(advance (h,q.2)).2.length,final.2.length,AffineCoverEnvelope.run q,
    (compress q).isSome,run q)

#eval [PairEraseSemantic.emptyCube,PairEraseSemantic.liveCube].map fun f =>
  let q := cube f
  ((close q).1.length,(close q).2.length)

end CanonicalResidual.PhaseJoin.AffineCoverClosure

