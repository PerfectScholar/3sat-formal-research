import ResidualAffineDenialOrbitPairProjectionControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.Controls

/-- info: (none, false, true) -/
#guard_msgs in
#eval (PairClosure.run input,PairClosure.findSplit input,rejects input)

/-- info: (3, 3, true, 6) -/
#guard_msgs in
#eval let initial : State := (false,[])
  let left := tick input initial (0,1)
  let state := tick input left (0,2)
  (left.2.length,state.2.length-left.2.length,state.1,state.2.length)

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.Controls
