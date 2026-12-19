import ResidualAffineSignalExteriorParityClosure

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut.Closure.Controls

open Cslib Cslib.Logic.PL PhaseJoin
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 17500
set_option maxHeartbeats 13000000

private def body (d : Nat) : State :=
  ([⟨[d,d+1,d+2],true⟩],
   [[(d,false),(0,true)],[(d+1,false),(1,true)],[(d+2,false),(2,true)]])

private def joined : State :=
  ([⟨[1,2],false⟩,⟨[3,4],false⟩], [[(1,true),(0,true)],[(3,true),(0,false)]])

private def wideFrame : CNF Nat := [[(0,false),(2,false)]]
private def wide : State := ((body 3).1,(body 3).2 ++ wideFrame)

theorem joined_reduction_counts : live joined = 5 ∧
    (advance 1 joined).map live = some 3 := by decide +kernel

theorem joined_requires_multiple_reductions :
    close 1 joined = ([],[]) := by decide +kernel

theorem wider_projection_remains_fixed :
    (ProjectedPins.run (wideFrame,6) [0,1,2]).map List.length = some 6 ∧ close 2 wide = wide := by decide +kernel

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut.Closure.Controls
