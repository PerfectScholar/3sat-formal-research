import ResidualProjectedPinsSharedOracleNative

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

private def scaffold : CNF Nat :=
  [[(0,false),(2,true)],[(1,false),(5,true)],[(3,true),(7,true)],
   [(4,true),(7,true)],[(6,true),(7,true)]]

private def packets : List (List Nat) := [[4,5,6],[1,2,3],[0]]

#eval show IO Unit from do
  let start ← IO.monoMsNow
  let old := packets.map (fun ns => (ProjectedPins.run (scaffold,4) ns).map List.length)
  IO.println s!"old = {repr old}"
  let stop ← IO.monoMsNow
  IO.println s!"old ms = {stop-start}"
  let start ← IO.monoMsNow
  let oracle := GuardImplicationTable.build scaffold
  let fast := packets.map (fun ns => (ProjectedPins.Shared.run (oracle,4) ns).map List.length)
  IO.println s!"shared = {repr fast}"
  let stop ← IO.monoMsNow
  IO.println s!"shared ms = {stop-start}"
