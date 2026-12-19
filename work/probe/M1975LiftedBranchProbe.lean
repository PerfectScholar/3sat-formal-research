import ResidualCyclicWindowAffineLiftedBranchControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LiftedBranch.Controls (info widerHole sameClauseCount fixedBoundary doubled)
open ThreeBitBranch.Controls (allButZero holeSide)

def main : IO Unit := do
  let direct := info allButZero holeSide
  let lifted := (LiftedBranch.offer 0 allButZero holeSide).map fun s => (s.1.length,s.2.length,LiftedBranch.weight s)
  let low := LiftedBranch.solveResidual 0 allButZero
  let outcome := LiftedBranch.solveResidual 1 allButZero
  IO.println s!"seven words = {repr (direct,lifted,low,outcome)}"
  let indirect := info widerHole holeSide
  let wide := (LiftedBranch.offer 0 widerHole holeSide).map fun s => (s.1.length,s.2.length,LiftedBranch.weight s)
  IO.println s!"nonsingleton seven words = {repr (indirect,wide)}"
  unless direct == some (true,2) && lifted.isSome && low == none && outcome == some true &&
      indirect == some (false,2) && wide.isSome do
    throw (IO.userError "unexpected reuse of the two private slots")
  for bad in [false,true] do
    let s := sameClauseCount bad
    let old := (ThreeBitBranch.offer 0 s [0,1,2]).isSome
    let move := (LiftedBranch.offer 0 s [0,1,2]).map fun u => (u.2.length,LiftedBranch.weight u)
    let answer := LiftedBranch.solveResidual 0 s
    IO.println s!"equal clauses {bad} = {repr (s.2.length,LiftedBranch.weight s,old,move,answer)}"
    unless !old && move == some (6,10) && answer == some (!bad) do
      throw (IO.userError "unexpected active-name descent")
    let forced := fixedBoundary bad
    let step := (LiftedBranch.pick 0 forced).map fun u => (u.1.length,u.2.length,(BranchClosure.names u).length)
    let decided := LiftedBranch.solveResidual 1 forced
    IO.println s!"fixed boundary {bad} = {repr (step,decided)}"
    unless step == some (1,if bad then 5 else 4,5) && decided == some (!bad) do
      throw (IO.userError "unexpected lifted boundary decision")
  let first := LiftedBranch.tick 0 (BranchClosure.start doubled)
  let second := LiftedBranch.tick 0 first
  let w₀ := LiftedBranch.weight doubled
  let w₁ := LiftedBranch.weight first.1
  let w₂ := LiftedBranch.weight second.1
  IO.println s!"two successive moves = {repr (w₀,w₁,w₂)}"
  unless w₂ < w₁ && w₁ < w₀ do
    throw (IO.userError "expected two strict descents")
