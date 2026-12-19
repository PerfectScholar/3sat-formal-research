import ResidualSeedAutarkyCompactBoundaryTablesAffine
import ResidualSeedAutarkyCompactBoundaryTablesClosureControls

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Affine.Controls

open Cslib.Logic.PL Cslib.Complexity
open Tables.Closure.Controls (plane evenRows)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

set_option maxRecDepth 26000
set_option maxHeartbeats 6300000

def aliasSource : CNF Nat :=
  evenRows (0,2,3) ++ evenRows (1,2,3) ++ [[(0,true),(1,true),(4,true)]]

def aliasTables : CoverEliminate.Network := CoverEliminate.Stabilizer.merged (Closure.pack aliasSource)

def correctionArities (ts : CoverEliminate.Network) : List Nat :=
  ((CoverEliminate.AffineFrame.corrections ts).filter (fun t => !t.1.isEmpty)).map fun t => t.1.length

theorem alias_removes_a_port : correctionArities aliasTables = [2] := by
  decide +kernel

theorem alias_has_no_fixed_port :
    (CoverEliminate.names aliasTables).all (fun v =>
      let tape := CoverEliminate.AffineFrame.prepare aliasTables
      AffineSharedElimination.Update.accepts tape [CoverEliminate.Stabilizer.fixed v false] &&
      AffineSharedElimination.Update.accepts tape [CoverEliminate.Stabilizer.fixed v true]) = true := by
  decide +kernel

def ternaryTables : CoverEliminate.Network := Closure.pack [[(0,true),(1,true),(2,true)]]

theorem full_ternary_support_remains : correctionArities ternaryTables = [3] := by
  decide +kernel

def mixedPlane : CNF Nat :=
  plane ++ evenRows (100,102,103) ++ evenRows (101,104,105) ++ [[(0,true),(100,true),(101,true)]]

def impossiblePlane : CNF Nat := plane ++ [[(0,true)]]

#print axioms alias_removes_a_port
#print axioms alias_has_no_fixed_port
#print axioms full_ternary_support_remains

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Affine.Controls
