import ResidualSeedAutarkyCompactBoundaryTablesPolarity
import ResidualSeedAutarkyCompactBoundaryTablesControls

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Polarity.Controls

open Cslib.Logic.PL
open Tables.Controls (cycle)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

set_option maxRecDepth 21000
set_option maxHeartbeats 4800000

def oppositeRows (n : Nat) : CNF Nat :=
  (List.range n).map fun i => [(i,false),((i+1)%n,false),((i+2)%n,false)]

def mixedCycle : CNF Nat := cycle 5 ++ oppositeRows 5

def pinnedCycle : CNF Nat := cycle 5 ++ [[(0,false)]]

def inconsistentCycle : CNF Nat := cycle 5 ++ [[(0,false)],[(0,true)]]

private def assignment (v : Nat) : Bool :=
  ([0,2,12] : List Nat).contains v || 16 ≤ v

theorem mixed_cycle_satisfiable : mixedCycle.Satisfiable :=
  ⟨assignment,by decide +kernel⟩

def scopesCycle : List (List Nat) := [[0,1,2],[1,2,3],[2,3,4],[3,4,0],[4,0,1]]

def positiveTables : CoverEliminate.Network := scopesCycle.map fun s =>
  CoverEliminate.tableOf 3 s (fun key => if key.isEmpty then 1 else 0)

def mixedTables : CoverEliminate.Network := scopesCycle.map fun s =>
  CoverEliminate.tableOf 3 s (fun key => if key.isEmpty || key.length == 3 then 1 else 0)

theorem same_scope_before_fixing :
    CoverEliminate.Scope.erase positiveTables = CoverEliminate.Scope.erase mixedTables := rfl

theorem positive_tables_lose_every_port :
    CoverEliminate.names (CoverEliminate.Polarity.compress positiveTables) = [] := by
  decide +kernel

theorem mixed_tables_keep_every_port :
    CoverEliminate.Scope.erase (CoverEliminate.Polarity.compress mixedTables) = scopesCycle := by
  decide +kernel

theorem mixed_tables_stall :
    order (CoverEliminate.Scope.erase (CoverEliminate.Polarity.compress mixedTables)) = none := by
  rw [mixed_tables_keep_every_port]
  rfl

#print axioms mixed_cycle_satisfiable
#print axioms same_scope_before_fixing
#print axioms positive_tables_lose_every_port
#print axioms mixed_tables_keep_every_port
#print axioms mixed_tables_stall

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Polarity.Controls
