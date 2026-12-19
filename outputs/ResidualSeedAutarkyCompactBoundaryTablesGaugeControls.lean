import ResidualSeedAutarkyCompactBoundaryTablesGauge
import ResidualSeedAutarkyCompactBoundaryTablesPolarityControls

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Gauge.Controls

open Cslib.Logic.PL
open Tables.Controls (bridge marker cycle)
open Tables.Polarity.Controls (oppositeRows scopesCycle positiveTables)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

set_option maxRecDepth 27000
set_option maxHeartbeats 5500000

def split : CoverEliminate.Network :=
  positiveTables ++ (scopesCycle.map fun s =>
    CoverEliminate.tableOf 3 s (fun key => if key.length == 3 then 1 else 0))

theorem no_anchors_before_grouping : CoverEliminate.Stabilizer.anchors split = [] := by
  decide +kernel

theorem one_anchor_after_grouping :
    (CoverEliminate.Stabilizer.anchors (CoverEliminate.Stabilizer.merged split)).length = 1 := by
  decide +kernel

theorem anchored_five_fits :
    (order (CoverEliminate.Scope.erase
      (CoverEliminate.Stabilizer.reduce (CoverEliminate.Stabilizer.merged split)))).isSome = true := by
  decide +kernel

def mixed (n : Nat) : CNF Nat := cycle n ++ oppositeRows n

def triples : List (Nat × Nat × Nat) :=
  (List.range 6).flatMap fun x => (List.range 6).flatMap fun y =>
    ((List.range 6).filter fun z => decide (x < y ∧ y < z ∧ x < 3 ∧ 3 ≤ z)).map fun z => (x,y,z)

def wideSource : CNF Nat :=
  (triples.zipIdx.flatMap fun p => bridge p.1.1 p.1.2.1 p.1.2.2 (10+p.2)) ++
  (triples.map fun p => [(p.1,false),(p.2.1,false),(p.2.2,false)]) ++
  (List.range 6).flatMap (marker 100)

theorem wide_source_satisfiable : wideSource.Satisfiable :=
  ⟨fun v => decide (v < 3 ∨ 100 ≤ v),by decide +kernel⟩

#print axioms no_anchors_before_grouping
#print axioms one_anchor_after_grouping
#print axioms anchored_five_fits
#print axioms wide_source_satisfiable

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Gauge.Controls
