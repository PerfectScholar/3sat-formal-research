import ResidualHornSharedProductFactoredTransversalTriangleParityRepairPure
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairPruningNative
import ResidualSignedChoiceHallCoverageAnchorNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineClauseVolume (Query Satisfiable encQuery)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching (demands_poly)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
  (decidePrepared decidePrepared_exact decidePrepared_poly)

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encQuery
private abbrev O := encOption B

theorem repair_frame_poly : ComputableInPolyTime repairFrame Q C := by
  have positive : ComputableInPolyTime positiveRepairRow R R :=
    map ((fst N B).prod (const (encOut := B) true))
  exact listAppend' (demands_poly.comp reflected_board_poly) ((map positive).comp repair_core_poly)

theorem closed_repair_frame_poly : ComputableInPolyTime closedRepairFrame Q C :=
  PureSweep.prepare_poly.comp repair_frame_poly

def solvePureRepair (q : Query) : Option Bool :=
  if repairReady q then decidePrepared (closedRepairFrame q) else none

theorem solve_pure_repair_exact {q : Query} {b : Bool} (found : solvePureRepair q = some b) :
    b = true ↔ Satisfiable q := by
  by_cases ready : repairReady q = true
  · have localHit : decidePrepared (closedRepairFrame q) = some b := by
      simpa [solvePureRepair,ready] using found
    exact (decidePrepared_exact localHit).trans (closed_repair_frame_exact ready)
  · simp [solvePureRepair,ready] at found

theorem solve_pure_repair_poly : ComputableInPolyTime solvePureRepair Q O :=
  repair_ready_poly.ite (decidePrepared_poly.comp closed_repair_frame_poly) (const none)

def solvePureRepairCNF (f : CNF Nat) : Option Bool :=
  (solvePureRepair (paritySource f)).orElse fun _ => solveSharedParityCNF f

theorem solve_pure_repair_cnf_exact {f : CNF Nat} {out : Bool}
    (hit : solvePureRepairCNF f = some out) : out = true ↔ f.Satisfiable := by
  cases trial : solvePureRepair (paritySource f) with
  | none => exact solve_shared_parity_cnf_exact (by simpa [solvePureRepairCNF,trial] using hit)
  | some v =>
    have eq : v = out := by simpa [solvePureRepairCNF,trial] using hit
    subst out
    exact (solve_pure_repair_exact trial).trans (parity_source_sat f)

attribute [local irreducible] solvePureRepair paritySource solveSharedParityCNF in
theorem solve_pure_repair_cnf_poly : ComputableInPolyTime solvePureRepairCNF C O :=
  BinaryTorsoPath.Mixed.orElse_poly (solve_pure_repair_poly.comp parity_source_poly) solve_shared_parity_cnf_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
