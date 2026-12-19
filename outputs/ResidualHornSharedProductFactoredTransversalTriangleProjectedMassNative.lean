import ResidualHornSharedProductFactoredTransversalTriangleProjectedMass
import ResidualHornSharedProductFactoredTransversalTriangleComponentDecisionNative
import ResidualAffineParityBoardProjectionNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineClauseVolume (Query encQuery)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection
  (projected_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev C := encCNF
private abbrev N := encNat
private abbrev V := encList N
private abbrev A := encOption encRatio
private abbrev B := encOption encBool

theorem project_formula_poly : ComputableInPolyTime projectFormula encQuery encQuery := by
  let cnf := snd G C
  let names := (CNF.computableInPolyTime_distinctVars N).comp cnf
  exact (projected_poly.comp ((fst G C).prod names)).prod cnf

theorem projected_survival_poly : ComputableInPolyTime projectedSurvival encQuery A :=
  quotient_poly.comp (project_formula_poly.comp prepared_poly)

abbrev solveProjected := solveWith projectedSurvival

theorem solve_projected_exact {q : Query} {out : Bool} (hit : solveProjected q = some out) :
    out = true ↔ AffineClauseVolume.Satisfiable q :=
  solve_with_exact projected_survival_exact hit

theorem solve_projected_poly : ComputableInPolyTime solveProjected encQuery B :=
  solve_with_poly projected_survival_poly

/-- Extract the affine constraints and discard their implied clauses. Keep the
    source names until a clause has been conditioned and its surviving reads are known. -/
def sourceBoard (f : CNF Nat) : Query :=
  AffineAbsorption.reduce (f,f.distinctVars)

theorem source_board_sat (f : CNF Nat) :
    AffineClauseVolume.Satisfiable (sourceBoard f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,board,ordinary⟩
    obtain ⟨b,_,valid⟩ := (AffineAbsorption.reduce_exact (f,f.distinctVars) a).mp ⟨board,ordinary⟩
    exact ⟨b,valid⟩
  · rintro ⟨a,valid⟩
    exact ⟨a,(AffineAbsorption.reduce_exact (f,f.distinctVars) a).mpr ⟨a,fun _ _ => rfl,valid⟩⟩

theorem source_board_poly : ComputableInPolyTime sourceBoard C encQuery :=
  AffineAbsorption.reduce_poly.comp (id'.prod (CNF.computableInPolyTime_distinctVars N))

def solveProjectedCNF (f : CNF Nat) : Option Bool :=
  (solveProjected (sourceBoard f)).orElse fun _ => solveCNF f

theorem solve_projected_cnf_exact {f : CNF Nat} {out : Bool} (hit : solveProjectedCNF f = some out) :
    out = true ↔ f.Satisfiable := by
  cases trial : solveProjected (sourceBoard f) with
  | none => exact solve_cnf_exact (by simpa [solveProjectedCNF,trial] using hit)
  | some v =>
    have eq : v = out := by simpa [solveProjectedCNF,trial] using hit
    subst out
    exact (solve_projected_exact trial).trans (source_board_sat f)

attribute [local irreducible] solveWith sourceBoard solveCNF in
theorem solve_projected_cnf_poly : ComputableInPolyTime solveProjectedCNF C B :=
  BinaryTorsoPath.Mixed.orElse_poly (solve_projected_poly.comp source_board_poly) solve_cnf_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
