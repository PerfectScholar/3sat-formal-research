import ResidualHornSharedProductFactoredTransversalTriangleRankedMass
import ResidualHornSharedProductFactoredTransversalTriangleProjectedMassNative
import ResidualAffinePhaseMaskRankOneClosureNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem encEqn)
open AffineClauseVolume (Query encQuery)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 19000
set_option maxHeartbeats 2800000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev A := encOption encRatio
private abbrev B := encOption encBool

theorem relative_denominator_poly :
    ComputableInPolyTime (fun p : Equations × Equations => relativeDenominator p.1 p.2) (encPair G G) N :=
  binary_two_pow.comp ((length_list encEqn).comp AffineRelativeBasis.select_poly)

attribute [local irreducible] RankOneClosure.close projectedSurvival relativeDenominator in
theorem absorbed_survival_poly : ComputableInPolyTime absorbedSurvival encQuery A := by
  let T := encPair G encQuery
  let arguments := (fst G C).prod RankOneClosure.close_poly
  let remainder := snd G encQuery
  let consistent := XORSAT.computableInPolyTime_solve.comp remainder.fst'
  let scaleForBoard := relative_denominator_poly.comp ((fst G encQuery).prod remainder.fst')
  let exhausted := (listIsEmpty' R).comp remainder.snd'
  let full := (optionSome encRatio).comp ((const (encOut := N) 1).prod scaleForBoard)
  let input := fst T encRatio
  let ratio := snd T encRatio
  let scale := relative_denominator_poly.comp (input.fst'.prod input.snd'.fst')
  let scaledRatio := ratio.fst'.prod (binary_mul' scale ratio.snd')
  let measured := optionMapWithInput (f := fun (p : Equations × Query) (r : Ratio) =>
    (r.1,relativeDenominator p.1 p.2.1 * r.2)) (projected_survival_poly.comp remainder) scaledRatio
  exact ((consistent.ite (exhausted.ite full measured) (const (some (0,1)))).comp arguments).of_enc_eq (by
    intro q
    rw [absorbedSurvival]
    rfl)

attribute [local irreducible] absorbedSurvival projectedSurvival in
theorem ranked_survival_poly : ComputableInPolyTime rankedSurvival encQuery A := by
  let keep := (optionSome encRatio).comp (snd encQuery encRatio)
  exact (optionElimWithInput (body := fun (_ : Query) r => some r) absorbed_survival_poly
    projected_survival_poly keep).of_enc_eq (fun q => by
      unfold rankedSurvival
      cases absorbedSurvival q <;> rfl)

attribute [local irreducible] rankedSurvival solveWith XORSAT.solve in
theorem solve_ranked_poly : ComputableInPolyTime solveRanked encQuery B := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let result := snd encQuery encRatio
  let direct := optionMapWithInput (f := fun (_ : Query) (r : Ratio) => decide (0 < r.1))
    ranked_survival_poly (binary_lt' (const (encOut := N) 0) result.fst')
  let use := BinaryTorsoPath.Mixed.orElse_poly direct (solve_with_poly ranked_survival_poly)
  exact live.ite use (const (some false))

def solveRankedCNF (f : CNF Nat) : Option Bool :=
  (solveRanked (sourceBoard f)).orElse fun _ => solveProjectedCNF f

theorem solve_ranked_cnf_exact {f : CNF Nat} {out : Bool} (hit : solveRankedCNF f = some out) :
    out = true ↔ f.Satisfiable := by
  cases trial : solveRanked (sourceBoard f) with
  | none => exact solve_projected_cnf_exact (by simpa [solveRankedCNF,trial] using hit)
  | some v =>
    have eq : v = out := by simpa [solveRankedCNF,trial] using hit
    subst out
    exact (solve_ranked_exact trial).trans (source_board_sat f)

attribute [local irreducible] solveRanked sourceBoard solveProjectedCNF in
theorem solve_ranked_cnf_poly : ComputableInPolyTime solveRankedCNF C B :=
  BinaryTorsoPath.Mixed.orElse_poly (solve_ranked_poly.comp source_board_poly) solve_projected_cnf_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
