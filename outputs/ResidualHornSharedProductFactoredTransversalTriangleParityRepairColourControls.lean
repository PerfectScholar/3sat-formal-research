import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL
open AffineClauseVolume (Satisfiable)
open ColourApexFold (Colourable adjacent)
open ColourApexFold.SquareParityPadding (Loopless Scoped)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (key)

set_option maxRecDepth 38000
set_option maxHeartbeats 14000000

private def triangle : ColourGraph := ([0,1,2],[(0,1),(0,2),(1,2)])
private def completeFour : ColourGraph := ([0,1,2,3],[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])

private theorem complete_four_not_colourable : ¬ Colourable completeFour 3 := by
  rintro ⟨paint,proper⟩
  have listed (i : Fin 4) : i.val ∈ completeFour.1 := by fin_cases i <;> decide
  have connects (i j : Fin 4) (apart : i ≠ j) : adjacent completeFour i.val j.val = true := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (apart rfl).elim
  have inj : Function.Injective (fun i : Fin 4 => paint i.val) := by
    intro i j equal
    by_contra apart
    exact (proper _ (listed i) _ (listed j) (connects i j apart)) equal
  have bound := Fintype.card_le_of_injective _ inj
  simp at bound

private theorem four_scoped : Scoped completeFour := by
  intro e he
  simp only [completeFour,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [completeFour]

private theorem four_loopless : Loopless completeFour := by
  intro e he
  simp only [completeFour,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem raw_colour_controls_have_opposite_sat_answers :
    (rawColourQuery triangle).Satisfiable ∧ ¬ (rawColourQuery completeFour).Satisfiable := by
  refine ⟨⟨fun v => !([0,4,8].contains v),rfl⟩,?_⟩
  intro sat
  exact complete_four_not_colourable ((colour_query_exact four_scoped four_loopless).mp
    ((raw_colour_query_exact completeFour).mp sat))

#guard (rawColourQuery triangle).length == 21
#guard (rawColourQuery completeFour).length == 34
#guard repairReady (paritySource (rawColourQuery triangle))
#guard repairReady (paritySource (rawColourQuery completeFour))
#guard repairFrame (paritySource (rawColourQuery triangle)) == closedRepairFrame (paritySource (rawColourQuery triangle))
#guard repairFrame (paritySource (rawColourQuery completeFour)) == closedRepairFrame (paritySource (rawColourQuery completeFour))
#guard solvePureRepair (paritySource (rawColourQuery triangle)) == none
#guard solvePureRepair (paritySource (rawColourQuery completeFour)) == none
#guard solveSharedParity (paritySource (rawColourQuery triangle)) == none
#guard solveSharedParity (paritySource (rawColourQuery completeFour)) == none
#eval ((rawColourQuery triangle).length,(closedRepairFrame (paritySource (rawColourQuery triangle))).length,
  solvePureRepair (paritySource (rawColourQuery triangle)))
#eval ((rawColourQuery completeFour).length,(closedRepairFrame (paritySource (rawColourQuery completeFour))).length,
  solvePureRepair (paritySource (rawColourQuery completeFour)))

#print axioms colour_ready
#print axioms colour_pruning_fixed
#print axioms colour_frame_view
#print axioms colour_query_exact
#print axioms colour_frame_balanced
#print axioms colour_terminal_declines
#print axioms hard_image_closed
#print axioms hard_image_exact
#print axioms hard_image_poly
#print axioms colour_to_closed_defects
#print axioms three_sat_to_closed_defects
#print axioms closed_defects_npHard
#print axioms P_eq_NP_of_closed_defect_solver
#print axioms raw_colour_query_exact
#print axioms raw_colour_controls_have_opposite_sat_answers

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
