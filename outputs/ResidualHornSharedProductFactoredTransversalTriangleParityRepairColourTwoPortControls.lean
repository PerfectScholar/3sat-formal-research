import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourTwoPortBounded

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount

open Cslib.Logic.PL
open ColourApexFold.TwoPortProjection (interior exterior)
open ColourApexFold.TwoPortProjection.Discovery (locate)

set_option maxRecDepth 30000
set_option maxHeartbeats 9000000

private def equalDiamond : List ColourApexFold.Edge :=
  [(2,3),(0,2),(0,3),(1,2),(1,3)]

private def compatible : ColourGraph :=
  ([0,1,2,3,4,5],equalDiamond ++ [(4,5),(0,4),(0,5),(1,4),(1,5)])

private def opposed : ColourGraph :=
  ([0,1,2,3,4,5,6],equalDiamond ++ [(5,6),(0,5),(0,6),(4,5),(4,6),(4,1)])

private def profile (g : ColourGraph) : Option Nat × Option Nat :=
  (boundedCount 3 (g,(0,1),true),boundedCount 3 (g,(0,1),false))

theorem same_port_equal_and_opposed_controls :
    profile (interior compatible (0,1) [2,3]) = (some 2,some 0) ∧
      profile (exterior compatible [2,3]) = (some 2,some 0) ∧
      profile (interior opposed (0,1) [2,3]) = (some 2,some 0) ∧
      profile (exterior opposed [2,3]) = (some 0,some 2) := by decide +kernel

theorem raw_two_port_controls :
    countColourTwoPortCNF 2 (boundedCount 3) (rawColourQuery compatible) = some 12 ∧
      solveBounded 2 3 (rawColourQuery compatible) = some true ∧
      countColourTwoPortCNF 2 (boundedCount 3) (rawColourQuery opposed) = some 0 ∧
      solveBounded 2 3 (rawColourQuery opposed) = some false ∧
      solveBounded 2 2 (rawColourQuery opposed) = none := by decide +kernel

theorem same_port_opposed_raw_unsat : ¬ (rawColourQuery opposed).Satisfiable := by
  intro satisfies
  have impossible := (solve_bounded_exact raw_two_port_controls.2.2.2.1).mpr satisfies
  cases impossible

#eval (locate 2 compatible,locate 2 opposed,
  profile (interior opposed (0,1) [2,3]),profile (exterior opposed [2,3]),
  countColourTwoPortCNF 2 (boundedCount 3) (rawColourQuery compatible),
  countColourTwoPortCNF 2 (boundedCount 3) (rawColourQuery opposed),
  solveBounded 2 2 (rawColourQuery opposed))

#print axioms pinned_split_count
#print axioms palette_phase_count
#print axioms phase_total_count
#print axioms two_port_count
#print axioms count_at_exact
#print axioms count_graph_exact
#print axioms count_colour_two_port_cnf_exact
#print axioms count_colour_two_port_cnf_poly
#print axioms bounded_count_exact
#print axioms bounded_count_poly
#print axioms solve_bounded_exact
#print axioms solve_bounded_poly
#print axioms same_port_equal_and_opposed_controls
#print axioms raw_two_port_controls
#print axioms same_port_opposed_raw_unsat

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount
