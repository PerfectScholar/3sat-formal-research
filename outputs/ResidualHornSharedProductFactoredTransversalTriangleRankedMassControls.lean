import ResidualHornSharedProductFactoredTransversalTriangleRankedMassNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 38000
set_option maxHeartbeats 22000000

private def visibleParity : Equations := [⟨[0,1,2,3,4],true⟩]
private def fiveUnits : CNF Nat := [[(0,true)],[(1,true)],[(2,true)],[(3,true)],[(4,true)]]

theorem five_visible_pins_contribute_only_four_independent_equations :
    solveProjected (visibleParity,fiveUnits) = none ∧
    (RankOneClosure.close (visibleParity,fiveUnits)).2 = [] ∧
    relativeDenominator visibleParity (RankOneClosure.close (visibleParity,fiveUnits)).1 = 16 ∧
    absorbedSurvival (visibleParity,fiveUnits) = some (1,16) ∧
    solveRanked (visibleParity,fiveUnits) = some true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private def binaryRemainder : CNF Nat := [[(5,true),(6,true)]]
private def mixed : Query := (visibleParity,fiveUnits ++ binaryRemainder)

theorem rank_scale_composes_with_a_nonaffine_remainder :
    projectedSurvival mixed = none ∧
    (RankOneClosure.close mixed).2 = binaryRemainder ∧
    ((absorbedSurvival mixed).map fun r => decide (0 < r.2 ∧ 64*r.1 = 3*r.2)) = some true ∧
    solveRanked mixed = some true :=
  ⟨rfl,rfl,rfl,rfl⟩

private def chain : Query :=
  ([],[[(0,true)],[(0,false),(1,true)],[(1,false),(2,true)],[(3,true),(4,true)]])

theorem reinspection_recognizes_pins_enabled_by_preceding_absorptions :
    (RankOneClosure.step chain).2.length = 3 ∧
    (RankOneClosure.close chain).2 = [[(3,true),(4,true)]] ∧
    ((absorbedSurvival chain).map fun r => decide (0 < r.2 ∧ 32*r.1 = 3*r.2)) = some true :=
  ⟨rfl,rfl,rfl⟩

theorem closure_can_make_the_remaining_board_inconsistent :
    absorbedSurvival (visibleParity,fiveUnits ++ [[(4,false)]]) = some (0,1) ∧
    solveRanked (visibleParity,fiveUnits ++ [[(4,false)]]) = some false :=
  ⟨rfl,rfl⟩

private def pivot : Clause Nat := [(5,true),(6,true),(7,true)]
private def disjuncts : CNF Nat := (List.range 5).map fun x => [(x,true),(5,true),(6,true)]
private def source : CNF Nat :=
  AffineCertificate.rows (0,1,10,false) ++ AffineCertificate.rows (10,2,11,false) ++
    AffineCertificate.rows (11,3,4,true) ++ (pivot :: disjuncts)
private def slice : Query := (ConditionalMass.condition (sourceBoard source).1 pivot,disjuncts)

theorem raw_3sat_can_expose_relative_pins_only_after_conditioning :
    (source.all fun c => decide (c.length = 3)) = true ∧
    (sourceBoard source).2 = pivot :: disjuncts ∧
    (RankOneClosure.close (sourceBoard source)).2 = pivot :: disjuncts ∧
    projectedSurvival slice = none ∧
    ((absorbedSurvival slice).map fun r => decide (0 < r.2 ∧ 16*r.1 = r.2)) = some true ∧
    solveProjected (sourceBoard source) = none ∧
    solveWith rankedSurvival (sourceBoard source) = some true ∧
    solveRankedCNF source = some true := by decide +kernel

#eval solveProjectedCNF source

private def coupled : Query :=
  (visibleParity,(List.range 5).map fun x => [(x,true),(x+5,true)])

theorem genuinely_coupled_binary_clauses_can_still_be_undecided :
    RankOneClosure.close coupled = coupled ∧
    solveRanked coupled = none ∧ AffineClauseVolume.Satisfiable coupled := by
  refine ⟨rfl,rfl,fun v => decide (v = 0 ∨ 5 ≤ v),?_,rfl⟩
  intro row used
  have eq : row = ⟨[0,1,2,3,4],true⟩ := by simpa [coupled,visibleParity] using used
  subst row
  rfl

#print axioms closed_board_volume
#print axioms absorbed_when_closed_empty
#print axioms absorbed_survival_exact
#print axioms absorbed_survival_poly
#print axioms ranked_survival_exact
#print axioms solve_ranked_cnf_exact
#print axioms solve_ranked_cnf_poly
#print axioms five_visible_pins_contribute_only_four_independent_equations
#print axioms rank_scale_composes_with_a_nonaffine_remainder
#print axioms reinspection_recognizes_pins_enabled_by_preceding_absorptions
#print axioms closure_can_make_the_remaining_board_inconsistent
#print axioms raw_3sat_can_expose_relative_pins_only_after_conditioning
#print axioms genuinely_coupled_binary_clauses_can_still_be_undecided

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
