import ResidualProbeSharedSeedPairCoverTriangleInteractionNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.TriangleInteraction

private def ring : Edges := triangle 0
private def hot : List Wire := hardWires ring
private def cold : List Wire := ring.map fun e => (false,e)

theorem ring_same_triangle_interiors :
    boundary hot = boundary cold ∧
      Pivot.drop (graphFrom 0 hot) (boundary hot) = Pivot.drop (graphFrom 0 cold) (boundary cold) := by
  decide +kernel

theorem equal_single_prices_opposite_joint (e : Nat × Nat) :
    blockPrice (true,e) true true = blockPrice (false,e) true true ∧
      blockPrice (true,e) false true = blockPrice (false,e) false true ∧
      blockPrice (true,e) true false = blockPrice (false,e) true false ∧
      blockPrice (true,e) false false = 3 ∧ blockPrice (false,e) false false = 2 := by
  simp [blockPrice]

theorem ring_compilation :
    compile (graphFrom 0 hot,7) = some (ring,1) ∧
      compile (graphFrom 0 cold,7) = some ([],1) := by
  exact ⟨hard_image_round_trip (ring,1),by rw [compile_graph]; rfl⟩

theorem ring_opposite_budget :
    solveCompressed (graphFrom 0 hot,7) = false ∧
      solveCompressed (graphFrom 0 cold,7) = true ∧ solveCompressed (graphFrom 0 hot,8) = true := by
  have low : ¬ Tie.FixedPoint.within (ring,1) := by
    intro yes
    have bound := (Pendant.within_cost (triangle_exact 0) 1).mp yes
    omega
  have there : Tie.FixedPoint.within (ring,2) := (Pendant.within_cost (triangle_exact 0) 2).mpr le_rfl
  refine ⟨Bool.eq_false_iff.mpr ?_,?_,?_⟩
  · intro wrong
    exact low ((compile_exact ring_compilation.1).mpr ((solve_compressed_exact _).mp wrong))
  · exact (solve_compressed_exact _).mpr ((compile_exact ring_compilation.2).mp
      ⟨∅,by simp [edgeCover],by simp⟩)
  · exact (solve_compressed_exact _).mpr ((compile_exact (hard_image_round_trip (ring,2))).mp there)

private theorem bipartite_when_covered {q p : SearchQuery} (found : compile q = some p)
    (bi : Bipartite p.1) (yes : Tie.FixedPoint.within p) : solveBipartite q = some true := by
  have available := (bipartite_answer_domain p).mpr bi
  cases answer : bipartiteAnswer p with
  | none => simp [answer] at available
  | some b =>
    have result := (bipartite_answer_exact answer).mpr yes
    simp [solveBipartite,found,answer,result]

theorem neutral_ring_decided : solveBipartite (graphFrom 0 cold,7) = some true := by
  apply bipartite_when_covered ring_compilation.2
  · exact ⟨fun _ => false,by simp⟩
  · exact ⟨∅,by simp [edgeCover],by simp⟩

private theorem not_bipartite_ring : ¬ Bipartite ring := by
  rintro ⟨colors,good⟩
  have a : colors 1 ≠ colors 2 := good (1,2) (by decide +kernel)
  have b : colors 2 ≠ colors 3 := good (2,3) (by decide +kernel)
  have c : colors 3 ≠ colors 1 := good (3,1) (by decide +kernel)
  cases x : colors 1 <;> cases y : colors 2 <;> cases z : colors 3 <;> simp_all

theorem hot_ring_declined : solveBipartite (graphFrom 0 hot,7) = none := by
  have none := (pair_minimum_none ring).mpr not_bipartite_ring
  simp [solveBipartite,ring_compilation.1,bipartiteAnswer,none]

theorem coupled_bipartite_path_decided :
    solveBipartite (hardImage ([(1,2),(2,3)],1)) = some true := by
  apply bipartite_when_covered (hard_image_round_trip _)
  · refine ⟨fun x => x == 2,?_⟩
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> decide
  · refine ⟨{2},?_,by simp⟩
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> simp

theorem incomplete_block_declined : compile (([(0,1)] : Edges),1) = none := by decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.TriangleInteraction
