import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornProbeNative
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornControls

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge adjacent adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped Loopless)

set_option maxRecDepth 17500
set_option maxHeartbeats 6200000
attribute [local irreducible] HornSAT.solve board

def noCommonEdge (g : ColourGraph) : Bool :=
  g.2.all fun e => g.1.all fun x => !(adjacent g x e.1 && adjacent g x e.2)

private def graphFacts (g : ColourGraph) (n : Nat) : Bool :=
  let tag := n.unpair
  let p := tag.2.unpair
  if tag.1 = 0 then p.1 == p.2 else adjacent g p.1 p.2

private theorem graph_eq {g : ColourGraph} {u v : Nat} : graphFacts g (atom false u v) = true ↔ u = v := by
  simp [graphFacts,atom,Nat.unpair_pair]

private theorem graph_diff {g : ColourGraph} {u v : Nat} :
    graphFacts g (atom true u v) = true ↔ adjacent g u v = true := by
  simp [graphFacts,atom,Nat.unpair_pair]

theorem triangle_free_board_accepts {g : ColourGraph} (simple : Loopless g)
    (free : noCommonEdge g = true) : HornSAT.solve (board g) = true := by
  apply (HornSAT.solve_eq_true_iff _).mpr
  refine ⟨board_horn g,graphFacts g,(board_exact g _).mpr ?_⟩
  intro r used premise
  simp only [rules,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter] at used
  rcases used with initial | edge | symmetry | chain | star
  · obtain ⟨v,_,h⟩ := initial
    simp only [factsAt,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact graph_eq.mpr rfl
    · have loop := graph_diff.mp (premise _ List.mem_cons_self)
      rcases adjacent_iff.mp loop with bad | bad <;> exact (simple _ bad rfl).elim
  · obtain ⟨⟨u,v⟩,edge,h⟩ := edge
    simp only [across,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact graph_diff.mpr (adjacent_iff.mpr (Or.inl edge))
    · exact graph_diff.mpr (adjacent_iff.mpr (Or.inr edge))
  · obtain ⟨⟨u,v⟩,_,h⟩ := symmetry
    simp only [symmetric,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact graph_eq.mpr (graph_eq.mp (premise _ List.mem_cons_self)).symm
    · exact graph_diff.mpr ((ColourApexFold.adjacent_symm g _ _).trans
        (graph_diff.mp (premise _ List.mem_cons_self)))
  · obtain ⟨⟨u,v,w⟩,_,h⟩ := chain
    simp only [tripleRules,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · have first := graph_eq.mp (premise _ List.mem_cons_self)
      exact graph_eq.mpr (first.trans (graph_eq.mp
        (premise _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · have first := graph_eq.mp (premise _ List.mem_cons_self)
      exact graph_diff.mpr (first.symm ▸ graph_diff.mp
        (premise _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · obtain ⟨⟨u,v,w⟩,⟨_,centre⟩,rfl⟩ := star
    obtain ⟨x,live,first,second,_⟩ := has_star_exact.mp centre
    have bad := graph_diff.mp (premise _ List.mem_cons_self)
    rcases adjacent_iff.mp bad with forward | backward
    · have h := List.all_eq_true.mp (List.all_eq_true.mp free (u,v) forward) x live
      simp [first,second] at h
    · have h := List.all_eq_true.mp (List.all_eq_true.mp free (v,u) backward) x live
      simp [first,second] at h

private def groetzsch : ColourGraph :=
  ([0,1,2,3,4,5,6,7,8,9,10],
    [(0,1),(0,4),(0,6),(0,9),(1,2),(1,5),(1,7),(2,3),(2,6),(2,8),
      (3,4),(3,7),(3,9),(4,5),(4,8),(5,10),(6,10),(7,10),(8,10),(9,10)])

private theorem groetzsch_loopless : Loopless groetzsch := by
  intro e used
  simp only [groetzsch,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem groetzsch_base_horn_accepts : HornSAT.solve (board groetzsch) = true :=
  triangle_free_board_accepts groetzsch_loopless (by decide +kernel)

private theorem board_diff_symm {g : ColourGraph} {a : Nat → Bool} (model : (board g).eval a = true)
    {u v : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1)
    (different : a (atom true u v) = true) : a (atom true v u) = true := by
  have used : ([atom true u v],some (atom true v u)) ∈ rules g :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨(u,v),mem_pairs.mpr ⟨List.mem_dedup.mpr hu,List.mem_dedup.mpr hv⟩,
        by simp [symmetric]⟩)))
  exact (board_exact g a).mp model _ used (by simpa using different)

private theorem detected_edge {a : Nat → Bool} (model : (board groetzsch).eval a = true)
    {u v : Nat} (hu : u ∈ groetzsch.1) (hv : v ∈ groetzsch.1)
    (edge : adjacent groetzsch u v = true) : a (atom true u v) = true := by
  rcases adjacent_iff.mp edge with forward | backward
  · exact board_edge_fact model forward
  · exact board_diff_symm model hv hu (board_edge_fact model backward)

theorem probe_0_apex_fails : HornSAT.solve (negateTest (board groetzsch) (true,(0,10))) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,σ,trial⟩ := (HornSAT.solve_eq_true_iff _).mp yes
  have views := negate_eval.mp trial
  have model := views.2
  have e0_10 : σ (atom false 0 10) = true := views.1
  have e10_0 : σ (atom false 10 0) = true := board_same_symm model (by decide) (by decide) e0_10
  have d0_1 : σ (atom true 0 1) = true := detected_edge model (by decide) (by decide) (by decide)
  have d10_1 : σ (atom true 10 1) = true := board_transfer_diff model (by decide) (by decide) (by decide) e10_0 d0_1
  have d1_10 : σ (atom true 1 10) = true := board_diff_symm model (by decide) (by decide) d10_1
  have d0_4 : σ (atom true 0 4) = true := detected_edge model (by decide) (by decide) (by decide)
  have d10_4 : σ (atom true 10 4) = true := board_transfer_diff model (by decide) (by decide) (by decide) e10_0 d0_4
  have e1_4 : σ (atom false 1 4) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d1_10 d10_4
  have d4_8 : σ (atom true 4 8) = true := detected_edge model (by decide) (by decide) (by decide)
  have d1_8 : σ (atom true 1 8) = true := board_transfer_diff model (by decide) (by decide) (by decide) e1_4 d4_8
  have d10_8 : σ (atom true 10 8) = true := detected_edge model (by decide) (by decide) (by decide)
  have d0_8 : σ (atom true 0 8) = true := board_transfer_diff model (by decide) (by decide) (by decide) e0_10 d10_8
  have d8_0 : σ (atom true 8 0) = true := board_diff_symm model (by decide) (by decide) d0_8
  have d10_5 : σ (atom true 10 5) = true := detected_edge model (by decide) (by decide) (by decide)
  have d0_5 : σ (atom true 0 5) = true := board_transfer_diff model (by decide) (by decide) (by decide) e0_10 d10_5
  have e8_5 : σ (atom false 8 5) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d8_0 d0_5
  have d5_0 : σ (atom true 5 0) = true := board_diff_symm model (by decide) (by decide) d0_5
  have d10_7 : σ (atom true 10 7) = true := detected_edge model (by decide) (by decide) (by decide)
  have d0_7 : σ (atom true 0 7) = true := board_transfer_diff model (by decide) (by decide) (by decide) e0_10 d10_7
  have e5_7 : σ (atom false 5 7) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d5_0 d0_7
  have d7_3 : σ (atom true 7 3) = true := detected_edge model (by decide) (by decide) (by decide)
  have d5_3 : σ (atom true 5 3) = true := board_transfer_diff model (by decide) (by decide) (by decide) e5_7 d7_3
  have d8_3 : σ (atom true 8 3) = true := board_transfer_diff model (by decide) (by decide) (by decide) e8_5 d5_3
  have e1_3 : σ (atom false 1 3) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d1_8 d8_3
  have d4_3 : σ (atom true 4 3) = true := detected_edge model (by decide) (by decide) (by decide)
  have d1_3 : σ (atom true 1 3) = true := board_transfer_diff model (by decide) (by decide) (by decide) e1_4 d4_3
  have d3_1 : σ (atom true 3 1) = true := board_diff_symm model (by decide) (by decide) d1_3
  have d1_1 : σ (atom true 1 1) = true := board_transfer_diff model (by decide) (by decide) (by decide) e1_3 d3_1
  rw [board_no_self_diff model (by decide : 1 ∈ groetzsch.1)] at d1_1
  cases d1_1

theorem probe_2_apex_fails : HornSAT.solve (negateTest (board groetzsch) (true,(2,10))) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,σ,trial⟩ := (HornSAT.solve_eq_true_iff _).mp yes
  have views := negate_eval.mp trial
  have model := views.2
  have e2_10 : σ (atom false 2 10) = true := views.1
  have e10_2 : σ (atom false 10 2) = true := board_same_symm model (by decide) (by decide) e2_10
  have d2_1 : σ (atom true 2 1) = true := detected_edge model (by decide) (by decide) (by decide)
  have d10_1 : σ (atom true 10 1) = true := board_transfer_diff model (by decide) (by decide) (by decide) e10_2 d2_1
  have d1_10 : σ (atom true 1 10) = true := board_diff_symm model (by decide) (by decide) d10_1
  have d2_3 : σ (atom true 2 3) = true := detected_edge model (by decide) (by decide) (by decide)
  have d10_3 : σ (atom true 10 3) = true := board_transfer_diff model (by decide) (by decide) (by decide) e10_2 d2_3
  have e1_3 : σ (atom false 1 3) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d1_10 d10_3
  have d3_9 : σ (atom true 3 9) = true := detected_edge model (by decide) (by decide) (by decide)
  have d1_9 : σ (atom true 1 9) = true := board_transfer_diff model (by decide) (by decide) (by decide) e1_3 d3_9
  have d10_9 : σ (atom true 10 9) = true := detected_edge model (by decide) (by decide) (by decide)
  have d2_9 : σ (atom true 2 9) = true := board_transfer_diff model (by decide) (by decide) (by decide) e2_10 d10_9
  have d9_2 : σ (atom true 9 2) = true := board_diff_symm model (by decide) (by decide) d2_9
  have d10_7 : σ (atom true 10 7) = true := detected_edge model (by decide) (by decide) (by decide)
  have d2_7 : σ (atom true 2 7) = true := board_transfer_diff model (by decide) (by decide) (by decide) e2_10 d10_7
  have e9_7 : σ (atom false 9 7) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d9_2 d2_7
  have d7_2 : σ (atom true 7 2) = true := board_diff_symm model (by decide) (by decide) d2_7
  have d10_5 : σ (atom true 10 5) = true := detected_edge model (by decide) (by decide) (by decide)
  have d2_5 : σ (atom true 2 5) = true := board_transfer_diff model (by decide) (by decide) (by decide) e2_10 d10_5
  have e7_5 : σ (atom false 7 5) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d7_2 d2_5
  have d5_4 : σ (atom true 5 4) = true := detected_edge model (by decide) (by decide) (by decide)
  have d7_4 : σ (atom true 7 4) = true := board_transfer_diff model (by decide) (by decide) (by decide) e7_5 d5_4
  have d9_4 : σ (atom true 9 4) = true := board_transfer_diff model (by decide) (by decide) (by decide) e9_7 d7_4
  have e1_4 : σ (atom false 1 4) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d1_9 d9_4
  have d3_4 : σ (atom true 3 4) = true := detected_edge model (by decide) (by decide) (by decide)
  have d1_4 : σ (atom true 1 4) = true := board_transfer_diff model (by decide) (by decide) (by decide) e1_3 d3_4
  have d4_1 : σ (atom true 4 1) = true := board_diff_symm model (by decide) (by decide) d1_4
  have d1_1 : σ (atom true 1 1) = true := board_transfer_diff model (by decide) (by decide) (by decide) e1_4 d4_1
  rw [board_no_self_diff model (by decide : 1 ∈ groetzsch.1)] at d1_1
  cases d1_1

private theorem forced_unit_if_probe_failed {g : ColourGraph} {t : Test}
    (listed : t ∈ targets g) (failed : HornSAT.solve (negateTest (board g) t) = false)
    (survives : HornSAT.solve (finish g) = true) : t ∈ learned (setup g) := by
  let p := setup g
  have extendedFailed : HornSAT.solve (negateTest (finish g) t) = false := by
    apply Bool.eq_false_iff.mpr
    intro pass
    obtain ⟨_,σ,good⟩ := (HornSAT.solve_eq_true_iff _).mp pass
    obtain ⟨unit,both⟩ := negate_eval.mp good
    have base : (board g).eval σ = true := (formula_eval.mp both).1
    have yes := (HornSAT.solve_eq_true_iff _).mpr
      ⟨negate_horn (board_horn g) t,σ,negate_eval.mpr ⟨unit,base⟩⟩
    rw [failed] at yes
    cases yes
  have stable : advance p (learned p) = learned p := learned_fixed p
  have grows : t ∈ advance p (learned p) := by
    change t ∈ (if HornSAT.solve (finish g) then
      (targets g).filter (acceptsFact (finish g) (learned p)) else learned p)
    rw [ite_eq_left survives]
    exact List.mem_filter.mpr ⟨listed,by simp [acceptsFact,extendedFailed]⟩
  exact stable ▸ grows

private theorem target_at {g : ColourGraph} {u v : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1) :
    (true,(u,v)) ∈ targets g := by
  apply List.mem_dedup.mpr
  apply List.mem_flatMap.mpr
  exact ⟨(u,v),mem_pairs.mpr ⟨List.mem_dedup.mpr hu,List.mem_dedup.mpr hv⟩,by simp⟩

theorem groetzsch_final_refutes : HornSAT.solve (finish groetzsch) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepts
  have unitA := forced_unit_if_probe_failed (target_at (by decide : 0 ∈ groetzsch.1) (by decide : 10 ∈ groetzsch.1))
    probe_0_apex_fails accepts
  have unitB := forced_unit_if_probe_failed (target_at (by decide : 2 ∈ groetzsch.1) (by decide : 10 ∈ groetzsch.1))
    probe_2_apex_fails accepts
  obtain ⟨_,σ,valid⟩ := (HornSAT.solve_eq_true_iff _).mp accepts
  have views := (formula_eval (s := (setup groetzsch,learned (setup groetzsch)))).mp valid
  have model := views.1
  have d0_10 : σ (atom true 0 10) = true := views.2 _ unitA
  have d2_10 : σ (atom true 2 10) = true := views.2 _ unitB
  have d10_2 : σ (atom true 10 2) = true := board_diff_symm model (by decide) (by decide) d2_10
  have e0_2 : σ (atom false 0 2) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d0_10 d10_2
  have d2_8 : σ (atom true 2 8) = true := detected_edge model (by decide) (by decide) (by decide)
  have d0_8 : σ (atom true 0 8) = true := board_transfer_diff model (by decide) (by decide) (by decide) e0_2 d2_8
  have d8_0 : σ (atom true 8 0) = true := board_diff_symm model (by decide) (by decide) d0_8
  have d2_3 : σ (atom true 2 3) = true := detected_edge model (by decide) (by decide) (by decide)
  have d0_3 : σ (atom true 0 3) = true := board_transfer_diff model (by decide) (by decide) (by decide) e0_2 d2_3
  have e8_3 : σ (atom false 8 3) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d8_0 d0_3
  have d3_0 : σ (atom true 3 0) = true := board_diff_symm model (by decide) (by decide) d0_3
  have e3_10 : σ (atom false 3 10) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d3_0 d0_10
  have d10_8 : σ (atom true 10 8) = true := detected_edge model (by decide) (by decide) (by decide)
  have d3_8 : σ (atom true 3 8) = true := board_transfer_diff model (by decide) (by decide) (by decide) e3_10 d10_8
  have d8_8 : σ (atom true 8 8) = true := board_transfer_diff model (by decide) (by decide) (by decide) e8_3 d3_8
  rw [board_no_self_diff model (by decide : 8 ∈ groetzsch.1)] at d8_8
  cases d8_8

theorem groetzsch_new_refutes : reduce groetzsch = none := by
  simp only [reduce,groetzsch_final_refutes,Bool.false_eq_true,ite_false]

private theorem groetzsch_scope : Scoped groetzsch := by
  intro e used
  simp only [groetzsch,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem groetzsch_incident : Incident groetzsch := by
  intro x used
  simp only [groetzsch,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0,1),by decide,Or.inl rfl⟩
  · exact ⟨(0,1),by decide,Or.inr rfl⟩
  · exact ⟨(1,2),by decide,Or.inr rfl⟩
  · exact ⟨(2,3),by decide,Or.inr rfl⟩
  · exact ⟨(0,4),by decide,Or.inr rfl⟩
  · exact ⟨(1,5),by decide,Or.inr rfl⟩
  · exact ⟨(0,6),by decide,Or.inr rfl⟩
  · exact ⟨(1,7),by decide,Or.inr rfl⟩
  · exact ⟨(2,8),by decide,Or.inr rfl⟩
  · exact ⟨(0,9),by decide,Or.inr rfl⟩
  · exact ⟨(5,10),by decide,Or.inr rfl⟩

private theorem raw_rejects_with_probes (cap : Nat) {f : CNF Nat} {g : ColourGraph}
    (read : readColourGraph (paritySource f) = some g) (refuted : reduce g = none) :
    solveCNF cap f = some false := by
  rw [solveCNF,read,Option.bind_some,solveGraph,refuted]
  rfl

attribute [local irreducible] solveCNF solveGraph reduce in
theorem groetzsch_raw_refutes : solveCNF 1 (rawColourQuery groetzsch) = some false := by
  have read : readColourGraph (paritySource (rawColourQuery groetzsch)) = some groetzsch := by
    rw [raw_colour_source_exact groetzsch_incident,read_colour_recovers groetzsch_scope groetzsch_loopless]
    rfl
  exact raw_rejects_with_probes 1 read groetzsch_new_refutes

#print axioms learned_fact_sound
#print axioms rounds_sound
#print axioms advance_includes
#print axioms learned_fixed
#print axioms finish_models
#print axioms transfer_exact
#print axioms solve_cnf_exact
#print axioms advance_poly
#print axioms learned_poly
#print axioms finish_poly
#print axioms solve_cnf_poly
#print axioms triangle_free_board_accepts
#print axioms groetzsch_base_horn_accepts
#print axioms probe_0_apex_fails
#print axioms probe_2_apex_fails
#print axioms groetzsch_final_refutes
#print axioms groetzsch_raw_refutes

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe
