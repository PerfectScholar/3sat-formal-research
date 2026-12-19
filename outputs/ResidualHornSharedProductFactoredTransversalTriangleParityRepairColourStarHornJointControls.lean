import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointNative
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornShortCyclesRun
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornProbeControls

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge Proper ShortCycleFree adjacent adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped Loopless)
open ColourApexFold.TwoPortProjection.Discovery (neighbours mem_neighbours)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)
open ShortCycles (newEquality reads reads_same reads_diff reads_board moved joined inPair)

set_option maxRecDepth 17500
set_option maxHeartbeats 6500000
attribute [local irreducible] HornSAT.solve board

private def witness : ColourGraph :=
  (List.range 14,
    [(0,7),(0,11),(0,12),(1,3),(1,8),(1,13),(2,4),(2,7),(2,9),(2,10),(3,10),(3,11),
      (4,5),(5,6),(5,8),(5,11),(6,10),(6,12),(6,13),(7,13),(8,9),(9,12)])

private def firstTest : Test := (false,(0,4))
private def secondTest : Test := (false,(1,2))

private theorem witness_scope : Scoped witness := by
  have check : witness.2.all (fun e => witness.1.contains e.1 && witness.1.contains e.2) = true := by decide +kernel
  intro e used
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check e used)
  exact ⟨List.contains_iff_mem.mp both.1,List.contains_iff_mem.mp both.2⟩

private theorem witness_loopless : Loopless witness := by
  have check : witness.2.all (fun e => e.1 != e.2) = true := by decide +kernel
  intro e used
  exact bne_iff_ne.mp (List.all_eq_true.mp check e used)

private theorem live_pair {a b : Nat} (edge : adjacent witness a b = true) :
    a ∈ witness.1 ∧ b ∈ witness.1 := by
  rcases adjacent_iff.mp edge with forward | backward
  · exact witness_scope _ forward
  · exact (witness_scope _ backward).symm

private def neighbourhoodTable : List (Nat × List Nat) :=
  [(0,[7,11,12]),(1,[3,8,13]),(2,[4,7,9,10]),(3,[1,10,11]),(4,[2,5]),(5,[4,6,8,11]),
   (6,[5,10,12,13]),(7,[0,2,13]),(8,[1,5,9]),(9,[2,8,12]),(10,[2,3,6]),
   (11,[0,3,5]),(12,[0,6,9]),(13,[1,6,7])]

private theorem table_exact : (witness.1.map fun v => (v,neighbours witness v)) = neighbourhoodTable := by decide +kernel

private theorem common_bound {u v : Nat} (hu : u ∈ witness.1) (hv : v ∈ witness.1) (apart : u ≠ v) :
    ((neighbours witness u).filter (neighbours witness v).contains).length ≤ 1 := by
  have check : neighbourhoodTable.all (fun p => neighbourhoodTable.all (fun q =>
      (p.1 == q.1) || decide ((p.2.filter q.2.contains).length ≤ 1))) = true := by decide +kernel
  have member {x : Nat} (live : x ∈ witness.1) : (x,neighbours witness x) ∈ neighbourhoodTable :=
    table_exact ▸ List.mem_map_of_mem live
  have test := List.all_eq_true.mp (List.all_eq_true.mp check _ (member hu)) _ (member hv)
  exact of_decide_eq_true ((Bool.or_eq_true_iff.mp test).resolve_left (fun equal => apart (beq_iff_eq.mp equal)))

theorem witness_short_cycle_free : ShortCycleFree witness := by
  refine ⟨witness_loopless,?_,?_⟩
  · intro a b c ab bc ca
    have noTriangle : Probe.noCommonEdge witness = true := by decide +kernel
    have hc := (live_pair bc).2
    have cb := (ColourApexFold.adjacent_symm witness c b).trans bc
    have notBoth {u v : Nat} (edge : (u,v) ∈ witness.2) : (!(adjacent witness c u && adjacent witness c v)) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp noTriangle _ edge) _ hc
    rcases adjacent_iff.mp ab with forward | backward
    · have h := notBoth forward
      simp [ca,cb] at h
    · have h := notBoth backward
      simp [ca,cb] at h
  · intro a b c d ac bd ab bc cd da
    have hu := (live_pair ab).1
    have hc := (live_pair bc).2
    have upper := common_bound hu hc ac
    have distinct {x y : Nat} (h : adjacent witness x y = true) : y ≠ x := by
      intro equal
      subst y
      rcases adjacent_iff.mp h with loop | loop <;> exact witness_loopless _ loop rfl
    have good {x : Nat} (edgeA : adjacent witness a x = true) (edgeC : adjacent witness c x = true) :
        x ∈ (neighbours witness a).filter (neighbours witness c).contains := by
      have first := mem_neighbours.mpr ⟨(live_pair edgeA).2,distinct edgeA,edgeA⟩
      have second := mem_neighbours.mpr ⟨(live_pair edgeC).2,distinct edgeC,edgeC⟩
      exact List.mem_filter.mpr ⟨first,List.contains_iff_mem.mpr second⟩
    have nearB := good ab ((ColourApexFold.adjacent_symm witness c b).trans bc)
    have nearD := good ((ColourApexFold.adjacent_symm witness a d).trans da) cd
    have unique : ([b,d] : List Nat).Nodup := by simp [bd]
    have lower : ([b,d] : List Nat).length ≤ ((neighbours witness a).filter (neighbours witness c).contains).length :=
      List.Nodup.length_le_of_subset unique (by
        intro y listed
        simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
        rcases listed with rfl | rfl <;> assumption)
    simp only [List.length_cons,List.length_nil] at lower
    omega

private theorem board_diff_symm {g : ColourGraph} {a : Nat → Bool} (model : (board g).eval a = true)
    {u v : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1)
    (different : a (atom true u v) = true) : a (atom true v u) = true := by
  have used : ([atom true u v],some (atom true v u)) ∈ rules g :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨(u,v),mem_pairs.mpr ⟨List.mem_dedup.mpr hu,List.mem_dedup.mpr hv⟩,
        by simp [symmetric]⟩)))
  exact (board_exact g a).mp model _ used (by simpa using different)

private theorem detected_edge {a : Nat → Bool} (model : (board witness).eval a = true)
    {u v : Nat} (edge : adjacent witness u v = true) : a (atom true u v) = true := by
  rcases adjacent_iff.mp edge with forward | backward
  · exact board_edge_fact model forward
  · have both := live_pair edge
    exact board_diff_symm model both.2 both.1 (board_edge_fact model backward)


theorem witness_joint_refutes : rejects (board witness) (firstTest,secondTest) = true := by
  have impossible : HornSAT.solve (trial (board witness) (firstTest,secondTest)) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_,σ,test⟩ := (HornSAT.solve_eq_true_iff _).mp yes
    have views := trial_exact.mp test
    have model := views.2.2
    have e1_2 : σ (atom false 1 2) = true := views.2.1
    have e2_1 : σ (atom false 2 1) = true := board_same_symm model (by decide) (by decide) e1_2
    have d1_13 : σ (atom true 1 13) = true := detected_edge model (by decide)
    have d2_13 : σ (atom true 2 13) = true := board_transfer_diff model (by decide) (by decide) (by decide) e2_1 d1_13
    have d13_2 : σ (atom true 13 2) = true := board_diff_symm model (by decide) (by decide) d2_13
    have e0_4 : σ (atom false 0 4) = true := views.1
    have d4_2 : σ (atom true 4 2) = true := detected_edge model (by decide)
    have d0_2 : σ (atom true 0 2) = true := board_transfer_diff model (by decide) (by decide) (by decide) e0_4 d4_2
    have d2_0 : σ (atom true 2 0) = true := board_diff_symm model (by decide) (by decide) d0_2
    have e13_0 : σ (atom false 13 0) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d13_2 d2_0
    have d4_5 : σ (atom true 4 5) = true := detected_edge model (by decide)
    have d0_5 : σ (atom true 0 5) = true := board_transfer_diff model (by decide) (by decide) (by decide) e0_4 d4_5
    have d13_5 : σ (atom true 13 5) = true := board_transfer_diff model (by decide) (by decide) (by decide) e13_0 d0_5
    have d5_13 : σ (atom true 5 13) = true := board_diff_symm model (by decide) (by decide) d13_5
    have d0_12 : σ (atom true 0 12) = true := detected_edge model (by decide)
    have d13_12 : σ (atom true 13 12) = true := board_transfer_diff model (by decide) (by decide) (by decide) e13_0 d0_12
    have e5_12 : σ (atom false 5 12) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d5_13 d13_12
    have d12_9 : σ (atom true 12 9) = true := detected_edge model (by decide)
    have d5_9 : σ (atom true 5 9) = true := board_transfer_diff model (by decide) (by decide) (by decide) e5_12 d12_9
    have d2_9 : σ (atom true 2 9) = true := detected_edge model (by decide)
    have d1_9 : σ (atom true 1 9) = true := board_transfer_diff model (by decide) (by decide) (by decide) e1_2 d2_9
    have d9_1 : σ (atom true 9 1) = true := board_diff_symm model (by decide) (by decide) d1_9
    have e5_1 : σ (atom false 5 1) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d5_9 d9_1
    have d2_10 : σ (atom true 2 10) = true := detected_edge model (by decide)
    have d1_10 : σ (atom true 1 10) = true := board_transfer_diff model (by decide) (by decide) (by decide) e1_2 d2_10
    have e4_0 : σ (atom false 4 0) = true := board_same_symm model (by decide) (by decide) e0_4
    have d0_11 : σ (atom true 0 11) = true := detected_edge model (by decide)
    have d4_11 : σ (atom true 4 11) = true := board_transfer_diff model (by decide) (by decide) (by decide) e4_0 d0_11
    have d11_4 : σ (atom true 11 4) = true := board_diff_symm model (by decide) (by decide) d4_11
    have e0_13 : σ (atom false 0 13) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d0_2 d2_13
    have d13_6 : σ (atom true 13 6) = true := detected_edge model (by decide)
    have d0_6 : σ (atom true 0 6) = true := board_transfer_diff model (by decide) (by decide) (by decide) e0_13 d13_6
    have d4_6 : σ (atom true 4 6) = true := board_transfer_diff model (by decide) (by decide) (by decide) e4_0 d0_6
    have e11_6 : σ (atom false 11 6) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d11_4 d4_6
    have d6_10 : σ (atom true 6 10) = true := detected_edge model (by decide)
    have d11_10 : σ (atom true 11 10) = true := board_transfer_diff model (by decide) (by decide) (by decide) e11_6 d6_10
    have d10_11 : σ (atom true 10 11) = true := board_diff_symm model (by decide) (by decide) d11_10
    have e1_11 : σ (atom false 1 11) = true := board_star_equal model (by decide) (by decide) (by decide) (by decide) d1_10 d10_11
    have d11_5 : σ (atom true 11 5) = true := detected_edge model (by decide)
    have d1_5 : σ (atom true 1 5) = true := board_transfer_diff model (by decide) (by decide) (by decide) e1_11 d11_5
    have d5_5 : σ (atom true 5 5) = true := board_transfer_diff model (by decide) (by decide) (by decide) e5_1 d1_5
    rw [board_no_self_diff model (by decide : 5 ∈ witness.1)] at d5_5
    cases d5_5
  simp [rejects,impossible]

private theorem listed_test {g : ColourGraph} (kind : Bool) {u v : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1) :
    (kind,(u,v)) ∈ targets g := by
  apply List.mem_dedup.mpr
  refine List.mem_flatMap.mpr ⟨(u,v),mem_pairs.mpr ⟨List.mem_dedup.mpr hu,List.mem_dedup.mpr hv⟩,?_⟩
  cases kind <;> simp

private theorem listed_joint : (firstTest,secondTest) ∈ combinations (targets witness) :=
  mem_combinations.mpr ⟨listed_test false (by decide) (by decide),listed_test false (by decide) (by decide)⟩

theorem conditional_new_difference {σ : Nat → Bool} (ready : (compiled witness).eval σ = true)
    (known : σ (atom false 0 4) = true) : σ (atom true 1 2) = true :=
  compiled_carries_implication listed_joint witness_joint_refutes ready known

theorem witness_old_model_excluded :
    ∃ σ : Nat → Bool, (board witness).eval σ = true ∧ σ (atom false 0 4) = true ∧
      (compiled witness).eval σ = false := by
  let r := newEquality witness_short_cycle_free (e := (0,4)) (by decide)
  let σ := reads r
  have assumption : σ (atom false 0 4) = true :=
    (reads_same r 0 4).mpr (Or.inr ⟨Or.inl rfl,Or.inr rfl⟩)
  have missing : ¬ moved witness (0,4) 1 2 := by
    rintro ⟨u,v,hu,hv,edge⟩
    have su : 1 = u := hu.resolve_right (fun p => (by unfold inPair; decide : ¬ inPair (0,4) 1) p.1)
    have sv : 2 = v := hv.resolve_right (fun p => (by unfold inPair; decide : ¬ inPair (0,4) 2) p.1)
    subst u
    subst v
    exact (by unfold ShortCycles.Link; decide : ¬ ShortCycles.Link witness 1 2) edge
  refine ⟨σ,reads_board r,assumption,Bool.eq_false_iff.mpr ?_⟩
  intro improved
  exact missing ((reads_diff r 1 2).mp (conditional_new_difference improved assumption))

private def colourA : List Color := [0,0,1,1,0,1,0,2,2,0,2,2,1,1]
private def colourB : List Color := [0,0,0,1,2,1,0,1,2,1,2,2,2,2]

private theorem paint_proper {table : List Color}
    (ok : witness.2.all (fun e => table.getD e.1 0 != table.getD e.2 0) = true) :
    Proper witness (fun u => table.getD u 0) := by
  intro u _ v _ edge
  rcases adjacent_iff.mp edge with forward | backward
  · exact bne_iff_ne.mp (List.all_eq_true.mp ok _ forward)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp ok _ backward)).symm

theorem witness_branches_individually_colourable :
    (∃ p : Nat → Color, Proper witness p ∧ p 0 = p 4) ∧
      (∃ p : Nat → Color, Proper witness p ∧ p 1 = p 2) :=
  ⟨⟨fun u => colourA.getD u 0,paint_proper (table := colourA) (by decide +kernel),rfl⟩,
   ⟨fun u => colourB.getD u 0,paint_proper (table := colourB) (by decide +kernel),rfl⟩⟩

#print axioms rejected_denial_already_entailed
#print axioms learned_implication_sound
#print axioms compiled_models
#print axioms compiled_carries_implication
#print axioms finish_models
#print axioms reduce_exact
#print axioms solve_cnf_exact
#print axioms combinations_poly
#print axioms compiled_poly
#print axioms solve_cnf_poly
#print axioms witness_short_cycle_free
#print axioms witness_joint_refutes
#print axioms conditional_new_difference
#print axioms witness_old_model_excluded
#print axioms witness_branches_individually_colourable

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint

