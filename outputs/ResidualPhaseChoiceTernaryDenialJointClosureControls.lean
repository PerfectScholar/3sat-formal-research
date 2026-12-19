import ResidualPhaseChoiceTernaryDenialJointClosure
import ResidualPhaseChoiceTernaryDenialClosureControls

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Controls

open BinaryAffine (Lit)
open Ternary (Entry)

set_option maxHeartbeats 8500000
set_option maxRecDepth 14500

private abbrev source := Closure.Controls.exampleState
private def bit (k : Nat) : Lit := (k,true)
private def atBit (i k : Nat) : Choice := (i,bit k)
private def gateA : Domain := ([bit 0,bit 1],2)
private def gateB : Domain := ([bit 0,bit 1],3)
private def witnessRow : Domain := ([bit 0,bit 1,bit 2,bit 3],5)
private def target : Entry := (atBit 0 0,atBit 1 0,atBit 3 0)
private def cut : MatchingPairFeedback.Boundary := (gateB,witnessRow)
private def edge (k : Nat) : Edge := (atBit 3 0,atBit 5 k)
private def p : Plan := (source.1,[target])
private def initial : Stage := (source.2,[target])
private def feedback := pairStage p initial

attribute [local irreducible] MatchingRefutationStore.sweep

private theorem source_unique : Unique source := by
  change [4,5,0,1,2,3,6,7,8].Nodup
  decide +kernel

private theorem expanded_initial : expanded p initial = source := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem paired_here : feedback = MatchingRefutationStore.sweep source := by
  unfold feedback pairStage
  rw [expanded_initial]

theorem triple_pass_on_its_own_declines :
    Closure.advance (source,[target]) [target] = [target] := by
  have same : Closure.context (source,[target]) [target] = source := expanded_initial
  have no : MatchingRefutationStore.trial source.2 (query source target) = false :=
    Closure.Controls.second_query_initially_declines
  have single : Closure.queries source [target] = [query source target] := by simp [Closure.queries]
  have empty : Closure.reasons source [target] = [] := by
    unfold Closure.reasons
    rw [single]
    change MatchingRefutationStore.visit source.2 [] (query source target) = []
    simp [MatchingRefutationStore.visit,MatchingRefutationStore.recalled,no]
  rw [Closure.advance,same]
  unfold Closure.refineBank
  dsimp only
  rw [empty]
  simp [MatchingRefutationStore.recalled]

private theorem cut_live : cut ∈ MatchingPairFeedback.boundaries source := by decide +kernel

private theorem viable_edge {k : Nat} (which : k = 0 ∨ k = 1) :
    edge k ∈ MatchingPairFeedback.pairs source.2 cut := by
  rcases which with rfl | rfl <;> decide +kernel

private theorem conditional_gate_empty {k : Nat} (which : k = 0 ∨ k = 1) :
    MatchingPairFeedback.restrictRow source.2 (edge k) gateA = ([],2) := by
  rcases which with rfl | rfl <;> (apply beq_iff_eq.mp; decide +kernel)

private theorem request_with_empty_gate {k : Nat} (which : k = 0 ∨ k = 1) :
    ∃ q, (edge k,q) ∈ MatchingRefutationStore.requests source ∧ (([],2) : Domain) ∈ q := by
  let rest := MatchingPairFeedback.exterior source cut
  have remains : gateA ∈ rest.1 := by decide +kernel
  obtain ⟨ns,nsLive,located⟩ := MatchingComponents.row_covered remains
  let region := MatchingComponents.piece rest ns
  have regionLive : region ∈ MatchingPairFeedback.pieces source cut := List.mem_map_of_mem nsLive
  have within : gateA ∈ region.1 := MatchingComponents.piece_mem.mpr ⟨remains,located⟩
  let q := MatchingPairFeedback.query source.2 region (edge k)
  have ask : (edge k,q) ∈ MatchingRefutationStore.requests source :=
    List.mem_flatMap.mpr ⟨cut,cut_live,List.mem_flatMap.mpr
      ⟨region,regionLive,List.mem_map_of_mem (viable_edge which)⟩⟩
  have present : MatchingPairFeedback.restrictRow source.2 (edge k) gateA ∈ q := List.mem_map_of_mem within
  exact ⟨q,ask,by simpa only [conditional_gate_empty which] using present⟩

theorem pair_sweep_removes_gate_support {k : Nat} (which : k = 0 ∨ k = 1) :
    edge k ∉ feedback.1.2 := by
  obtain ⟨q,asked,empty⟩ := request_with_empty_gate which
  have listed : q ∈ MatchingRefutationStore.catalogue (MatchingRefutationStore.requests source) :=
    List.mem_dedup.mpr (List.mem_map_of_mem (f := Prod.snd) asked)
  have unique := MatchingRefutationStore.request_catalogue_unique source_unique listed
  have hall := MatchingRelaxation.refutes_empty_row unique empty rfl
  have trial : MatchingRefutationStore.trial source.2 q = true := by
    simp [MatchingRefutationStore.trial,hall]
  rw [paired_here]
  exact MatchingRefutationStore.sweep_drops_refuted_request asked trial

private theorem pair_still_blocks_last_two :
    allowed feedback.1.2 (atBit 0 0) (atBit 5 2) = false ∧
      allowed feedback.1.2 (atBit 1 0) (atBit 5 3) = false := by
  have sub : feedback.1.2.Sublist source.2 := by
    rw [paired_here]
    exact MatchingRefutationStore.sweep_rel_sublist _
  have no2 : allowed source.2 (atBit 0 0) (atBit 5 2) = false := by decide +kernel
  have no3 : allowed source.2 (atBit 1 0) (atBit 5 3) = false := by decide +kernel
  refine ⟨Bool.eq_false_iff.mpr (fun h => ?_),Bool.eq_false_iff.mpr (fun h => ?_)⟩
  · exact Bool.false_ne_true (no2.symm.trans (allowed_sublist sub h))
  · exact Bool.false_ne_true (no3.symm.trans (allowed_sublist sub h))

private theorem pair_rules_out_first_two {k : Nat} (which : k = 0 ∨ k = 1) :
    allowed feedback.1.2 (atBit 3 0) (atBit 5 k) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact pair_sweep_removes_gate_support which (List.contains_iff_mem.mp ((Bool.and_eq_true_iff.mp yes).1))

theorem pair_feedback_empties_ternary_query : (([],5) : Domain) ∈ query feedback.1 target := by
  have live : witnessRow ∈ feedback.1.1 := by
    rw [paired_here,MatchingRefutationStore.sweep_rows]
    decide +kernel
  have kept : witnessRow ∈ feedback.1.1.filter (outside target) :=
    List.mem_filter.mpr ⟨live,by decide +kernel⟩
  have blocked0 := pair_rules_out_first_two (k := 0) (Or.inl rfl)
  have blocked1 := pair_rules_out_first_two (k := 1) (Or.inr rfl)
  have blocked2 := pair_still_blocks_last_two.1
  have blocked3 := pair_still_blocks_last_two.2
  have narrowed : constrain feedback.1.2 target witnessRow = ([],5) := by
    change (([bit 0,bit 1,bit 2,bit 3].filter fun x => allowed feedback.1.2 (atBit 0 0) (5,x) &&
      allowed feedback.1.2 (atBit 1 0) (5,x) && allowed feedback.1.2 (atBit 3 0) (5,x)),5) = _
    have a : allowed feedback.1.2 (atBit 3 0) (5,bit 0) = false := blocked0
    have b : allowed feedback.1.2 (atBit 3 0) (5,bit 1) = false := blocked1
    have c : allowed feedback.1.2 (atBit 0 0) (5,bit 2) = false := blocked2
    have d : allowed feedback.1.2 (atBit 1 0) (5,bit 3) = false := blocked3
    simp [a,b,c,d]
  rw [← narrowed]
  exact List.mem_map_of_mem kept

theorem joint_round_learns_triple :
    (advance p initial).2 = [] := by
  let q := query feedback.1 target
  have well : Unique feedback.1 := by
    rw [paired_here]
    exact (MatchingRefutationStore.sweep_exact source_unique).1
  have unique := query_unique well target
  have hall := MatchingRelaxation.refutes_empty_row unique pair_feedback_empties_ternary_query rfl
  have replied : MatchingRefutationStore.trial feedback.1.2 q = true := by
    simp [MatchingRefutationStore.trial,q,hall]
  have listed : q ∈ Closure.queries feedback.1 [target] :=
    List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_singleton_self _))
  have recalled : MatchingRefutationStore.recalled (newReasons feedback [target]) q = true :=
    MatchingRefutationStore.harvest_replays_trial _ listed replied
  have hit : MatchingRefutationStore.recalled (newReasons feedback [target]) (query feedback.1 target) = true := recalled
  change keepTriples feedback [target] = []
  simp [keepTriples,hit]

theorem joint_round_keeps_both_pair_exclusions :
    edge 0 ∉ (advance p initial).1 ∧ edge 1 ∉ (advance p initial).1 := by
  exact ⟨fun h => pair_sweep_removes_gate_support (Or.inl rfl) (List.contains_iff_mem.mp (List.mem_filter.mp h).2),
    fun h => pair_sweep_removes_gate_support (Or.inr rfl) (List.contains_iff_mem.mp (List.mem_filter.mp h).2)⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Controls
