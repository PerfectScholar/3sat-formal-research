import ResidualPhaseChoiceMatchingFeedback
import ResidualPhaseChoiceMatchingMessagesControls

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingFeedback.Controls

open MatchingComponents (piece)
open MatchingMessages (Packet answers ready)

set_option maxHeartbeats 5400000
set_option maxRecDepth 12500

private def portal : Domain := ([(0,true),(1,true)],5)

private def mixed : State :=
  let core := TwoSupport.Barrier.shiftedClique
  let survivor := offer portal (1,true)
  let pairs := (options core.1).flatMap fun a => [(survivor,a),(a,survivor)]
  (portal :: core.1,core.2 ++ pairs)

private def key : MatchingMessages.Key := (portal,[0,1,2,3,4])

private def packet : Packet := (key,answers mixed key)

private theorem surviving_query :
    piece (MatchingPivot.pin mixed (portal,(1,true))) key.2 = TwoSupport.Barrier.shiftedClique := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem rejected_query :
    MatchingPivot.attempt (piece (MatchingPivot.pin mixed (portal,(0,true))) key.2) = some false := by
  decide +kernel

theorem mixed_replies :
    answers mixed key = [((0,true),some false),((1,true),none)] := by
  have unknown : MatchingPivot.attempt TwoSupport.Barrier.shiftedClique = none := by
    simp [MatchingPivot.attempt,MatchingPivot.Controls.shifted_clique_matching_declines,
      MatchingPivot.Controls.shifted_clique_pivot_declines]
  rw [MatchingMessages.answers_exact]
  change [((0,true),MatchingPivot.attempt (piece (MatchingPivot.pin mixed (portal,(0,true))) key.2)),
    ((1,true),MatchingPivot.attempt (piece (MatchingPivot.pin mixed (portal,(1,true))) key.2))] = _
  rw [rejected_query,surviving_query,unknown]

theorem partial_reply_unlocks_pruning : ready mixed packet = false ∧ useful mixed packet = true := by
  have old : ready mixed packet = false := by
    simp [packet,ready,mixed_replies]
  refine ⟨old,?_⟩
  have removal : removes packet = true := by
    change ([(0,true),(1,true)].any (marked (key,answers mixed key))) = true
    rw [mixed_replies]
    decide +kernel
  simp [useful,old,removal]

theorem prunes_one_value_retains_region :
    reduce mixed packet = (([(1,true)],5) :: TwoSupport.Barrier.shiftedClique.1,mixed.2) := by
  have result : reduce mixed packet = prune mixed packet := by
    simp [reduce,partial_reply_unlocks_pruning.1]
  rw [result]
  have answered : packet = (key,[((0,true),some false),((1,true),none)]) :=
    congrArg (key,·) mixed_replies
  rw [answered]
  apply beq_iff_eq.mp
  decide +kernel

theorem same_unresolved_region_after_pruning :
    piece (MatchingPivot.pin (reduce mixed packet) (([(1,true)],5),(1,true))) key.2 =
      TwoSupport.Barrier.shiftedClique := by
  rw [prunes_one_value_retains_region]
  apply beq_iff_eq.mp
  decide +kernel

private theorem first_key : (MatchingMessages.keys mixed).head? = some key := by
  decide +kernel

theorem first_step_uses_partial_reply : advance mixed = reduce mixed packet := by
  have chosen : choose mixed = some packet := by
    have test : useful mixed (key,answers mixed key) = true := partial_reply_unlocks_pruning.2
    have first := first_key
    cases h : MatchingMessages.keys mixed with
    | nil => simp [h] at first
    | cons q tail =>
      have eq : q = key := by simpa [h] using first
      subst q
      simp [choose,h,test,packet]
  have live : emptyDomain mixed = false := by decide +kernel
  simp [advance,chosen,live]

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingFeedback.Controls
