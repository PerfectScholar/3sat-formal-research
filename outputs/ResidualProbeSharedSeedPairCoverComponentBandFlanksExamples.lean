import ResidualProbeSharedSeedPairCoverComponentBandFlanksNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Flanks

open TwinQuotient (WeightedQuery weightedWithin readWeight)

set_option maxHeartbeats 1800000

private def left : Edges := [(0,0)]
private def right : Edges := [(1,1)]
private def weights : Edges := [(0,60),(1,60)]
private def rows : List Row := [(left,(0,90)),(right,(0,90))]
private def query : WeightedQuery := ((left++right,weights),112)

/-- A controlled partial oracle with one verifiable answer at the upper probe. -/
private def selective (q : WeightedQuery) : Option Bool :=
  if q.2 = 59 ∧ (q.1.1 = left ∨ q.1.1 = right) ∧ q.1.2 = weights then some false else none

private theorem loop_above_59 (i : Nat) (cost : readWeight weights i = 60) :
    ¬ weightedWithin (([(i,i)],weights),59) := by
  rintro ⟨s,hit,budget⟩
  have vertex : i ∈ s := (hit (i,i) (by simp)).elim id id
  have lower : readWeight weights i ≤ CoverPlateau.score weights s :=
    Finset.single_le_sum (f := readWeight weights) (fun _ _ => Nat.zero_le _) vertex
  change CoverPlateau.score weights s ≤ 59 at budget
  omega

theorem selective_sound : Sound selective := by
  rintro ⟨⟨g,w⟩,b⟩ v found
  unfold selective at found
  split at found
  · rename_i condition
    have hv := Option.some.inj found
    subst v
    change b = 59 ∧ (g = left ∨ g = right) ∧ w = weights at condition
    obtain ⟨rfl,component,rfl⟩ := condition
    constructor
    · exact fun bad => (Bool.false_ne_true bad).elim
    · intro accepted
      rcases component with rfl | rfl
      · exact (loop_above_59 0 rfl accepted).elim
      · exact (loop_above_59 1 rfl accepted).elim
  · contradiction

theorem two_kinds_of_silence :
    let pending := fun (_ : WeightedQuery) => (none : Option Bool)
    let old := totals rows
    probeAt query.2 (0,90) (otherBounds old (left,(0,90))) = 45 ∧
    selective ((left,weights),45) = pending ((left,weights),45) ∧
    selective ((right,weights),45) = pending ((right,weights),45) ∧
    updated (offers pending query rows) = rows ∧
    offers selective query rows = [(none,(left,(60,90))),(none,(right,(60,90)))] ∧
    settle 1 query (offers selective query rows) = some false := by
  have unchanged : updated (offers (fun _ => none) query rows) = rows := by decide +kernel
  have replied : offers selective query rows = [(none,(left,(60,90))),(none,(right,(60,90)))] := by
    decide +kernel
  have reduced : applyRows query [(left,(60,90)),(right,(60,90))] = some WeightedTwins.rejected := by
    decide +kernel
  have terminal : Closure.finish WeightedTwins.rejected = some false := by decide +kernel
  exact ⟨rfl,rfl,rfl,unchanged,replied,by simp [replied,settle,updated,reduced,continueWith,terminal]⟩

theorem repeated_primary_is_not_requeried :
    pick selective (left,weights) 59 (0,90) = none ∧
    pick selective (left,weights) 45 (0,90) = some (59,false) := by
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Flanks
