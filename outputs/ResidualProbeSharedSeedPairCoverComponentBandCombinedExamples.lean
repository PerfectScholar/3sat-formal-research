import ResidualProbeSharedSeedPairCoverComponentBandCombinedNative
import ResidualProbeSharedSeedPairCoverComponentBandFlanksReplay

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Combined

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open Repeated (State)

set_option maxHeartbeats 1600000

private def left : Edges := [(0,0)]
private def right : Edges := [(1,1)]
private def wages : Edges := [(0,55),(1,55)]
private def before : List Row := [(left,(0,90)),(right,(0,90))]
private def after : List Row := [(left,(31,90)),(right,(31,90))]
private def target : WeightedQuery := ((left++right,wages),80)

private def selective (q : WeightedQuery) : Option Bool :=
  if (q.2 = 30 ∨ q.2 = 49) ∧ (q.1.1 = left ∨ q.1.1 = right) ∧ q.1.2 = wages then some false else none

private theorem small_loop_rejected (i b : Nat) (cost : readWeight wages i = 55) (small : b < 55) :
    ¬ weightedWithin (([(i,i)],wages),b) := by
  rintro ⟨s,hit,budget⟩
  have member : i ∈ s := (hit (i,i) (by simp)).elim id id
  have lower : readWeight wages i ≤ CoverPlateau.score wages s :=
    Finset.single_le_sum (f := readWeight wages) (fun _ _ => Nat.zero_le _) member
  change CoverPlateau.score wages s ≤ b at budget
  omega

theorem selective_sound : Flanks.Sound selective := by
  rintro ⟨⟨g,w⟩,b⟩ v found
  unfold selective at found
  split at found
  · rename_i condition
    have hv := Option.some.inj found
    subst v
    change (b = 30 ∨ b = 49) ∧ (g = left ∨ g = right) ∧ w = wages at condition
    obtain ⟨cost,component,rfl⟩ := condition
    have small : b < 55 := by omega
    constructor
    · exact fun bad => (Bool.false_ne_true bad).elim
    · intro feasible
      rcases component with rfl | rfl
      · exact (small_loop_rejected 0 b rfl small feasible).elim
      · exact (small_loop_rejected 1 b rfl small feasible).elim
  · contradiction

private def modeledCentral (q : WeightedQuery) (s : State) : State :=
  let total := totals s.2
  let replies := s.2.map fun r =>
    let rest := otherBounds total r
    let trial := probeAt q.2 r.2 rest
    respond q.2 rest r trial (selective ((r.1,q.1.2),trial))
  (Repeated.mark q s.2 replies,updated replies)

theorem controlled_cross_round_rejection :
    modeledCentral target (none,before) = (some none,before) ∧
    settle 1 target (Flanks.offers selective target before) = none ∧
    advanceWith modeledCentral selective target (none,before) = (none,after) ∧
    advanceWith modeledCentral selective target (none,after) = (some (some false),after) ∧
    potential before = 26 ∧ potential after = 24 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def oldCycle : Edges := [(0,0),(2,2),(0,1),(1,2),(2,3),(3,4),(4,0)]
private def oldWeights : Edges := [(0,1),(1,1),(2,1),(3,1),(4,1)]
private def realQuery : WeightedQuery := ((oldCycle,oldWeights),2)
private def oldBands : List Row := [(oldCycle,(0,5))]
private def newBands : List Row := [(oldCycle,(2,5))]

attribute [local irreducible] ComponentBands.portfolio

theorem replay_carries_real_refinement :
    steps 1 0 realQuery 1 = (none,newBands) ∧
      potential newBands = 4 ∧ potential oldBands = 5 := by
  have central : Repeated.steps 1 0 realQuery 1 = (some none,oldBands) :=
    Flanks.first_round_really_stalls
  have replay : Repeated.run 1 0 realQuery = (some none,oldBands) ∧
      Flanks.offers (ComponentBands.portfolio 1 0) realQuery (Repeated.run 1 0 realQuery).2 =
        [(none,(oldCycle,(2,5)))] :=
    Flanks.flanks_refine_real_fixed_point
  have observed : Flanks.offers (ComponentBands.portfolio 1 0) realQuery oldBands =
      [(none,(oldCycle,(2,5)))] := by simpa only [replay.1] using replay.2
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  have once : steps 1 0 realQuery 1 = advance 1 0 realQuery (Repeated.start 1 realQuery) :=
    steps_succ 1 0 realQuery 0
  have first : Repeated.advance 1 0 realQuery (Repeated.start 1 realQuery) = (some none,oldBands) :=
    (Repeated.steps_succ 1 0 realQuery 0).symm.trans central
  have live : (Repeated.start 1 realQuery).1 = none := rfl
  rw [once]
  simp only [advance,advanceWith,live,first]
  change (Repeated.mark realQuery oldBands (Flanks.offers _ realQuery oldBands),
    updated (Flanks.offers _ realQuery oldBands)) = _
  rw [observed]
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Combined
