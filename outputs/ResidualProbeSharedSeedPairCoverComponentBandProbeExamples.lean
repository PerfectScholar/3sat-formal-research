import ResidualProbeSharedSeedPairCoverComponentBandProbeNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe

open TwinQuotient (WeightedQuery)

set_option maxHeartbeats 1800000

/-- When the rejection threshold is left of the midpoint, yes tightens the upper bound. -/
theorem left_clamp_decides_or_tightens :
    let row : Row := ([],(0,12))
    let trial := probeAt 5 row.2 (3,20)
    trial = 2 ∧
    respond 5 (3,20) row trial (some false) = (some false,row) ∧
    respond 5 (3,20) row trial (some true) = (none,([],(0,2))) := by
  decide +kernel

/-- When the acceptance threshold is right of the midpoint, no raises the lower bound. -/
theorem right_clamp_decides_or_tightens :
    let row : Row := ([],(0,12))
    let trial := probeAt 13 row.2 (1,4)
    trial = 9 ∧
    respond 13 (1,4) row trial (some true) = (some true,row) ∧
    respond 13 (1,4) row trial (some false) = (none,([],(10,12))) := by
  decide +kernel

theorem no_reply_keeps_band :
    let row : Row := ([(0,0)],(0,12))
    let trial := probeAt 9 row.2 (1,5)
    trial = 6 ∧ respond 9 (1,5) row trial none = (none,row) := by
  decide +kernel

private def cycle : Edges := [(0,0),(2,2),(0,1),(1,2),(2,3),(3,4),(4,0)]
private def copy : Edges := cycle.map fun e => (e.1+5,e.2+5)
private def weights : Edges :=
  [(0,100),(1,1),(2,1),(3,1),(4,1),(5,100),(6,1),(7,1),(8,1),(9,1)]
private def combined : WeightedQuery := ((cycle++copy,weights),60)

private theorem real_catalog : catalog 1 combined.1 = [(cycle,(0,104)),(copy,(0,104))] := by
  have parts : Components.split (cycle++copy) = [cycle,copy] := by decide +kernel
  have band₁ : estimate 1 (cycle,weights) = (0,104) := by decide +kernel
  have band₂ : estimate 1 (copy,weights) = (0,104) := by decide +kernel
  unfold catalog
  change (Components.split (cycle++copy)).map _ = _
  rw [parts]
  simp [combined,band₁,band₂]

private theorem local_rejection {g : Edges} (checked : Threshold.solve 0 ((g,weights),52) = some false) :
    ComponentBands.portfolio 1 0 ((g,weights),52) = some false :=
  ComponentBands.portfolio_preserves (ComplementSeparator.Repeated.portfolio_preserves
    (ComplementSeparator.portfolio_preserves (ComplementBridge.portfolio_preserves
      (ComplementJoin.portfolio_preserves (IndependentJoin.portfolio_preserves
        (AvoidingTriangle.portfolio_preserves (AvoidingEdge.portfolio_preserves
          (by simp [Threshold.portfolio,checked]))))))))

private theorem one_offer {g : Edges}
    (checked : ComponentBands.portfolio 1 0 ((g,weights),52) = some false) :
    inspect 1 0 weights 60 (0,208) (g,(0,104)) = (none,(g,(53,104))) := by
  have threshold : probeAt 60 (0,104) (otherBounds (0,208) (g,(0,104))) = 52 := by
    rfl
  unfold inspect
  rw [ite_eq_left (show (0 : Nat) < 104 by decide)]
  dsimp only
  rw [threshold,checked]
  rfl

/-- Neither reply decides alone, but adding the two new lower bounds rejects budget 60. -/
theorem two_local_rejections_combine :
    offers 1 0 combined (catalog 1 combined.1) =
      [(none,(cycle,(53,104))),(none,(copy,(53,104)))] ∧ sweep 1 0 combined = some false := by
  have cycleCheck : Threshold.solve 0 ((cycle,weights),52) = some false := by decide +kernel
  have copyCheck : Threshold.solve 0 ((copy,weights),52) = some false := by decide +kernel
  have h₁ := one_offer (local_rejection cycleCheck)
  have h₂ := one_offer (local_rejection copyCheck)
  have offered : offers 1 0 combined (catalog 1 combined.1) =
      [(none,(cycle,(53,104))),(none,(copy,(53,104)))] := by
    rw [real_catalog]
    change [inspect 1 0 weights 60 (0,208) (cycle,(0,104)),
      inspect 1 0 weights 60 (0,208) (copy,(0,104))] = _
    rw [h₁,h₂]
  have reduced : applyRows combined [(cycle,(53,104)),(copy,(53,104))] =
      some WeightedTwins.rejected := by decide +kernel
  have terminal : Closure.finish WeightedTwins.rejected = some false := by decide +kernel
  exact ⟨offered,by simp [sweep,offered,settle,updated,reduced,continueWith,terminal]⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe
