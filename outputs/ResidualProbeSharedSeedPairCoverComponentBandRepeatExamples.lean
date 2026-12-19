import ResidualProbeSharedSeedPairCoverComponentBandRepeatNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Repeated

open TwinQuotient (WeightedQuery)

set_option maxHeartbeats 1800000

private def cycle : Edges := [(0,0),(2,2),(0,1),(1,2),(2,3),(3,4),(4,0)]
private def copy : Edges := cycle.map fun e => (e.1+5,e.2+5)
private def weights : Edges :=
  [(0,100),(1,1),(2,1),(3,1),(4,1),(5,100),(6,1),(7,1),(8,1),(9,1)]

private def query : WeightedQuery := ((cycle++copy,weights),120)
private def initial : List Row := [(cycle,(0,104)),(copy,(0,104))]
private def narrowed : List Row := [(cycle,(53,104)),(copy,(53,104))]

private theorem catalog_read : catalog 1 query.1 = initial := by
  have parts : Components.split (cycle++copy) = [cycle,copy] := by decide +kernel
  have band₁ : estimate 1 (cycle,weights) = (0,104) := by decide +kernel
  have band₂ : estimate 1 (copy,weights) = (0,104) := by decide +kernel
  unfold catalog
  change (Components.split (cycle++copy)).map _ = _
  rw [parts]
  simp [query,initial,band₁,band₂]

private theorem via_threshold {g : Edges} {b : Nat} (checked : Threshold.solve 0 ((g,weights),b) = some false) :
    ComponentBands.portfolio 1 0 ((g,weights),b) = some false :=
  ComponentBands.portfolio_preserves (ComplementSeparator.Repeated.portfolio_preserves
    (ComplementSeparator.portfolio_preserves (ComplementBridge.portfolio_preserves
      (ComplementJoin.portfolio_preserves (IndependentJoin.portfolio_preserves
        (AvoidingTriangle.portfolio_preserves (AvoidingEdge.portfolio_preserves
          (by simp [Threshold.portfolio,checked]))))))))

private theorem first_check {g : Edges}
    (checked : Threshold.solve 0 ((g,weights),52) = some false) :
    inspect 1 0 weights 120 (0,208) (g,(0,104)) = (none,(g,(53,104))) := by
  have t : probeAt 120 (0,104) (otherBounds (0,208) (g,(0,104))) = 52 := rfl
  unfold inspect
  rw [ite_eq_left (show (0 : Nat) < 104 by decide)]
  dsimp only
  rw [t,via_threshold checked]
  rfl

private theorem second_check {g : Edges}
    (checked : Threshold.solve 0 ((g,weights),67) = some false) :
    inspect 1 0 weights 120 (106,208) (g,(53,104)) = (some false,(g,(53,104))) := by
  have t : probeAt 120 (53,104) (otherBounds (106,208) (g,(53,104))) = 67 := rfl
  unfold inspect
  rw [ite_eq_left (show (53 : Nat) < 104 by decide)]
  dsimp only
  rw [t,via_threshold checked]
  rfl

private theorem first_offers :
    offers 1 0 query initial = [(none,(cycle,(53,104))),(none,(copy,(53,104)))] := by
  have c : Threshold.solve 0 ((cycle,weights),52) = some false := by decide +kernel
  have d : Threshold.solve 0 ((copy,weights),52) = some false := by decide +kernel
  change [inspect 1 0 weights 120 (0,208) (cycle,(0,104)),
    inspect 1 0 weights 120 (0,208) (copy,(0,104))] = _
  rw [first_check c,first_check d]

private theorem second_offers :
    offers 1 0 query narrowed = [(some false,(cycle,(53,104))),(some false,(copy,(53,104)))] := by
  have c : Threshold.solve 0 ((cycle,weights),67) = some false := by decide +kernel
  have d : Threshold.solve 0 ((copy,weights),67) = some false := by decide +kernel
  change [inspect 1 0 weights 120 (106,208) (cycle,(53,104)),
    inspect 1 0 weights 120 (106,208) (copy,(53,104))] = _
  rw [second_check c,second_check d]

theorem one_sweep_pending : SharedProbe.sweep 1 0 query = none := by
  unfold SharedProbe.sweep
  rw [catalog_read,first_offers]
  decide +kernel

theorem round_two_rejects :
    steps 1 0 query 1 = (none,narrowed) ∧
    steps 1 0 query 2 = (some (some false),narrowed) := by
  have first : steps 1 0 query 1 = (none,narrowed) := by
    change scan 1 0 query (catalog 1 query.1) = _
    unfold scan
    rw [catalog_read,first_offers]
    decide +kernel
  refine ⟨first,?_⟩
  change steps 1 0 query (1+1) = _
  rw [steps_succ,first]
  change scan 1 0 query narrowed = _
  unfold scan
  rw [second_offers]
  decide +kernel

theorem repeated_solve_rejects : solve 1 0 query = some false := by
  have closed : (steps 1 0 query 2).1 = some (some false) := by rw [round_two_rejects.2]
  have enough : 2 ≤ fuel 1 query := by
    unfold fuel start
    dsimp only
    rw [catalog_read]
    decide +kernel
  have rest := steps_stay closed (fuel 1 query-2)
  rw [Nat.add_sub_of_le enough] at rest
  unfold solve run
  rw [rest,round_two_rejects.2]
  rfl

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Repeated
