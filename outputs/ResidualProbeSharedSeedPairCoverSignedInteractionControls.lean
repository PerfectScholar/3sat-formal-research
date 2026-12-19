import ResidualProbeSharedSeedPairCoverSignedInteractionRAM

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

private def triangleTerms : List Term :=
  [((0,1),(0,0,0,1)),((1,2),(0,0,0,1)),((2,0),(0,0,0,1))]

private def reward : List Term := [((0,0),(1,0,0,0)),((2,2),(1,0,0,0))]

private def cancelled : List Term := triangleTerms++[((1,0),(0,2,1,2))]++reward
private def uncancelled : List Term := triangleTerms++[((1,0),(0,2,1,3))]++reward

theorem reversed_pair_cancellation :
    gather (cancelled.map oriented) (0,1) = ((0,1),(0,1,2,3)) ∧
      gather (uncancelled.map oriented) (0,1) = ((0,1),(0,1,2,4)) := by
  decide +kernel

theorem frame_depends_on_merge :
    findFrame cancelled = none ∧ (findFrame (merge cancelled)).isSome = true ∧
      findFrame (merge uncancelled) = none := by
  decide +kernel

theorem cancelled_optimum_one :
    (∀ a, 1 ≤ score cancelled a) ∧ ∃ a, score cancelled a = 1 := by
  constructor
  · intro a
    cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
      simp [score,cancelled,triangleTerms,reward,TwoPortPrices.atMask,TwoPortPrices.Prices.empty,TwoPortPrices.Prices.left,
        TwoPortPrices.Prices.right,TwoPortPrices.Prices.both,x,y,z]
  · refine ⟨fun v => v == 2,?_⟩
    decide +kernel

private theorem cancelled_has_answer (k : Nat) : ∃ b, solve (cancelled,k) = some b := by
  have ready : ∃ a, Compatible (merge cancelled) a := by
    by_contra missing
    have none := (frame_missing _).mpr missing
    have haveFrame := frame_depends_on_merge.2.1
    rw [none] at haveFrame
    contradiction
  cases found : solve (cancelled,k) with
  | none => exact False.elim ((solve_missing _).mp found ready)
  | some b => exact ⟨b,rfl⟩

theorem cancelled_budget_controls :
    solve (cancelled,0) = some false ∧ solve (cancelled,1) = some true ∧ solve (uncancelled,1) = none := by
  obtain ⟨b,zero⟩ := cancelled_has_answer 0
  obtain ⟨c,one⟩ := cancelled_has_answer 1
  have no : ¬ within cancelled 0 := by
    rintro ⟨a,cap⟩
    have min := cancelled_optimum_one.1 a
    omega
  obtain ⟨a,best⟩ := cancelled_optimum_one.2
  have bFalse : b = false := Bool.eq_false_iff.mpr fun yes => no ((solve_exact zero).mp yes)
  have cTrue : c = true := (solve_exact one).mpr ⟨a,best.le⟩
  have different := (frame_missing _).mp frame_depends_on_merge.2.2
  exact ⟨zero.trans (congrArg some bFalse),one.trans (congrArg some cTrue),(solve_missing _).mpr different⟩

theorem neutral_loop_uses_diagonal :
    score [((9,9),(5,99,100,2))] (fun _ => false) = 5 ∧
      score [((9,9),(5,99,100,2))] (fun _ => true) = 2 ∧
      (findFrame [((9,9),(5,99,100,2))]).isSome = true := by
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
