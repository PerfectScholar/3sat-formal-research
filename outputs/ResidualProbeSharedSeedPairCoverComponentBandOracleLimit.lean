import ResidualProbeSharedSeedPairCoverComponentBandStall

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall

open TwinQuotient (weightedWithin)

theorem silent_interval_reply_bounds {oracle : Flanks.Oracle} {p : Input} {band : Band}
    (sound : Flanks.Sound oracle) (certified : Certified p band)
    (silent : ∀ t, band.1 ≤ t → t < band.2 → oracle (p,t) = none)
    {t : Nat} {v : Bool} (answer : oracle (p,t) = some v) :
    (v = false → t < band.1) ∧ (v = true → band.2 ≤ t) := by
  cases v
  · refine ⟨fun _ => ?_,fun impossible => (Bool.false_ne_true impossible).elim⟩
    by_contra! lower
    by_cases short : t < band.2
    · rw [silent t lower short] at answer
      contradiction
    · obtain ⟨nodes,hit,cost⟩ := certified.upper
      have enough : weightedWithin (p,t) := ⟨nodes,hit,cost.trans (Nat.le_of_not_gt short)⟩
      exact Bool.false_ne_true ((sound _ _ answer).mpr enough)
  · refine ⟨fun impossible => (Bool.false_ne_true impossible.symm).elim,fun _ => ?_⟩
    have lower := certified.lower t ((sound _ _ answer).mp rfl)
    by_contra! short
    rw [silent t lower short] at answer
    contradiction

theorem arbitrary_trial_cannot_resolve {oracle : Flanks.Oracle} {p : Input} {band enclosing : Band}
    (sound : Flanks.Sound oracle) (certified : Certified p band)
    (silent : ∀ t, band.1 ≤ t → t < band.2 → oracle (p,t) = none)
    {budget : Nat} (fits : band.1 ≤ budget ∧ budget < band.2)
    (covers : enclosing.1 ≤ band.1 ∧ band.2 ≤ enclosing.2) (t : Nat) :
    let outcome := respond budget (0,0) (p.1,enclosing) t (oracle (p,t))
    outcome.1 = none ∧ outcome.2.1 = p.1 ∧
      outcome.2.2.1 ≤ band.1 ∧ band.2 ≤ outcome.2.2.2 := by
  dsimp only
  cases output : oracle (p,t) with
  | none =>
    simp only [respond]
    exact ⟨True.intro,True.intro,covers.1,covers.2⟩
  | some v =>
    obtain ⟨negative,positive⟩ := silent_interval_reply_bounds sound certified silent output
    cases v
    · have tooShort := negative rfl
      have undecided : ¬ budget ≤ t+0 := by omega
      simp only [respond,ite_eq_right undecided]
      exact ⟨True.intro,True.intro,tooShort,covers.2⟩
    · have tooLarge := positive rfl
      have undecided : ¬ t+0 ≤ budget := by omega
      simp only [respond,ite_eq_right undecided]
      exact ⟨True.intro,True.intro,covers.1,tooLarge⟩

/-- Even a list chosen from earlier replies cannot force a tighter certificate by these updates. -/
theorem arbitrary_trial_list_cannot_resolve {oracle : Flanks.Oracle} {p : Input} {band : Band}
    (sound : Flanks.Sound oracle) (certified : Certified p band)
    (silent : ∀ t, band.1 ≤ t → t < band.2 → oracle (p,t) = none)
    {budget : Nat} (fits : band.1 ≤ budget ∧ budget < band.2)
    {enclosing : Band} (covers : enclosing.1 ≤ band.1 ∧ band.2 ≤ enclosing.2)
    (queries : List Nat) :
    let outcome := queries.foldl
      (fun s : Response => fun t => s.1.elim (respond budget (0,0) s.2 t (oracle (p,t))) (fun _ => s))
      (none,(p.1,enclosing))
    outcome.1 = none ∧ outcome.2.1 = p.1 ∧
      outcome.2.2.1 ≤ band.1 ∧ band.2 ≤ outcome.2.2.2 := by
  induction queries generalizing enclosing with
  | nil => exact ⟨rfl,rfl,covers.1,covers.2⟩
  | cons t rest ih =>
    simp only [List.foldl_cons,Option.elim_none]
    let result := respond budget (0,0) (p.1,enclosing) t (oracle (p,t))
    have ⟨status,graph,lo,hi⟩ := arbitrary_trial_cannot_resolve sound certified silent fits covers t
    have form : result = (none,(p.1,result.2.2)) := by
      exact Prod.ext status (Prod.ext graph rfl)
    change let outcome := rest.foldl _ result
      outcome.1 = none ∧ outcome.2.1 = p.1 ∧ outcome.2.2.1 ≤ band.1 ∧ band.2 ≤ outcome.2.2.2
    rw [form]
    exact ih ⟨lo,hi⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall
