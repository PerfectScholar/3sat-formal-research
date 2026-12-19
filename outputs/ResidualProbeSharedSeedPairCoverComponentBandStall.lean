import ResidualProbeSharedSeedPairCoverComponentBandCombinedNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall

open TwinQuotient (WeightedQuery weightedWithin)

theorem singleton_total (g : Edges) (band : Band) : totals [(g,band)] = band := by
  cases band
  simp [totals]

theorem singleton_probe (b : Nat) (g : Edges) (band : Band) :
    probeAt b band (otherBounds (totals [(g,band)]) (g,band)) = b := by
  rw [singleton_total]
  have zero : otherBounds band (g,band) = (0,0) := by simp [otherBounds]
  rw [zero]
  simp [probeAt]

theorem stalled_start_catalog {cap width : Nat} {q : WeightedQuery} {rows : List Row}
    (frozen : Repeated.steps cap width q 1 = (some none,rows)) : catalog cap q.1 = rows := by
  have step : Repeated.steps cap width q 1 = Repeated.scan cap width q (catalog cap q.1) :=
    Repeated.steps_succ cap width q 0
  rw [step] at frozen
  let initial := catalog cap q.1
  let replies := offers cap width q initial
  change (Repeated.mark q initial replies,updated replies) = _ at frozen
  have status := congrArg Prod.fst frozen
  have words := congrArg Prod.snd frozen
  have remains : updated replies = initial := by
    change Repeated.mark q initial replies = some none at status
    cases voted : Repeated.vote q replies with
    | some decision => simp [Repeated.mark,voted] at status
    | none =>
      by_contra changed
      simp [Repeated.mark,voted,changed] at status
  exact remains.symm.trans words

theorem singleton_stalled {cap width : Nat} {p : Input} {b : Nat} {band : Band}
    (lo : band.1 ≤ b) (hi : b < band.2)
    (base : ComponentBands.portfolio cap width (p,b) = none) :
    Repeated.Stalled cap width (p,b) [(p.1,band)] := by
  refine ⟨by simpa only [singleton_total] using lo,by simpa only [singleton_total] using hi,?_⟩
  intro r present _
  obtain rfl := List.mem_singleton.mp present
  rw [singleton_probe]
  exact base

theorem singleton_no_reduction {p : Input} {b : Nat} {band : Band}
    (lo : band.1 ≤ b) (hi : b < band.2) :
    applyRows (p,b) [(p.1,band)] = none := by
  have unequal : band.1 ≠ band.2 := by omega
  simp [applyRows,singleton_total,closed,Nat.not_le_of_gt hi,Nat.not_lt_of_ge lo,unequal]

theorem singleton_central_offers {cap width : Nat} {p : Input} {b : Nat} {band : Band}
    (lo : band.1 ≤ b) (hi : b < band.2)
    (base : ComponentBands.portfolio cap width (p,b) = none) :
    offers cap width (p,b) [(p.1,band)] = [(none,(p.1,band))] := by
  have opened : band.1 < band.2 := lo.trans_lt hi
  have guard : (totals [(p.1,band)]).1 ≤ (p,b).2 ∧ (p,b).2 < (totals [(p.1,band)]).2 := by
    rw [singleton_total]
    exact ⟨lo,hi⟩
  unfold offers
  rw [ite_eq_left guard]
  simp only [List.map_cons,List.map_nil]
  congr 1
  unfold inspect
  dsimp only
  rw [ite_eq_left opened,singleton_probe,base]
  rfl

theorem singleton_flanks_offers {oracle : Flanks.Oracle} {p : Input} {b : Nat} {band : Band}
    (opened : band.1 < band.2) (quiet : Flanks.pick oracle p b band = none) :
    Flanks.offers oracle (p,b) [(p.1,band)] = [(none,(p.1,band))] := by
  unfold Flanks.offers
  simp only [List.map_cons,List.map_nil]
  congr 1
  unfold Flanks.inspect
  dsimp only
  rw [ite_eq_left opened,singleton_probe,quiet]

theorem singleton_flanks_refine {oracle : Flanks.Oracle} {p : Input} {b t : Nat} {band : Band}
    (opened : band.1 < band.2) (before : t < b)
    (rejected : Flanks.pick oracle p b band = some (t,false)) :
    Flanks.offers oracle (p,b) [(p.1,band)] = [(none,(p.1,(t+1,band.2)))] := by
  unfold Flanks.offers
  simp only [List.map_cons,List.map_nil]
  congr 1
  unfold Flanks.inspect
  dsimp only
  rw [ite_eq_left opened,singleton_probe,rejected,singleton_total]
  have zero : otherBounds band (p.1,band) = (0,0) := by simp [otherBounds]
  simp [respond,zero,Nat.not_le_of_gt before]

theorem singleton_advance {cap width : Nat} {p : Input} {b : Nat} {band next : Band}
    (lo : band.1 ≤ b) (hi : b < band.2)
    (acceptedLo : next.1 ≤ b) (acceptedHi : b < next.2)
    (base : ComponentBands.portfolio cap width (p,b) = none)
    (replies : Flanks.offers (ComponentBands.portfolio cap width) (p,b) [(p.1,band)] =
      [(none,(p.1,next))]) :
    Combined.advance cap width (p,b) (none,[(p.1,band)]) =
      (if next = band then some none else none,[(p.1,next)]) := by
  have central := Repeated.stalled_scan (singleton_stalled lo hi base)
  have gate : Repeated.judge (p,b) [(p.1,next)] = none := by
    simp [Repeated.judge,singleton_total,Nat.not_le_of_gt acceptedHi,Nat.not_lt_of_ge acceptedLo]
  have mid : Repeated.advance cap width (p,b) (none,[(p.1,band)]) = (some none,[(p.1,band)]) :=
    central
  unfold Combined.advance Combined.advanceWith
  dsimp only
  rw [mid]
  simp [Combined.resume,replies,Repeated.mark,Repeated.vote,updated,gate]

theorem singleton_declines_after_refinement {cap width : Nat} {p : Input} {b : Nat} {band next : Band}
    (initialized : catalog cap p = [(p.1,band)])
    (lo : band.1 ≤ b) (hi : b < band.2) (nextLo : next.1 ≤ b) (nextHi : b < next.2)
    (base : ComponentBands.portfolio cap width (p,b) = none)
    (replies : Flanks.offers (ComponentBands.portfolio cap width) (p,b) [(p.1,band)] =
      [(none,(p.1,next))])
    (silent : Flanks.pick (ComponentBands.portfolio cap width) p b next = none) :
    Combined.run cap width (p,b) = (some none,[(p.1,next)]) ∧
      Combined.portfolio cap width (p,b) = none := by
  let q : WeightedQuery := (p,b)
  have start : Repeated.start cap q = (none,[(p.1,band)]) := by
    simp [Repeated.start,q,initialized]
  have central : Repeated.steps cap width q 1 = (some none,[(p.1,band)]) := by
    have step : Repeated.steps cap width q 1 = Repeated.advance cap width q (Repeated.start cap q) :=
      Repeated.steps_succ cap width q 0
    rw [step,start]
    exact Repeated.stalled_scan (singleton_stalled lo hi base)
  have middle : Repeated.run cap width q = (some none,[(p.1,band)]) := by
    have freeze : (Repeated.steps cap width q 1).1 = some none := by rw [central]
    have enough : 1 ≤ Repeated.fuel cap q := by unfold Repeated.fuel; omega
    have eq := Repeated.steps_stay freeze (Repeated.fuel cap q-1)
    rw [Nat.add_sub_of_le enough,central] at eq
    exact eq
  have first : Combined.steps cap width q 1 =
      (if next = band then some none else none,[(p.1,next)]) := by
    have step : Combined.steps cap width q 1 = Combined.advance cap width q (Repeated.start cap q) :=
      Combined.steps_succ cap width q 0
    rw [step,start]
    exact singleton_advance lo hi nextLo nextHi base replies
  have second : Combined.steps cap width q 2 = (some none,[(p.1,next)]) := by
    change Combined.steps cap width q (1+1) = _
    rw [Combined.steps_succ,first]
    by_cases unchanged : next = band
    · simp [ite_eq_left unchanged,Combined.advance,Combined.advanceWith]
    · rw [ite_eq_right unchanged]
      simpa using singleton_advance nextLo nextHi nextLo nextHi base
        (singleton_flanks_offers (nextLo.trans_lt nextHi) silent)
  have stopped : Combined.run cap width q = (some none,[(p.1,next)]) := by
    have freeze : (Combined.steps cap width q 2).1 = some none := by rw [second]
    have enough : 2 ≤ Combined.fuel cap q := by unfold Combined.fuel Repeated.fuel; omega
    have eq := Combined.steps_stay freeze (Combined.fuel cap q-2)
    rw [Nat.add_sub_of_le enough,second] at eq
    exact eq
  have retainedIdle : applyRows q [(p.1,next)] = none := singleton_no_reduction nextLo nextHi
  have initialIdle : applyRows q [(p.1,band)] = none := singleton_no_reduction lo hi
  have previousSweep : SharedProbe.sweep cap width q = none := by
    unfold SharedProbe.sweep
    rw [show catalog cap q.1 = _ from initialized,singleton_central_offers lo hi base]
    simp [settle,updated,initialIdle]
  refine ⟨stopped,?_⟩
  have extra : Flanks.sweep cap width q [(p.1,band)] = none := by
    unfold Flanks.sweep
    rw [replies]
    simp [settle,updated,retainedIdle]
  change Combined.portfolio cap width q = none
  simp [Combined.portfolio,Combined.solve,stopped,Repeated.finish,retainedIdle,Flanks.portfolio,Flanks.solve,
    Flanks.finish,middle,extra,initialIdle,SharedProbe.portfolio,previousSweep,base,q]

theorem singleton_range_declines {cap width : Nat} {p : Input} {band : Band}
    (initial : catalog cap p = [(p.1,band)])
    (unanswered : ∀ t, band.1 ≤ t → t < band.2 → ComponentBands.portfolio cap width (p,t) = none)
    {b : Nat} (lo : band.1 ≤ b) (hi : b < band.2) :
    Combined.run cap width (p,b) = (some none,[(p.1,band)]) ∧
      Combined.portfolio cap width (p,b) = none := by
  have inside := Flanks.positions_inside (lo.trans_lt hi)
  have silent : Flanks.pick (ComponentBands.portfolio cap width) p b band = none := by
    cases result : Flanks.pick (ComponentBands.portfolio cap width) p b band with
    | none => rfl
    | some certificate =>
      obtain ⟨t,v⟩ := certificate
      obtain ⟨location,_,answer⟩ := Flanks.pick_reply result
      have no := location.elim (fun eq => unanswered t (eq ▸ inside.1) (eq ▸ inside.2.1.trans_lt inside.2.2))
        (fun eq => unanswered t (eq ▸ inside.1.trans inside.2.1) (eq ▸ inside.2.2))
      rw [no] at answer
      contradiction
  exact singleton_declines_after_refinement initial lo hi lo hi (unanswered b lo hi)
    (singleton_flanks_offers (lo.trans_lt hi) silent) silent

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall
