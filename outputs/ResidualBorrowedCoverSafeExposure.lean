import ResidualBorrowedCoverSafeExposureWitness

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1950000

def safeTry (p : Profile) (pins : List Nat) : JobVerdict :=
  learnedPlaced ((p.1.1,p.1.2.1),allowed p pins)

def safePinStep (p : Profile) (s : Option (List Nat)) (v : Nat) : Option (List Nat) :=
  s.bind fun pins => (safeTry p (v::pins)).map fun reply => if reply.isSome then v::pins else pins

def safeGreed (p : Profile) (pins : List Nat) : Option (List Nat) :=
  p.2.foldl (safePinStep p) (some pins)

def safeMinimal (p : Profile) (pins : List Nat) : JobVerdict :=
  match safeTry p pins with
  | none => none
  | some none => some none
  | some (some _) => (safeGreed p pins).bind (safeTry p)

def findReply (records : List JobVerdict) : JobVerdict :=
  let found := records.findSome? (fun r => r.getD none)
  if found.isSome then some found
  else if records.all Option.isSome then some none else none

def safeSecond (p : Profile) (first : List Job) : JobVerdict :=
  findReply ((exposure p first).map fun v => safeMinimal p [v])

def safeThird (p : Profile) (first second : List Job) : JobVerdict :=
  findReply ((exposure p first).flatMap fun v => (exposure p second).map fun w => safeTry p [v,w])

def certifiedModes (p : Profile) : Option Modes :=
  match safeMinimal p [] with
  | none => none
  | some none => some (none,none)
  | some (some first) =>
    match safeSecond p first with
    | none => none
    | some none => some (some first,none)
    | some (some second) =>
      if safeThird p first second == some none then some (some first,some second) else none

def Viable (p : Profile) (left : List Clause') (pins : List Nat) : Prop :=
  ∃ xs, Full left p.1.2.2 xs ∧ Safe p.1.1 xs ∧ AvoidsNames p pins xs

theorem safe_try_sat {p : Profile} {left : List Clause'} (fit : Fits p left) (unique : left.Nodup)
    {pins : List Nat} {xs : List Job} (hit : safeTry p pins = some (some xs)) :
    Full left p.1.2.2 xs ∧ Safe p.1.1 xs ∧ AvoidsNames p pins xs := by
  unfold safeTry at hit
  rw [fit.1] at hit
  have scope : InScope left (allowed p pins) := fun j hj => fit.2 j (allowed_iff.mp hj).1
  obtain ⟨full,safe⟩ := learned_placed_sat unique scope hit
  exact ⟨⟨fun _ h => (allowed_iff.mp (full.available h)).1,full.leftUnique,full.rightUnique,full.count⟩,
    safe,fun v hv j hj => (allowed_iff.mp (full.available hj)).2 v hv⟩

theorem safe_try_unsat {p : Profile} {left : List Clause'} (fit : Fits p left) (unique : left.Nodup)
    {pins : List Nat} (hit : safeTry p pins = some none) : ¬ Viable p left pins := by
  unfold safeTry at hit
  rw [fit.1] at hit
  have scope : InScope left (allowed p pins) := fun j hj => fit.2 j (allowed_iff.mp hj).1
  rintro ⟨xs,full,safe,avoids⟩
  exact learned_placed_unsat unique scope hit
    ⟨xs,⟨fun j hj => allowed_iff.mpr ⟨full.available hj,fun v hv => avoids v hv j hj⟩,
      full.leftUnique,full.rightUnique,full.count⟩,safe⟩

private theorem viab_down {p : Profile} {left : List Clause'} {base grown : List Nat}
    (sub : base ⊆ grown) (can : Viable p left grown) : Viable p left base := by
  obtain ⟨xs,full,safe,avoids⟩ := can
  exact ⟨xs,full,safe,fun v hv => avoids v (sub hv)⟩

private theorem none_stays_none (p : Profile) (scan : List Nat) :
    scan.foldl (safePinStep p) none = none := by
  induction scan with
  | nil => rfl
  | cons v scan ih => exact ih

private theorem safe_step_summary {p : Profile} {left : List Clause'} (fit : Fits p left)
    (unique : left.Nodup) {start result : List Nat} {v : Nat} (can : Viable p left start)
    (got : safePinStep p (some start) v = some result) :
    start ⊆ result ∧ result.Sublist (v::start) ∧ Viable p left result ∧
      (v ∉ result → ¬ Viable p left (v::result)) := by
  unfold safePinStep at got
  cases seen : safeTry p (v::start) with
  | none => simp [seen] at got
  | some reply =>
    cases reply with
    | none =>
      have eq : start = result := by simpa [seen] using got
      subst result
      exact ⟨fun _ h => h,List.sublist_cons_self ..,can,fun _ => safe_try_unsat fit unique seen⟩
    | some xs =>
      have eq : v::start = result := by simpa [seen] using got
      subst result
      have viable : Viable p left (v::start) := ⟨xs,safe_try_sat fit unique seen⟩
      exact ⟨fun _ h => List.mem_cons_of_mem _ h,List.Sublist.refl _,viable,
        fun absent => (absent List.mem_cons_self).elim⟩

private theorem safe_greedy_summary {p : Profile} {left : List Clause'} (fit : Fits p left)
    (unique : left.Nodup) (scan : List Nat) {start result : List Nat}
    (can : Viable p left start)
    (got : scan.foldl (safePinStep p) (some start) = some result) :
    start ⊆ result ∧ result.Sublist (scan.reverse ++ start) ∧ Viable p left result ∧
      ∀ v ∈ scan, v ∉ result → ¬ Viable p left (v::result) := by
  induction scan generalizing start with
  | nil =>
    have same : start = result := Option.some.inj got
    subst result
    exact ⟨fun _ h => h,List.Sublist.refl _,can,by simp⟩
  | cons v rest ih =>
    rw [List.foldl_cons] at got
    cases eq : safePinStep p (some start) v with
    | none => simp [eq,none_stays_none] at got
    | some next =>
      rw [eq] at got
      obtain ⟨first,cap,good,no⟩ := safe_step_summary fit unique can eq
      obtain ⟨tailSub,tailCap,still,bad⟩ := ih good got
      refine ⟨fun _ h => tailSub (first h),?_,still,?_⟩
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
          tailCap.trans (cap.append_left rest.reverse)
      · intro w seen omitted
        rcases List.mem_cons.mp seen with rfl | later
        · intro attempt
          have notYet : w ∉ next := fun h => omitted (tailSub h)
          apply no notYet
          apply viab_down (base := w::next) (grown := w::result) ?_ attempt
          intro z hz
          rcases List.mem_cons.mp hz with rfl | past
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (tailSub past)
        · exact bad w later omitted

def SafeMinimal (p : Profile) (left : List Clause') (xs : List Job) : Prop :=
  ∀ ys, Full left p.1.2.2 ys → Safe p.1.1 ys →
    exposure p ys ⊆ exposure p xs → exposure p xs ⊆ exposure p ys

theorem safe_minimal_sat {p : Profile} {left : List Clause'} (fit : Fits p left) (unique : left.Nodup)
    {start : List Nat} (within : start ⊆ p.2) {xs : List Job}
    (hit : safeMinimal p start = some (some xs)) :
    Full left p.1.2.2 xs ∧ Safe p.1.1 xs ∧ AvoidsNames p start xs ∧ SafeMinimal p left xs := by
  unfold safeMinimal at hit
  split at hit
  next => cases hit
  next => cases hit
  next seed found =>
    cases final : safeGreed p start with
    | none => simp [final] at hit
    | some result =>
      have startOK : Viable p left start := ⟨seed,safe_try_sat fit unique found⟩
      have ⟨first,cap,_,bad⟩ := safe_greedy_summary fit unique p.2 startOK final
      have resultHit : safeTry p result = some (some xs) := by simpa only [final,Option.bind_some] using hit
      obtain ⟨full,safe,avoids⟩ := safe_try_sat fit unique resultHit
      have range : result ⊆ p.2 := by
        intro v hv
        rcases List.mem_append.mp (cap.subset hv) with inScan | inStart
        · exact List.mem_reverse.mp inScan
        · exact within inStart
      refine ⟨full,safe,fun v hv => avoids v (first hv),?_⟩
      intro ys yFull ySafe subset v vHit
      by_contra outside
      have loc := (exposure_iff.mp vHit).1
      have missing : v ∉ result := fun h => (avoids_name_subset range).mp avoids v h vHit
      apply bad v loc missing
      refine ⟨ys,yFull,ySafe,(avoids_name_subset ?_).mpr ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | past
        · exact loc
        · exact range past
      · intro w hw rejected
        rcases List.mem_cons.mp hw with rfl | past
        · exact outside rejected
        · exact (avoids_name_subset range).mp avoids w past (subset rejected)

theorem safe_minimal_unsat {p : Profile} {left : List Clause'} (fit : Fits p left) (unique : left.Nodup)
    {start : List Nat} (hit : safeMinimal p start = some none) : ¬ Viable p left start := by
  unfold safeMinimal at hit
  split at hit
  next => cases hit
  next found => exact safe_try_unsat fit unique found
  next seed found =>
    cases final : safeGreed p start with
    | none => simp [final] at hit
    | some result =>
      have startOK : Viable p left start := ⟨seed,safe_try_sat fit unique found⟩
      have trial : safeTry p result = some none := by simpa only [final,Option.bind_some] using hit
      have good := (safe_greedy_summary fit unique p.2 startOK final).2.2.1
      exact (safe_try_unsat fit unique trial good).elim

theorem find_reply_sat {records : List JobVerdict} {xs : List Job}
    (hit : findReply records = some (some xs)) : some (some xs) ∈ records := by
  unfold findReply at hit
  dsimp only [] at hit
  split at hit
  next yes =>
    have equal := Option.some.inj hit
    obtain ⟨_,r,_,shape,returned,_⟩ := List.findSome?_eq_some_iff.mp equal
    cases r with
    | none => cases returned
    | some v =>
      change v = some xs at returned
      subst v
      rw [shape]
      simp
  next =>
    split at hit <;> cases hit

theorem find_reply_unsat {records : List JobVerdict} (hit : findReply records = some none) :
    ∀ r ∈ records, r = some none := by
  unfold findReply at hit
  dsimp only [] at hit
  split at hit
  next existsModel =>
    have equal := Option.some.inj hit
    simp [equal] at existsModel
  next nothing =>
    split at hit
    next allDecided =>
      have no : records.findSome? (fun r => r.getD none) = none := by
        cases h : records.findSome? (fun r => r.getD none) <;> simp_all
      intro r hr
      have ruled := List.findSome?_eq_none_iff.mp no r hr
      have yes := List.all_eq_true.mp allDecided r hr
      cases r with
      | none => cases yes
      | some v =>
        change v = none at ruled
        rw [ruled]
    next => cases hit

private theorem second_safe {p : Profile} {left : List Clause'} (fit : Fits p left) (u : left.Nodup)
    {first ys : List Job} (got : safeSecond p first = some (some ys)) :
    Full left p.1.2.2 ys ∧ Safe p.1.1 ys ∧ SafeMinimal p left ys := by
  obtain ⟨v,hv,found⟩ := List.mem_map.mp (find_reply_sat got)
  have sub : [v] ⊆ p.2 := fun _ h => List.mem_singleton.mp h ▸ (exposure_iff.mp hv).1
  have ⟨full,safe,_,minimal⟩ := safe_minimal_sat fit u sub found
  exact ⟨full,safe,minimal⟩

theorem certified_modes_sound {p : Profile} {left : List Clause'} (fit : Fits p left) (u : left.Nodup)
    {m : Modes} (reported : certifiedModes p = some m) {b : Bool} {xs : List Job}
    (chosen : useMode m b = some xs) : Full left p.1.2.2 xs ∧ Safe p.1.1 xs ∧ SafeMinimal p left xs := by
  unfold certifiedModes at reported
  split at reported
  next => cases reported
  next => cases reported; cases b <;> cases chosen
  next first start =>
    have ⟨full,safe,_,minimal⟩ := safe_minimal_sat fit u (by simp) start
    split at reported
    next => cases reported
    next =>
      cases reported
      cases b with
      | true => cases chosen
      | false => change some first = some xs at chosen; cases chosen; exact ⟨full,safe,minimal⟩
    next second alt =>
      split at reported
      next =>
        cases reported
        cases b with
        | false => change some first = some xs at chosen; cases chosen; exact ⟨full,safe,minimal⟩
        | true => change some second = some xs at chosen; cases chosen; exact second_safe fit u alt
      next => cases reported

private theorem no_safe_second {p : Profile} {left : List Clause'} (fit : Fits p left) (u : left.Nodup)
    {first xs : List Job} (full : Full left p.1.2.2 xs) (safe : Safe p.1.1 xs)
    (failed : safeSecond p first = some none) : exposure p first ⊆ exposure p xs := by
  intro v hv
  by_contra absent
  have sub : [v] ⊆ p.2 := fun _ h => List.mem_singleton.mp h ▸ (exposure_iff.mp hv).1
  have missing : AvoidsNames p [v] xs := (avoids_name_subset sub).mpr (by simpa using absent)
  exact safe_minimal_unsat fit u (find_reply_unsat failed _ (List.mem_map_of_mem hv)) ⟨xs,full,safe,missing⟩

private theorem no_safe_third {p : Profile} {left : List Clause'} (fit : Fits p left) (u : left.Nodup)
    {first second xs : List Job} (full : Full left p.1.2.2 xs) (safe : Safe p.1.1 xs)
    (failed : safeThird p first second = some none) :
    exposure p first ⊆ exposure p xs ∨ exposure p second ⊆ exposure p xs := by
  classical
  by_cases a : exposure p first ⊆ exposure p xs
  · exact Or.inl a
  · by_cases b : exposure p second ⊆ exposure p xs
    · exact Or.inr b
    · exfalso
      have missingFirst : ¬ ∀ v : Nat, v ∈ exposure p first → v ∈ exposure p xs := a
      have missingSecond : ¬ ∀ w : Nat, w ∈ exposure p second → w ∈ exposure p xs := b
      push Not at missingFirst missingSecond
      obtain ⟨v,hv,one⟩ := missingFirst
      obtain ⟨w,hw,two⟩ := missingSecond
      have sub : [v,w] ⊆ p.2 := by
        intro x hx
        rcases List.mem_pair.mp hx with rfl | rfl
        · exact (exposure_iff.mp hv).1
        · exact (exposure_iff.mp hw).1
      have found := find_reply_unsat failed (safeTry p [v,w])
        (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hw⟩)
      exact safe_try_unsat fit u found
        ⟨xs,full,safe,(avoids_name_subset sub).mpr (by simpa using And.intro one two)⟩

theorem certified_modes_cover {p : Profile} {left : List Clause'} (fit : Fits p left) (u : left.Nodup)
    {m : Modes} (reported : certifiedModes p = some m) {xs : List Job}
    (full : Full left p.1.2.2 xs) (safe : Safe p.1.1 xs) :
    ∃ b ys, useMode m b = some ys ∧ exposure p ys ⊆ exposure p xs := by
  unfold certifiedModes at reported
  split at reported
  next => cases reported
  next failed => exact (safe_minimal_unsat fit u failed ⟨xs,full,safe,by simp [AvoidsNames]⟩).elim
  next first yes =>
    split at reported
    next => cases reported
    next failed =>
      cases reported
      exact ⟨false,first,rfl,no_safe_second fit u full safe failed⟩
    next second alt =>
      split at reported
      next failed =>
        cases reported
        rcases no_safe_third fit u full safe (beq_iff_eq.mp failed) with one | two
        · exact ⟨false,first,rfl,one⟩
        · exact ⟨true,second,rfl,two⟩
      next => cases reported

#print axioms safe_try_sat
#print axioms safe_try_unsat
#print axioms safe_minimal_sat
#print axioms safe_minimal_unsat
#print axioms certified_modes_sound
#print axioms certified_modes_cover

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe
