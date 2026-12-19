import ResidualBorrowedCoverMixedClosureNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000

abbrev Profile := (Rows × FilteredBoard) × List Nat

def exposure (p : Profile) (xs : List Job) : List Nat :=
  p.2.filter fun v => xs.any fun j => clash p.1.1 v j.1

def allowed (p : Profile) (pins : List Nat) : List Job :=
  p.1.2.2.filter fun j => !pins.any (fun v => clash p.1.1 v j.1)

def tryPins (p : Profile) (pins : List Nat) : Option (List Job) :=
  fullPick p.1.2.1 (allowed p pins)

def addPin (p : Profile) (pins : List Nat) (v : Nat) : List Nat :=
  if (tryPins p (v::pins)).isSome then v::pins else pins

def greed (p : Profile) (initial : List Nat) : List Nat := p.2.foldl (addPin p) initial

def minimalPick (p : Profile) (initial : List Nat) : Option (List Job) :=
  if (tryPins p initial).isSome then tryPins p (greed p initial) else none

def secondPick (p : Profile) (first : List Job) : Option (List Job) :=
  (exposure p first).findSome? fun v => minimalPick p [v]

def thirdTest (p : Profile) (first second : List Job) : Bool :=
  (exposure p first).any fun v => (exposure p second).any fun w => (tryPins p [v,w]).isSome

def profileModes (p : Profile) : Option Modes :=
  match minimalPick p [] with
  | none => some (none,none)
  | some first =>
    match secondPick p first with
    | none => some (some first,none)
    | some second =>
      if thirdTest p first second then none else some (some first,some second)

def safeProfileModes (p : Profile) : Option Modes :=
  (profileModes p).filter fun m =>
    let first := m.1.getD []
    let second := m.2.getD []
    !(incompatible p.1.1 first first || incompatible p.1.1 second second)

def Fits (p : Profile) (left : List Clause') : Prop :=
  p.1.2.1 = left.length ∧ InScope left p.1.2.2

def AvoidsNames (p : Profile) (pins : List Nat) (xs : List Job) : Prop :=
  ∀ v ∈ pins, ∀ j ∈ xs, clash p.1.1 v j.1 = false

theorem exposure_iff {p : Profile} {xs : List Job} {v : Nat} :
    v ∈ exposure p xs ↔ v ∈ p.2 ∧ ∃ j ∈ xs, clash p.1.1 v j.1 = true := by
  simp only [exposure,List.mem_filter,List.any_eq_true]

theorem allowed_iff {p : Profile} {pins : List Nat} {j : Job} :
    j ∈ allowed p pins ↔ j ∈ p.1.2.2 ∧ ∀ v ∈ pins, clash p.1.1 v j.1 = false := by
  simp only [allowed,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨source,none⟩
    refine ⟨source,fun v hv => Bool.eq_false_of_not_eq_true ?_⟩
    intro denied
    exact Bool.false_ne_true (none.symm.trans (List.any_eq_true.mpr ⟨v,hv,denied⟩))
  · rintro ⟨source,kept⟩
    refine ⟨source,Bool.eq_false_of_not_eq_true ?_⟩
    intro denied
    obtain ⟨v,hv,hit⟩ := List.any_eq_true.mp denied
    exact Bool.false_ne_true ((kept v hv).symm.trans hit)

theorem try_pins_sound {p : Profile} {left : List Clause'} (fit : Fits p left)
    {pins : List Nat} {xs : List Job} (hit : tryPins p pins = some xs) :
    Full left p.1.2.2 xs ∧ AvoidsNames p pins xs := by
  unfold tryPins at hit
  rw [fit.1] at hit
  have found := full_pick_sound hit
  exact ⟨⟨fun _ h => (allowed_iff.mp (found.available h)).1,found.leftUnique,found.rightUnique,
    found.count⟩,fun v hv j hj => (allowed_iff.mp (found.available hj)).2 v hv⟩

theorem try_pins_exists {p : Profile} {left : List Clause'} (fit : Fits p left)
    {pins : List Nat} {xs : List Job} (full : Full left p.1.2.2 xs)
    (no : AvoidsNames p pins xs) : (tryPins p pins).isSome = true := by
  have scope : InScope left (allowed p pins) := fun j hj => fit.2 j (allowed_iff.mp hj).1
  have trimmed : Full left (allowed p pins) xs :=
    ⟨fun j hj => allowed_iff.mpr ⟨full.available hj,fun v hv => no v hv j hj⟩,
      full.leftUnique,full.rightUnique,full.count⟩
  cases result : tryPins p pins with
  | none =>
    unfold tryPins at result
    rw [fit.1] at result
    exact (full_pick_none scope result ⟨xs,trimmed⟩).elim
  | some => rfl

theorem avoids_name_subset {p : Profile} {pins : List Nat} {xs : List Job}
    (home : pins ⊆ p.2) : AvoidsNames p pins xs ↔ ∀ v ∈ pins, v ∉ exposure p xs := by
  constructor
  · intro no v hv hv'
    obtain ⟨_,j,hj,bad⟩ := exposure_iff.mp hv'
    exact Bool.false_ne_true ((no v hv j hj).symm.trans bad)
  · intro no v hv j hj
    apply Bool.eq_false_of_not_eq_true
    intro bad
    exact no v hv (exposure_iff.mpr ⟨home hv,j,hj,bad⟩)

theorem try_pins_downward {p : Profile} {left : List Clause'} (fit : Fits p left)
    {pins more : List Nat} (sub : pins ⊆ more) (hit : (tryPins p more).isSome = true) :
    (tryPins p pins).isSome = true := by
  cases eq : tryPins p more with
  | none => simp [eq] at hit
  | some xs =>
    obtain ⟨full,avoids⟩ := try_pins_sound fit eq
    exact try_pins_exists fit full (fun v hv => avoids v (sub hv))

private theorem pin_step_bounds (p : Profile) (pins : List Nat) (v : Nat) :
    pins ⊆ addPin p pins v ∧ (addPin p pins v).Sublist (v::pins) := by
  unfold addPin
  split
  · exact ⟨fun _ h => List.mem_cons_of_mem _ h,List.Sublist.refl _⟩
  · exact ⟨fun _ h => h,List.sublist_cons_self ..⟩

private theorem greedy_core {p : Profile} {left : List Clause'} (fit : Fits p left)
    (scan start : List Nat) (live : (tryPins p start).isSome = true) :
    let endPins := scan.foldl (addPin p) start
    start ⊆ endPins ∧ endPins.Sublist (scan.reverse ++ start) ∧
      (tryPins p endPins).isSome = true ∧
      ∀ v ∈ scan, v ∉ endPins → (tryPins p (v::endPins)).isSome = false := by
  induction scan generalizing start with
  | nil =>
    exact ⟨fun _ h => h,List.Sublist.refl _,live,by simp⟩
  | cons v tail ih =>
    let next := addPin p start v
    have alive : (tryPins p next).isSome = true := by
      unfold next addPin
      split
      next found => exact found
      next => exact live
    obtain ⟨preserve,cap,existsPick,bad⟩ := ih next alive
    have thisStep := pin_step_bounds p start v
    have sub : next.Sublist (v::start) := thisStep.2
    have allSub := cap.trans (sub.append_left tail.reverse)
    refine ⟨fun _ hv => preserve (thisStep.1 hv),?_,existsPick,?_⟩
    · simpa only [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append,next] using allSub
    · intro x hx absent
      rcases List.mem_cons.mp hx with rfl | later
      · apply Bool.eq_false_of_not_eq_true
        intro thenCan
        have early : (tryPins p (x::start)).isSome = true :=
          try_pins_downward fit (fun y hy => by
            rcases List.mem_cons.mp hy with rfl | old
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (preserve (thisStep.1 old))) thenCan
        have was : x ∈ next := by
          simp [next,addPin,early]
        exact absent (preserve was)
      · exact bad x later absent

theorem minimal_pick_sound {p : Profile} {left : List Clause'} (fit : Fits p left)
    {initial : List Nat} {xs : List Job} (hit : minimalPick p initial = some xs) :
    Full left p.1.2.2 xs ∧ AvoidsNames p initial xs := by
  unfold minimalPick at hit
  split at hit
  next live =>
    obtain ⟨full,avoids⟩ := try_pins_sound fit hit
    exact ⟨full,fun v hv => avoids v ((greedy_core fit p.2 initial live).1 hv)⟩
  next => cases hit

theorem minimal_pick_exists {p : Profile} {left : List Clause'} (fit : Fits p left)
    {initial : List Nat} {xs : List Job} (full : Full left p.1.2.2 xs)
    (avoids : AvoidsNames p initial xs) : (minimalPick p initial).isSome = true := by
  have live := try_pins_exists fit full avoids
  simpa only [minimalPick,live,ite_true,greed] using (greedy_core fit p.2 initial live).2.2.1

def Minimal (p : Profile) (left : List Clause') (xs : List Job) : Prop :=
  ∀ ys, Full left p.1.2.2 ys → exposure p ys ⊆ exposure p xs → exposure p xs ⊆ exposure p ys

theorem minimal_pick_minimal {p : Profile} {left : List Clause'} (fit : Fits p left)
    {initial : List Nat} (within : initial ⊆ p.2)
    {xs : List Job} (hit : minimalPick p initial = some xs) : Minimal p left xs := by
  unfold minimalPick at hit
  split at hit
  next live =>
    obtain ⟨_,kept⟩ := try_pins_sound fit hit
    have summary := greedy_core fit p.2 initial live
    have finalIn : greed p initial ⊆ p.2 := by
      intro v hv
      rcases List.mem_append.mp (summary.2.1.subset hv) with fromOuter | fromInitial
      · exact List.mem_reverse.mp fromOuter
      · exact within fromInitial
    intro ys full dominance v blocked
    by_contra absent
    have inside := (exposure_iff.mp blocked).1
    have early : v ∉ greed p initial := fun h => (avoids_name_subset finalIn).mp kept v h blocked
    have impossible := summary.2.2.2 v inside early
    have can : AvoidsNames p (v::greed p initial) ys := by
      apply (avoids_name_subset (fun u hu => by
        rcases List.mem_cons.mp hu with rfl | past
        · exact inside
        · exact finalIn past)).mpr
      intro u hu denied
      rcases List.mem_cons.mp hu with rfl | past
      · exact absent denied
      · exact (avoids_name_subset finalIn).mp kept u past (dominance denied)
    exact Bool.false_ne_true (impossible.symm.trans (try_pins_exists fit full can))
  next => cases hit

private theorem second_evidence {p : Profile} {left : List Clause'} (fit : Fits p left)
    {first second : List Job} (hit : secondPick p first = some second) :
    Full left p.1.2.2 second ∧ Minimal p left second ∧
      ∃ v ∈ exposure p first, v ∉ exposure p second := by
  obtain ⟨_,v,_,decomposed,chosen,_⟩ := List.findSome?_eq_some_iff.mp hit
  have seen : v ∈ exposure p first := by rw [decomposed]; simp
  have inside := (exposure_iff.mp seen).1
  have within : [v] ⊆ p.2 := fun _ h => List.mem_singleton.mp h ▸ inside
  have ⟨full,avoid⟩ := minimal_pick_sound fit chosen
  exact ⟨full,minimal_pick_minimal fit within chosen,v,seen,(avoids_name_subset within).mp avoid v (by simp)⟩

theorem profile_modes_sound {p : Profile} {left : List Clause'} (fit : Fits p left)
    {m : Modes} (reported : profileModes p = some m) {b : Bool} {xs : List Job}
    (chosen : useMode m b = some xs) : Full left p.1.2.2 xs ∧ Minimal p left xs := by
  unfold profileModes at reported
  split at reported
  next => cases reported; cases b <;> cases chosen
  next first yes =>
    have firstEvidence : Full left p.1.2.2 first ∧ Minimal p left first :=
      ⟨(minimal_pick_sound fit yes).1,minimal_pick_minimal fit (by simp) yes⟩
    split at reported
    next =>
      cases reported
      cases b with
      | true => cases chosen
      | false =>
        change some first = some xs at chosen
        cases chosen
        exact firstEvidence
    next second alt =>
      split at reported
      next => cases reported
      next =>
        cases reported
        cases b with
        | false =>
          change some first = some xs at chosen
          cases chosen
          exact firstEvidence
        | true =>
          change some second = some xs at chosen
          cases chosen
          have other := second_evidence fit alt
          exact ⟨other.1,other.2.1⟩

private theorem cant_omit_of_no_second {p : Profile} {left : List Clause'} (fit : Fits p left)
    {first xs : List Job} (full : Full left p.1.2.2 xs) (no : secondPick p first = none) :
    exposure p first ⊆ exposure p xs := by
  intro v hv
  by_contra absent
  have within : [v] ⊆ p.2 := fun _ h => List.mem_singleton.mp h ▸ (exposure_iff.mp hv).1
  have permits : AvoidsNames p [v] xs := (avoids_name_subset within).mpr (by simpa using absent)
  have yes := minimal_pick_exists fit full permits
  have never := List.findSome?_eq_none_iff.mp no v hv
  simp [never] at yes

private theorem cant_omit_both {p : Profile} {left : List Clause'} (fit : Fits p left)
    {first second xs : List Job} (full : Full left p.1.2.2 xs)
    (no : thirdTest p first second = false) :
    exposure p first ⊆ exposure p xs ∨ exposure p second ⊆ exposure p xs := by
  classical
  by_cases one : exposure p first ⊆ exposure p xs
  · exact Or.inl one
  · by_cases two : exposure p second ⊆ exposure p xs
    · exact Or.inr two
    · exfalso
      have missingA : ¬ ∀ v : Nat, v ∈ exposure p first → v ∈ exposure p xs := one
      have missingB : ¬ ∀ v : Nat, v ∈ exposure p second → v ∈ exposure p xs := two
      push Not at missingA missingB
      obtain ⟨v,hv,awayV⟩ := missingA
      obtain ⟨w,hw,awayW⟩ := missingB
      have within : [v,w] ⊆ p.2 := by
        intro u hu
        rcases List.mem_pair.mp hu with rfl | rfl
        · exact (exposure_iff.mp hv).1
        · exact (exposure_iff.mp hw).1
      have permit : AvoidsNames p [v,w] xs := (avoids_name_subset within).mpr (by simpa using And.intro awayV awayW)
      exact Bool.false_ne_true (no.symm.trans
        (List.any_eq_true.mpr ⟨v,hv,List.any_eq_true.mpr ⟨w,hw,try_pins_exists fit full permit⟩⟩))

theorem profile_modes_cover {p : Profile} {left : List Clause'} (fit : Fits p left)
    {m : Modes} (reported : profileModes p = some m) {xs : List Job} (full : Full left p.1.2.2 xs) :
    ∃ b ys, useMode m b = some ys ∧ exposure p ys ⊆ exposure p xs := by
  unfold profileModes at reported
  split at reported
  next noneFound =>
    have yes := minimal_pick_exists fit (initial := []) full (by simp [AvoidsNames])
    simp [noneFound] at yes
  next first yes =>
    split at reported
    next no =>
      cases reported
      exact ⟨false,first,rfl,cant_omit_of_no_second fit full no⟩
    next second alt =>
      split at reported
      next => cases reported
      next ok =>
        cases reported
        rcases cant_omit_both fit full (Bool.eq_false_of_not_eq_true ok) with left | right
        · exact ⟨false,first,rfl,left⟩
        · exact ⟨true,second,rfl,right⟩

theorem safe_modes_sound {p : Profile} {left : List Clause'} (fit : Fits p left)
    {m : Modes} (reported : safeProfileModes p = some m) {xs : List Job} {b : Bool}
    (chosen : useMode m b = some xs) : Full left p.1.2.2 xs ∧ Safe p.1.1 xs := by
  have facts := Option.filter_eq_some_iff.mp reported
  have full := (profile_modes_sound fit facts.1 chosen).1
  have no : incompatible p.1.1 xs xs = false := by
    have neither : (incompatible p.1.1 (m.1.getD []) (m.1.getD []) ||
        incompatible p.1.1 (m.2.getD []) (m.2.getD [])) = false := by
      simpa only [Bool.not_eq_true'] using facts.2
    have ⟨first,second⟩ := Bool.or_eq_false_iff.mp neither
    cases b with
    | false => change m.1 = some xs at chosen; simpa only [chosen,Option.getD_some] using first
    | true => change m.2 = some xs at chosen; simpa only [chosen,Option.getD_some] using second
  refine ⟨full,?_⟩
  intro a ha b hb apart
  apply Bool.eq_false_of_not_eq_true
  intro denied
  have resources : rightKey a ≠ rightKey b := fun eq => apart (congrArg leftKey (List.inj_on_of_nodup_map full.rightUnique ha hb eq))
  have conflict : disagrees p.1.1 a b = true := by simp [disagrees,apart,resources,denied]
  exact Bool.false_ne_true (no.symm.trans
    (List.any_eq_true.mpr ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,conflict⟩⟩))

theorem safe_modes_cover {p : Profile} {left : List Clause'} (fit : Fits p left)
    {m : Modes} (reported : safeProfileModes p = some m) {xs : List Job} (full : Full left p.1.2.2 xs) :
    ∃ b ys, useMode m b = some ys ∧ exposure p ys ⊆ exposure p xs :=
  profile_modes_cover fit (Option.filter_eq_some_iff.mp reported).1 full

#print axioms try_pins_sound
#print axioms try_pins_exists
#print axioms minimal_pick_minimal
#print axioms profile_modes_sound
#print axioms profile_modes_cover
#print axioms safe_modes_sound
#print axioms safe_modes_cover

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure
