import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorScheduleRefresh

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.ObservationCache

open ScheduleFeedback (Observation observe observeAt recover learn)
open SharedSchedules (Plan Table)
open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1600000

def retag (old : Observation) (entry : List Bool × Bool) : Observation :=
  (entry.1,entry.2,if entry.2 then old.2.2 else some true)

def overlay (old : List Observation) (plan : Plan) : List Observation :=
  List.zipWith retag old plan

theorem overlay_exact {width cap : Nat} {q : Query} {ns : List Nat} {strong weak : CNF Nat}
    (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true)
    (fit : ns.length ≤ width) :
    overlay (observe width cap q weak ns) (PatternGuard.schedule width strong ns) = observe width cap q strong ns := by
  simp only [overlay,observe,PatternGuard.schedule,List.map_map,List.zipWith_map,List.zipWith_self]
  apply List.map_congr_left
  intro w used
  rw [casesAt_exact fit,words_exact] at used
  change retag (observeAt cap q ns (w,PatternGuard.viable weak ns w)) (w,PatternGuard.viable strong ns w) =
    observeAt cap q ns (w,PatternGuard.viable strong ns w)
  cases h : PatternGuard.viable strong ns w
  · rfl
  · rw [ScheduleRefresh.viable_of_entails small oldSmall entails used h]
    rfl

theorem recover_known (ns : List Nat) (observed : List Observation) :
    (recover ns observed).isSome = true ↔ ∀ r ∈ observed,r.2.2.isSome = true := by
  unfold recover Binary.summarize
  rw [List.all_map]
  change (if observed.all (fun r => r.2.2.isSome) then some _ else none).isSome = true ↔ _
  rw [← List.all_eq_true]
  cases observed.all (fun r => r.2.2.isSome) <;> simp

theorem overlay_recovers {width cap : Nat} {q : Query} {ns : List Nat} {strong weak : CNF Nat}
    (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true) (fit : ns.length ≤ width) :
    recover ns (overlay (observe width cap q weak ns) (PatternGuard.schedule width strong ns)) =
      PatternGuard.run cap q ns (PatternGuard.schedule width strong ns) := by
  rw [overlay_exact small oldSmall entails fit,ScheduleFeedback.recover_eq]

theorem overlay_ready {width cap : Nat} {q : Query} {ns : List Nat} {strong weak : CNF Nat}
    (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true) (fit : ns.length ≤ width)
    (done : ∀ w ∈ casesAt width ns, PatternGuard.viable strong ns w = true →
      ∃ answer, Dominance.solve cap (conditioned q ns w) = some answer) :
    ∃ g,recover ns (overlay (observe width cap q weak ns) (PatternGuard.schedule width strong ns)) = some g := by
  rw [overlay_exact small oldSmall entails fit]
  have ready : (recover ns (observe width cap q strong ns)).isSome = true := (recover_known ..).mpr (by
    intro e used
    obtain ⟨entry,scheduled,rfl⟩ := List.mem_map.mp used
    obtain ⟨w,listed,rfl⟩ := List.mem_map.mp scheduled
    unfold observeAt PatternGuard.probe
    by_cases keep : PatternGuard.viable strong ns w = true
    · obtain ⟨_,answer⟩ := done w listed keep
      exact congrArg Option.isSome (show (if PatternGuard.viable strong ns w then
        Dominance.solve cap (conditioned q ns w) else some true) = some _ from
        (ite_eq_left keep).trans answer)
    · simp [ite_eq_right keep])
  cases out : recover ns (observe width cap q strong ns) with
  | none => simp [out] at ready
  | some g => exact ⟨g,rfl⟩

section
open Turing.MultiTapeTM ComputableInPolyTime

abbrev encObservation := encPair (encList encBool) (encPair encBool (encOption encBool))
abbrev encObserved := encList encObservation
abbrev encEntry := encPair (encList encBool) encBool
abbrev encPlan := encList encEntry

attribute [local irreducible] retag overlay

theorem retag_poly : ComputableInPolyTime (fun p : Observation × (List Bool × Bool) => retag p.1 p.2)
    (encPair encObservation encEntry) encObservation := by
  let prev := fst encObservation encEntry
  let entry := snd encObservation encEntry
  let answer := entry.snd'.ite prev.snd'.snd' (const (some true))
  exact (entry.fst'.prod (entry.snd'.prod answer)).of_enc_eq (fun _ => by unfold retag; rfl)

theorem overlay_poly : ComputableInPolyTime (fun p : List Observation × Plan => overlay p.1 p.2)
    (encPair encObserved encPlan) encObserved := by
  exact ((map retag_poly).comp (zip encObservation encEntry)).of_enc_eq (fun p => by
    unfold overlay
    exact congrArg encObserved (List.map_uncurry_zip_eq_zipWith (f := retag) (l := p.1) (l' := p.2)).symm)

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.ObservationCache
