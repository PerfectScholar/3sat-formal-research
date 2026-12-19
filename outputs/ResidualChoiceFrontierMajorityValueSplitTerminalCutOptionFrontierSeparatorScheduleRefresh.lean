import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorScheduleFeedbackNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorSharedSchedulesNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.ScheduleRefresh

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1600000

abbrev Plan := SharedSchedules.Plan
abbrev Table := SharedSchedules.Table

def refresh (base : CNF Nat) (ns : List Nat) (old : Plan) : Plan :=
  old.map fun e => (e.1,if e.2 then PatternGuard.viable base ns e.1 else false)

def refreshTable (base : CNF Nat) (old : Table) : Table :=
  old.map fun e => (e.1,refresh base e.1 e.2)

theorem viable_of_entails {strong weak : CNF Nat} {ns : List Nat} {word : List Bool}
    (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true)
    (full : word.length = ns.length) (kept : PatternGuard.viable strong ns word = true) :
    PatternGuard.viable weak ns word = true := by
  obtain ⟨a,model,agrees⟩ := (PatternGuard.viable_exact small full).mp kept
  exact (PatternGuard.viable_exact oldSmall full).mpr ⟨a,entails a model,agrees⟩

theorem refresh_eq {width : Nat} {strong weak : CNF Nat} {ns : List Nat}
    (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true)
    (fit : ns.length ≤ width) :
    refresh strong ns (PatternGuard.schedule width weak ns) = PatternGuard.schedule width strong ns := by
  unfold refresh PatternGuard.schedule
  rw [List.map_map]
  apply List.map_congr_left
  intro w used
  rw [casesAt_exact fit,words_exact] at used
  change (w,if PatternGuard.viable weak ns w then PatternGuard.viable strong ns w else false) =
    (w,PatternGuard.viable strong ns w)
  cases seen : PatternGuard.viable weak ns w
  · have dropped : PatternGuard.viable strong ns w = false := by
      cases h : PatternGuard.viable strong ns w
      · rfl
      · have impossible := viable_of_entails small oldSmall entails used h
        rw [seen] at impossible
        contradiction
    simp [dropped]
  · simp

theorem refreshTable_eq {strong weak : CNF Nat} {scopes : List (List Nat)}
    (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true)
    (fit : ∀ ns ∈ scopes,ns.length ≤ 3) :
    refreshTable strong (SharedSchedules.plans weak scopes) = SharedSchedules.plans strong scopes := by
  unfold refreshTable SharedSchedules.plans
  rw [List.map_map]
  apply List.map_congr_left
  intro ns used
  exact congrArg (Prod.mk ns) (refresh_eq small oldSmall entails (fit ns used))

theorem refresh_after_step {width cap : Nat} {q : Query} {base : CNF Nat} {ns : List Nat}
    {scopes : List (List Nat)} (small : ∀ r ∈ base,r.length ≤ 2)
    (fit : ∀ scope ∈ scopes,scope.length ≤ 3) :
    let next := (ScheduleFeedback.step width cap q base ns).1
    refreshTable next (SharedSchedules.plans base scopes) = SharedSchedules.plans next scopes :=
  refreshTable_eq (ScheduleFeedback.strengthen_width small ns _) small
    (ScheduleFeedback.strengthen_entails base ns _) fit

theorem schedule_stable {width : Nat} {strong weak : CNF Nat} {ns : List Nat}
    (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true)
    (fit : ns.length ≤ width) :
    PatternGuard.callCount (PatternGuard.schedule width strong ns) =
      PatternGuard.callCount (PatternGuard.schedule width weak ns) ↔
    PatternGuard.schedule width strong ns = PatternGuard.schedule width weak ns := by
  refine ⟨?_,congrArg PatternGuard.callCount⟩
  intro sameSize
  unfold PatternGuard.schedule
  apply List.map_congr_left
  intro w used
  have full : w.length = ns.length := (words_exact.mp ((casesAt_exact fit) ▸ used))
  apply congrArg (Prod.mk w)
  cases strongBit : PatternGuard.viable strong ns w
  · cases weakBit : PatternGuard.viable weak ns w
    · rfl
    · have loss := ScheduleFeedback.callCount_strict fit small oldSmall entails ⟨w,used,weakBit,strongBit⟩
      exact (Nat.ne_of_lt loss sameSize).elim
  · exact (viable_of_entails small oldSmall entails full strongBit).symm

def recheckCount (old : Table) : Nat :=
  (old.map fun e => PatternGuard.callCount e.2).sum

theorem recheckCount_eq (base : CNF Nat) (scopes : List (List Nat)) :
    recheckCount (SharedSchedules.plans base scopes) = ScheduleFeedback.totalCalls 3 base scopes := by
  unfold recheckCount SharedSchedules.plans ScheduleFeedback.totalCalls
  rw [List.map_map]
  rfl

theorem table_stable {strong weak : CNF Nat} {scopes : List (List Nat)}
    (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true)
    (fit : ∀ ns ∈ scopes,ns.length ≤ 3) :
    ScheduleFeedback.totalCalls 3 strong scopes = ScheduleFeedback.totalCalls 3 weak scopes ↔
      SharedSchedules.plans strong scopes = SharedSchedules.plans weak scopes := by
  constructor
  · intro total
    induction scopes with
    | nil => rfl
    | cons ns rest ih =>
      have headFit := fit ns List.mem_cons_self
      have tailFit : ∀ s ∈ rest,s.length ≤ 3 := fun s used => fit s (List.mem_cons_of_mem _ used)
      let a := PatternGuard.callCount (PatternGuard.schedule 3 strong ns)
      let b := PatternGuard.callCount (PatternGuard.schedule 3 weak ns)
      let c := ScheduleFeedback.totalCalls 3 strong rest
      let d := ScheduleFeedback.totalCalls 3 weak rest
      change a + c = b + d at total
      have ab : a ≤ b := PatternGuard.callCount_mono headFit small oldSmall entails
      have cd : c ≤ d := ScheduleFeedback.totalCalls_mono small oldSmall entails tailFit
      have head := (schedule_stable small oldSmall entails headFit).mp (show a = b by omega)
      have tail := ih tailFit (show c = d by omega)
      change (ns,_) :: SharedSchedules.plans strong rest = (ns,_) :: SharedSchedules.plans weak rest
      rw [head,tail]
  · intro same
    exact (recheckCount_eq strong scopes).symm.trans ((congrArg recheckCount same).trans (recheckCount_eq weak scopes))

section
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev B := encBool
private abbrev K := encList encNat
private abbrev W := encList B
private abbrev E := encPair W B
private abbrev P := encList E
private abbrev H := encPair K P
private abbrev C := encList H
private abbrev X := encPair encCNF (encPair K P)

attribute [local irreducible] refresh refreshTable PatternGuard.viable

theorem refresh_poly : ComputableInPolyTime (fun p : CNF Nat × (List Nat × Plan) => refresh p.1 p.2.1 p.2.2)
    X P := by
  let c := fst X E
  let e := snd X E
  let arg := c.fst'.prod (c.snd'.fst'.prod e.fst')
  have check := PatternGuard.viable_poly.comp arg
  have row := e.fst'.prod (e.snd'.ite check (const false))
  exact (mapWithInput (f := fun (p : CNF Nat × (List Nat × Plan)) e =>
    (e.1,if e.2 then PatternGuard.viable p.1 p.2.1 e.1 else false))
    (snd encCNF (encPair K P)).snd' row).of_enc_eq (fun _ => by unfold refresh; rfl)

theorem refreshTable_poly : ComputableInPolyTime (fun p : CNF Nat × Table => refreshTable p.1 p.2)
    (encPair encCNF C) C := by
  let z := encPair encCNF C
  let entry := snd z H
  have answers := refresh_poly.comp ((fst z H).fst'.prod entry)
  exact (mapWithInput (f := fun (p : CNF Nat × Table) e => (e.1,refresh p.1 e.1 e.2))
    (snd encCNF C) (entry.fst'.prod answers)).of_enc_eq (fun _ => by unfold refreshTable; rfl)

end

section
set_option maxHeartbeats 2500000

def firstGuard : CNF Nat := [[(2,true),(3,true)]]

def nextGuard : CNF Nat := firstGuard ++ [[(3,true)]]

def sampleScopes : List (List Nat) := [[2,3,5]]

theorem refresh_check_example :
    SharedSchedules.checkCount sampleScopes = 8 ∧
    recheckCount (SharedSchedules.plans firstGuard sampleScopes) = 6 ∧
    recheckCount (refreshTable nextGuard (SharedSchedules.plans firstGuard sampleScopes)) = 4 := by decide

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.ScheduleRefresh
