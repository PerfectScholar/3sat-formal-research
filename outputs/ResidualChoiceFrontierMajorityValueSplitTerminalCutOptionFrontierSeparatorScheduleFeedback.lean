import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorPatternGuardNative
import ResidualScopeGuardPrivateNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.ScheduleFeedback

open Cslib.Logic.PL

set_option maxHeartbeats 1700000

abbrev Observation := List Bool × (Bool × Option Bool)

def observeAt (cap : Nat) (q : Query) (ns : List Nat) (e : List Bool × Bool) : Observation :=
  (e.1,e.2,(PatternGuard.probe cap q ns e).2)

def observe (width cap : Nat) (q : Query) (base : CNF Nat) (ns : List Nat) : List Observation :=
  (PatternGuard.schedule width base ns).map (observeAt cap q ns)

def possible (entry : Observation) : Bool := entry.2.1 && !(entry.2.2 == some false)

def bit (ns : List Nat) (w : List Bool) (x : Nat) : Bool :=
  (((ns.zip w).find? fun l => l.1 == x).map Prod.snd).getD false

theorem bit_model (a : Nat → Bool) {ns : List Nat} {x : Nat} (used : x ∈ ns) :
    bit ns (ns.map a) x = a x := by
  induction ns with
  | nil => exact (List.not_mem_nil used).elim
  | cons first rest ih =>
    by_cases same : first = x
    · subst first
      simp [bit]
    · have tail := (List.mem_cons.mp used).resolve_left (Ne.symm same)
      simpa [bit,List.find?_cons,beq_iff_eq,same] using ih tail

theorem clause_model (a : Nat → Bool) {ns : List Nat} {r : Cslib.Logic.PL.Clause Nat}
    (inside : ∀ l ∈ r,l.1 ∈ ns) :
    r.eval (bit ns (ns.map a)) = r.eval a := by
  rw [Bool.eq_iff_iff,Cslib.Logic.PL.Clause.eval_eq_true_iff,Cslib.Logic.PL.Clause.eval_eq_true_iff]
  constructor <;> rintro ⟨l,used,eq⟩
  · exact ⟨l,used,(bit_model a (inside l used)).symm.trans eq⟩
  · exact ⟨l,used,(bit_model a (inside l used)).trans eq⟩

def learn (ns : List Nat) (observed : List Observation) : CNF Nat :=
  (BinaryCoreSummary.catalog ns).filter fun r => observed.all fun entry =>
    !possible entry || r.eval (bit ns entry.1)

def recover (ns : List Nat) (observed : List Observation) : Option (CNF Nat) :=
  Binary.summarize ns (observed.map fun e => (e.1,e.2.2))

theorem recover_eq (width cap : Nat) (q : Query) (base : CNF Nat) (ns : List Nat) :
    recover ns (observe width cap q base ns) =
      PatternGuard.run cap q ns (PatternGuard.schedule width base ns) := by
  unfold recover observe PatternGuard.run
  rw [List.map_map]
  rfl

theorem learn_width (ns : List Nat) (observed : List Observation) :
    ∀ r ∈ learn ns observed,r.length ≤ 2 :=
  fun r used => ((BinaryCoreSummary.catalog_spec ns r).mp (List.mem_filter.mp used).1).1

theorem learn_sound {width cap : Nat} {q : Query} {base : CNF Nat} {ns : List Nat}
    (fit : ns.length ≤ width) (small : ∀ r ∈ base,r.length ≤ 2) {a : Nat → Bool}
    (baseModel : base.eval a = true) (localModel : Pinned (conditioned q ns (ns.map a))) :
    (learn ns (observe width cap q base ns)).eval a = true := by
  let word := ns.map a
  have full : word.length = ns.length := List.length_map _
  have alive : PatternGuard.viable base ns word = true :=
    (PatternGuard.viable_exact small full).mpr ⟨a,baseModel,rfl⟩
  have listed : word ∈ casesAt width ns := by
    rw [casesAt_exact fit,words_exact]
    exact full
  let evidence := observeAt cap q ns (word,PatternGuard.viable base ns word)
  have seen : evidence ∈ observe width cap q base ns :=
    List.mem_map_of_mem (List.mem_map_of_mem listed)
  have notDenied : Dominance.solve cap (conditioned q ns word) ≠ some false := by
    intro denied
    have invalid := (Dominance.solve_sound denied).mpr localModel
    contradiction
  have kept : possible evidence = true := by
    change (PatternGuard.viable base ns word && !((if PatternGuard.viable base ns word then
      Dominance.solve cap (conditioned q ns word) else some true) == some false)) = true
    rw [alive]
    simp [notDenied]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨candidate,passes⟩ := List.mem_filter.mp used
  have accepted := List.all_eq_true.mp passes _ seen
  rw [kept] at accepted
  have within := ((BinaryCoreSummary.catalog_spec ns r).mp candidate).2
  have value : r.eval (bit ns word) = true := by
    simpa [evidence,observeAt] using accepted
  change r.eval (bit ns (ns.map a)) = true at value
  rw [clause_model a within] at value
  exact value

def strengthen (base : CNF Nat) (ns : List Nat) (observed : List Observation) : CNF Nat :=
  base ++ learn ns observed

theorem strengthen_entails (base : CNF Nat) (ns : List Nat) (observed : List Observation)
    (a : Nat → Bool) (model : (strengthen base ns observed).eval a = true) : base.eval a = true := by
  rw [strengthen,CNF.eval_append,Bool.and_eq_true] at model
  exact model.1

theorem strengthen_width {base : CNF Nat} (small : ∀ r ∈ base,r.length ≤ 2)
    (ns : List Nat) (observed : List Observation) : ∀ r ∈ strengthen base ns observed,r.length ≤ 2 :=
  fun r used => (List.mem_append.mp used).elim (small r) (learn_width ns observed r)

theorem strengthen_model {width cap : Nat} {q : Query} {base : CNF Nat} {ns : List Nat}
    (fit : ns.length ≤ width) (small : ∀ r ∈ base,r.length ≤ 2) (a : Nat → Bool)
    (localModel : Pinned (conditioned q ns (ns.map a))) :
    (strengthen base ns (observe width cap q base ns)).eval a = true ↔ base.eval a = true := by
  refine ⟨strengthen_entails base ns _ a,fun h => ?_⟩
  rw [strengthen,CNF.eval_append,Bool.and_eq_true]
  exact ⟨h,learn_sound fit small h localModel⟩

theorem strengthen_calls {width : Nat} {base : CNF Nat} {ns target : List Nat}
    (fit : target.length ≤ width) (small : ∀ r ∈ base,r.length ≤ 2) (observed : List Observation) :
    PatternGuard.callCount (PatternGuard.schedule width (strengthen base ns observed) target) ≤
      PatternGuard.callCount (PatternGuard.schedule width base target) :=
  PatternGuard.callCount_mono fit (strengthen_width small ns observed) small
    (strengthen_entails base ns observed)

def step (width cap : Nat) (q : Query) (base : CNF Nat) (ns : List Nat) : CNF Nat × Option (CNF Nat) :=
  let reports := observe width cap q base ns
  (strengthen base ns reports,recover ns reports)

theorem step_report (width cap : Nat) (q : Query) (base : CNF Nat) (ns : List Nat) :
    (step width cap q base ns).2 = PatternGuard.run cap q ns (PatternGuard.schedule width base ns) :=
  recover_eq width cap q base ns

theorem step_preserves {width cap : Nat} {q : Query} {base : CNF Nat} {ns : List Nat}
    (fit : ns.length ≤ width) (small : ∀ r ∈ base,r.length ≤ 2) (a : Nat → Bool)
    (localModel : Pinned (conditioned q ns (ns.map a))) :
    (step width cap q base ns).1.eval a = true ↔ base.eval a = true :=
  strengthen_model fit small a localModel

theorem callCount_strict {width : Nat} {ns : List Nat} {strong weak : CNF Nat}
    (fit : ns.length ≤ width) (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true)
    (removed : ∃ w ∈ casesAt width ns, PatternGuard.viable weak ns w = true ∧
      PatternGuard.viable strong ns w = false) :
    PatternGuard.callCount (PatternGuard.schedule width strong ns) <
      PatternGuard.callCount (PatternGuard.schedule width weak ns) := by
  let ws := casesAt width ns
  have agrees (w : List Bool) (used : w ∈ ws) (seen : PatternGuard.viable strong ns w = true) :
      PatternGuard.viable weak ns w = true := by
    change w ∈ casesAt width ns at used
    rw [casesAt_exact fit,words_exact] at used
    obtain ⟨a,valid,signs⟩ := (PatternGuard.viable_exact small used).mp seen
    exact (PatternGuard.viable_exact oldSmall used).mpr ⟨a,entails a valid,signs⟩
  have same : (ws.filter (PatternGuard.viable weak ns)).filter (PatternGuard.viable strong ns) =
      ws.filter (PatternGuard.viable strong ns) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro w used
    cases seen : PatternGuard.viable strong ns w
    · simp
    · simp [agrees w used seen]
  rw [PatternGuard.callCount_exact,PatternGuard.callCount_exact]
  change (ws.filter (PatternGuard.viable strong ns)).length < (ws.filter (PatternGuard.viable weak ns)).length
  rw [← same]
  obtain ⟨w,used,old,dropped⟩ := removed
  exact List.length_filter_lt_length_iff_exists.mpr ⟨w,List.mem_filter.mpr ⟨used,old⟩,by simp [dropped]⟩

def totalCalls (width : Nat) (base : CNF Nat) (scopes : List (List Nat)) : Nat :=
  (scopes.map fun ns => PatternGuard.callCount (PatternGuard.schedule width base ns)).sum

theorem totalCalls_mono {width : Nat} {strong weak : CNF Nat} {scopes : List (List Nat)}
    (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true)
    (fit : ∀ ns ∈ scopes, ns.length ≤ width) :
    totalCalls width strong scopes ≤ totalCalls width weak scopes := by
  induction scopes with
  | nil => simp [totalCalls]
  | cons ns rest ih =>
    have head := PatternGuard.callCount_mono (fit ns List.mem_cons_self) small oldSmall entails
    have tail := ih (fun s used => fit s (List.mem_cons_of_mem _ used))
    exact Nat.add_le_add head tail

theorem totalCalls_strict {width : Nat} {strong weak : CNF Nat} {scopes : List (List Nat)}
    (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true)
    (fit : ∀ ns ∈ scopes, ns.length ≤ width) {ns : List Nat} (atScope : ns ∈ scopes)
    (removed : ∃ w ∈ casesAt width ns, PatternGuard.viable weak ns w = true ∧
      PatternGuard.viable strong ns w = false) :
    totalCalls width strong scopes < totalCalls width weak scopes := by
  induction scopes with
  | nil => exact (List.not_mem_nil atScope).elim
  | cons head tail ih =>
    have hFit := fit head List.mem_cons_self
    have tFit : ∀ s ∈ tail, s.length ≤ width := fun s used => fit s (List.mem_cons_of_mem _ used)
    rcases List.mem_cons.mp atScope with rfl | later
    · exact Nat.add_lt_add_of_lt_of_le (callCount_strict hFit small oldSmall entails removed)
        (totalCalls_mono small oldSmall entails tFit)
    · exact Nat.add_lt_add_of_le_of_lt (PatternGuard.callCount_mono hFit small oldSmall entails)
        (ih tFit later)

theorem totalCalls_bound (width : Nat) (base : CNF Nat) {scopes : List (List Nat)}
    (fit : ∀ ns ∈ scopes, ns.length ≤ width) : totalCalls width base scopes ≤ 2^width * scopes.length := by
  induction scopes with
  | nil => simp [totalCalls]
  | cons ns rest ih =>
    have small := fit ns List.mem_cons_self
    have head : PatternGuard.callCount (PatternGuard.schedule width base ns) ≤ 2^width := by
      rw [PatternGuard.callCount_exact]
      calc
        _ ≤ (casesAt width ns).length := List.length_filter_le ..
        _ = 2^ns.length := assignments_count small
        _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) small
    have tail := ih (fun s used => fit s (List.mem_cons_of_mem _ used))
    change PatternGuard.callCount (PatternGuard.schedule width base ns) + totalCalls width base rest ≤
      2^width * (rest.length + 1)
    rw [Nat.mul_succ]
    omega

theorem strict_round_limit (width : Nat) (scopes : List (List Nat)) (sequence : Nat → CNF Nat)
    (n : Nat) (progress : ∀ i < n,
      totalCalls width (sequence (i+1)) scopes < totalCalls width (sequence i) scopes) :
    n + totalCalls width (sequence n) scopes ≤ totalCalls width (sequence 0) scopes := by
  induction n with
  | zero => simp
  | succ n ih =>
    have former := ih (fun i hi => progress i (hi.trans (Nat.lt_succ_self n)))
    have decrease := progress n (Nat.lt_succ_self _)
    omega

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.ScheduleFeedback
