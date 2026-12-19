import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorObservationCache

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.FeedbackRounds

open Cslib.Logic.PL
open SignedSharing (Source)
open ScheduleFeedback (Observation observe observeAt learn recover)
open SharedSchedules (Job jobs keys plans lookup)

set_option maxHeartbeats 1900000

abbrev Entry := List Nat × List Observation
abbrev Bank := List Entry
abbrev State := CNF Nat × (SharedSchedules.Table × Bool)

def capture (cap : Nat) (pins : Ports.Ends) (table : SharedSchedules.Table) (j : Job) : Entry :=
  (j.1,((lookup table j.1).getD []).map (observeAt cap (j.2,pins) j.1))

def view (table : SharedSchedules.Table) (entry : Entry) : List Observation :=
  ObservationCache.overlay entry.2 ((lookup table entry.1).getD [])

def hints (bank : Bank) (table : SharedSchedules.Table) : CNF Nat :=
  bank.flatMap fun entry => learn entry.1 (view table entry)

def catalogBank (bank : Bank) : CNF Nat :=
  bank.flatMap fun entry => BinaryCoreSummary.catalog entry.1

def advance (bank : Bank) (state : State) : State :=
  if state.2.2 then state
  else
    let next := state.1 ++ hints bank state.2.1
    let table := ScheduleRefresh.refreshTable next state.2.1
    (next,table,table == state.2.1)

def prepareRounds (cap : Nat) (pins : Ports.Ends) (base : CNF Nat) (todo : List Job) : Bank × State :=
  let table := plans base (keys todo)
  (todo.map (capture cap pins table),(base,table,false))

def budget (todo : List Job) : Nat := 8 * (keys todo).length + 1

def iterate (todo : List Job) (prepared : Bank × State) : State :=
  (advance prepared.1)^[budget todo] prepared.2

def finish (d : Shared.Layout) (bank : Bank) (s : State) : Option (CNF Nat) :=
  Binary.assemble d.1 (some s.1 :: ((d.2.2.1.map (GroundContext.formReport d.1)) ++
    bank.map (fun entry => recover entry.1 (view s.2.1 entry))))

def withJobs (cap : Nat) (d : Shared.Layout) (base : CNF Nat) (todo : List Job) : Option (CNF Nat) :=
  if todo.all (fun j => SharedSchedules.fits j.1) then
    let prepared := prepareRounds cap d.1 base todo
    finish d prepared.1 (iterate todo prepared)
  else none

def run (cap : Nat) (d : Shared.Layout) : Option (CNF Nat) :=
  (GuardedContext.seed cap d).bind fun base => withJobs cap d base (jobs d)

def compile (cap : Nat) (q : Query) (candidates : List Nat) : Option (CNF Nat) :=
  run cap (Shared.layout q (boundaryNames q candidates))

def solve (cap : Nat) (q : Query) (candidates : List Nat) : Option Bool :=
  (compile cap q candidates).bind GroundContext.answer

theorem keys_fit {todo : List Job} {ns : List Nat} (used : ns ∈ keys todo) : ns.length ≤ 3 :=
  of_decide_eq_true ((List.mem_filter.mp (List.mem_dedup.mp used)).2)

theorem scope_in_keys {todo : List Job} {j : Job} (used : j ∈ todo) (fit : j.1.length ≤ 3) : j.1 ∈ keys todo :=
  List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_map_of_mem used,decide_eq_true fit⟩)

theorem capture_exact {cap : Nat} {pins : Ports.Ends} (base : CNF Nat) {todo : List Job}
    {j : Job} (used : j ∈ todo) (fit : j.1.length ≤ 3) :
    capture cap pins (plans base (keys todo)) j = (j.1,observe 3 cap (j.2,pins) base j.1) := by
  unfold capture observe
  rw [SharedSchedules.lookup_exact base (scope_in_keys used fit)]
  rfl

theorem view_exact {cap : Nat} {pins : Ports.Ends} {strong weak : CNF Nat} {todo : List Job}
    (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true)
    {j : Job} (used : j ∈ todo) (fit : j.1.length ≤ 3) :
    view (plans strong (keys todo)) (capture cap pins (plans weak (keys todo)) j) =
      observe 3 cap (j.2,pins) strong j.1 := by
  rw [capture_exact weak used fit]
  unfold view
  rw [SharedSchedules.lookup_exact strong (scope_in_keys used fit)]
  exact ObservationCache.overlay_exact small oldSmall entails fit

theorem hints_width (bank : Bank) (table : SharedSchedules.Table) : ∀ r ∈ hints bank table,r.length ≤ 2 := by
  intro r used
  obtain ⟨entry,_,learned⟩ := List.mem_flatMap.mp used
  exact ScheduleFeedback.learn_width entry.1 (view table entry) r learned

theorem hints_sublist (bank : Bank) (table : SharedSchedules.Table) : (hints bank table).Sublist (catalogBank bank) := by
  induction bank with
  | nil => exact List.Sublist.slnil
  | cons entry rest ih => exact List.filter_sublist.append ih

theorem hints_sound {cap : Nat} {pins : Ports.Ends} {strong weak : CNF Nat} {todo : List Job}
    (small : ∀ r ∈ strong,r.length ≤ 2) (oldSmall : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true)
    (fit : ∀ j ∈ todo,j.1.length ≤ 3) {a : Nat → Bool} (guard : strong.eval a = true)
    (body : ∀ j ∈ todo,Pinned (conditioned (j.2,pins) j.1 (j.1.map a))) :
    (hints (todo.map (capture cap pins (plans weak (keys todo)))) (plans strong (keys todo))).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨entry,recorded,learned⟩ := List.mem_flatMap.mp used
  obtain ⟨j,inJobs,rfl⟩ := List.mem_map.mp recorded
  have scope : (capture cap pins (plans weak (keys todo)) j).1 = j.1 := rfl
  rw [scope,view_exact small oldSmall entails inJobs (fit j inJobs)] at learned
  exact (CNF.eval_eq_true_iff ..).mp (ScheduleFeedback.learn_sound (fit j inJobs) small guard (body j inJobs))
    r learned

def Valid (base : CNF Nat) (pins : Ports.Ends) (todo : List Job) (s : State) : Prop :=
  (∀ r ∈ s.1,r.length ≤ 2) ∧ (∀ a : Nat → Bool, s.1.eval a = true → base.eval a = true) ∧
    s.2.1 = plans s.1 (keys todo) ∧
    ∀ a : Nat → Bool, base.eval a = true →
      (∀ j ∈ todo,Pinned (conditioned (j.2,pins) j.1 (j.1.map a))) → s.1.eval a = true

theorem advance_valid {cap : Nat} {base : CNF Nat} {pins : Ports.Ends} {todo : List Job}
    (baseSmall : ∀ r ∈ base,r.length ≤ 2) (fit : ∀ j ∈ todo,j.1.length ≤ 3)
    {s : State} (valid : Valid base pins todo s) :
    Valid base pins todo (advance (prepareRounds cap pins base todo).1 s) := by
  unfold advance
  split
  · exact valid
  · let bank := (prepareRounds cap pins base todo).1
    let next := s.1 ++ hints bank s.2.1
    have width : ∀ r ∈ next,r.length ≤ 2 := by
      intro r used
      exact (List.mem_append.mp used).elim (valid.1 r) (hints_width bank s.2.1 r)
    have old (a : Nat → Bool) (h : next.eval a = true) : s.1.eval a = true := by
      change (s.1 ++ hints bank s.2.1).eval a = true at h
      rw [CNF.eval_append,Bool.and_eq_true] at h
      exact h.1
    refine ⟨width,fun a h => valid.2.1 a (old a h),?_,?_⟩
    · change ScheduleRefresh.refreshTable next s.2.1 = plans next (keys todo)
      rw [valid.2.2.1]
      exact ScheduleRefresh.refreshTable_eq width valid.1 old (fun _ => keys_fit)
    · intro a guard body
      have prev := valid.2.2.2 a guard body
      change (s.1 ++ hints bank s.2.1).eval a = true
      rw [CNF.eval_append,Bool.and_eq_true]
      have facts := hints_sound (cap := cap) valid.1 baseSmall valid.2.1 fit prev body
      rw [valid.2.2.1]
      exact ⟨prev,facts⟩

theorem rounds_valid {cap : Nat} {base : CNF Nat} {pins : Ports.Ends} {todo : List Job}
    (baseSmall : ∀ r ∈ base,r.length ≤ 2) (fit : ∀ j ∈ todo,j.1.length ≤ 3) (n : Nat) :
    Valid base pins todo ((advance (prepareRounds cap pins base todo).1)^[n] (prepareRounds cap pins base todo).2) := by
  induction n with
  | zero => exact ⟨baseSmall,fun _ h => h,rfl,fun _ h _ => h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact advance_valid baseSmall fit ih

def rank (s : State) : Nat := ScheduleRefresh.recheckCount s.2.1

theorem advance_halted (bank : Bank) {s : State} (halted : s.2.2 = true) : advance bank s = s := by
  rw [advance,ite_eq_left halted]

theorem advance_rank {bank : Bank} {s : State} {todo : List Job}
    (small : ∀ r ∈ s.1,r.length ≤ 2) (prior : s.2.1 = plans s.1 (keys todo))
    (active : (advance bank s).2.2 = false) : rank (advance bank s) < rank s := by
  have unhalted : ¬s.2.2 = true := by
    intro done
    rw [advance_halted bank done,done] at active
    contradiction
  let newer := s.1 ++ hints bank s.2.1
  let table := ScheduleRefresh.refreshTable newer s.2.1
  have chosen : advance bank s = (newer,table,table == s.2.1) := by
    rw [advance,ite_eq_right unhalted]
  have different : table ≠ s.2.1 := by
    intro equal
    rw [chosen] at active
    simp [equal] at active
  have nextSmall : ∀ r ∈ newer,r.length ≤ 2 := by
    intro r used
    exact (List.mem_append.mp used).elim (small r) (hints_width bank s.2.1 r)
  have entails (a : Nat → Bool) (h : newer.eval a = true) : s.1.eval a = true := by
    change (s.1 ++ hints bank s.2.1).eval a = true at h
    rw [CNF.eval_append,Bool.and_eq_true] at h
    exact h.1
  have fit : ∀ ns ∈ keys todo,ns.length ≤ 3 := fun _ => keys_fit
  have tables : table = plans newer (keys todo) := by
    unfold table
    rw [prior]
    exact ScheduleRefresh.refreshTable_eq nextSmall small entails fit
  have nextRank : rank (advance bank s) = ScheduleFeedback.totalCalls 3 newer (keys todo) := by
    rw [chosen]
    change ScheduleRefresh.recheckCount table = _
    rw [tables,ScheduleRefresh.recheckCount_eq]
  have oldRank : rank s = ScheduleFeedback.totalCalls 3 s.1 (keys todo) := by
    unfold rank
    rw [prior,ScheduleRefresh.recheckCount_eq]
  rw [nextRank,oldRank]
  apply Nat.lt_of_le_of_ne (ScheduleFeedback.totalCalls_mono nextSmall small entails fit)
  intro equal
  exact different (tables.trans (((ScheduleRefresh.table_stable nextSmall small entails fit).mp equal).trans prior.symm))

theorem active_round_bound {cap : Nat} {base : CNF Nat} {pins : Ports.Ends} {todo : List Job}
    (baseSmall : ∀ r ∈ base,r.length ≤ 2) (fit : ∀ j ∈ todo,j.1.length ≤ 3) (n : Nat) :
    let first := prepareRounds cap pins base todo
    let current := (advance first.1)^[n] first.2
    current.2.2 = false → n + rank current ≤ rank first.2 := by
  let first := prepareRounds cap pins base todo
  change ((advance first.1)^[n] first.2).2.2 = false →
    n + rank ((advance first.1)^[n] first.2) ≤ rank first.2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro active
    let prev := (advance first.1)^[n] first.2
    have before : prev.2.2 = false := by
      cases done : prev.2.2
      · rfl
      · change (advance first.1 prev).2.2 = false at active
        rw [advance_halted first.1 done,done] at active
        contradiction
    have state := rounds_valid (cap := cap) (pins := pins) baseSmall fit n
    have decrease : rank (advance first.1 prev) < rank prev := advance_rank state.1 state.2.2.1 active
    have reached : n + rank prev ≤ rank first.2 := ih before
    change n+1 + rank (advance first.1 prev) ≤ rank first.2
    omega

theorem iterate_halted {cap : Nat} {base : CNF Nat} {pins : Ports.Ends} {todo : List Job}
    (baseSmall : ∀ r ∈ base,r.length ≤ 2) (fit : ∀ j ∈ todo,j.1.length ≤ 3) :
    (iterate todo (prepareRounds cap pins base todo)).2.2 = true := by
  cases done : (iterate todo (prepareRounds cap pins base todo)).2.2
  · have traveled := active_round_bound (cap := cap) (pins := pins) baseSmall fit (budget todo) done
    have startBound : rank (prepareRounds cap pins base todo).2 ≤ 8 * (keys todo).length := by
      change ScheduleRefresh.recheckCount (plans base (keys todo)) ≤ _
      rw [ScheduleRefresh.recheckCount_eq]
      exact ScheduleFeedback.totalCalls_bound 3 base (fun _ => keys_fit)
    unfold budget at traveled
    omega
  · rfl

theorem scoped_entailment_at_same_plan {strong weak : CNF Nat} {ns : List Nat}
    {r : Cslib.Logic.PL.Clause Nat}
    (fit : ns.length ≤ 3) (small : ∀ c ∈ strong,c.length ≤ 2) (oldSmall : ∀ c ∈ weak,c.length ≤ 2)
    (inside : ∀ l ∈ r,l.1 ∈ ns)
    (same : PatternGuard.schedule 3 strong ns = PatternGuard.schedule 3 weak ns)
    (holds : ∀ a : Nat → Bool, strong.eval a = true → r.eval a = true)
    (a : Nat → Bool) (model : weak.eval a = true) : r.eval a = true := by
  let w := ns.map a
  have full : w.length = ns.length := List.length_map _
  have inWords : w ∈ casesAt 3 ns := by
    rw [casesAt_exact fit,words_exact]
    exact full
  have possible : PatternGuard.viable weak ns w = true :=
    (PatternGuard.viable_exact oldSmall full).mpr ⟨a,model,rfl⟩
  have listed : (w,true) ∈ PatternGuard.schedule 3 weak ns := by
    rw [← possible]
    exact List.mem_map_of_mem inWords
  rw [← same] at listed
  obtain ⟨left,_,eq⟩ := List.mem_map.mp listed
  have kept : PatternGuard.viable strong ns w = true := by
    change (left,PatternGuard.viable strong ns left) = (w,true) at eq
    have sameWord : left = w := congrArg Prod.fst eq
    subst left
    exact congrArg Prod.snd eq
  obtain ⟨b,modelB,agree⟩ := (PatternGuard.viable_exact small full).mp kept
  rw [← ScheduleFeedback.clause_model a inside,show ns.map a = ns.map b from agree,
    ScheduleFeedback.clause_model b inside]
  exact holds b modelB

theorem stable_advance_guard {bank : Bank} {s : State} {scopes : List (List Nat)}
    (small : ∀ r ∈ s.1,r.length ≤ 2) (prior : s.2.1 = plans s.1 scopes)
    (contained : ∀ e ∈ bank,e.1 ∈ scopes) (fit : ∀ ns ∈ scopes,ns.length ≤ 3)
    (stable : (advance bank s).2.1 = s.2.1) (a : Nat → Bool) :
    (advance bank s).1.eval a = true ↔ s.1.eval a = true := by
  by_cases halted : s.2.2 = true
  · rw [advance_halted bank halted]
  · let more := hints bank s.2.1
    let next := s.1 ++ more
    have chosen : advance bank s =
        (next,ScheduleRefresh.refreshTable next s.2.1,ScheduleRefresh.refreshTable next s.2.1 == s.2.1) := by
      rw [advance,ite_eq_right halted]
    have narrow : ∀ r ∈ next,r.length ≤ 2 :=
      fun r used => (List.mem_append.mp used).elim (small r) (hints_width bank s.2.1 r)
    have entails (b : Nat → Bool) (model : next.eval b = true) : s.1.eval b = true := by
      change (s.1 ++ more).eval b = true at model
      rw [CNF.eval_append,Bool.and_eq_true] at model
      exact model.1
    have plansSame : plans next scopes = plans s.1 scopes := by
      rw [chosen] at stable
      change ScheduleRefresh.refreshTable next s.2.1 = s.2.1 at stable
      rw [prior,ScheduleRefresh.refreshTable_eq narrow small entails fit] at stable
      exact stable
    rw [chosen]
    change next.eval a = true ↔ s.1.eval a = true
    refine ⟨entails a,fun model => ?_⟩
    change (s.1 ++ more).eval a = true
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨model,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨e,member,learned⟩ := List.mem_flatMap.mp used
    have inScope := contained e member
    have selected := congrArg (fun t => lookup t e.1) plansSame
    rw [SharedSchedules.lookup_exact next inScope,SharedSchedules.lookup_exact s.1 inScope] at selected
    have inside := ((BinaryCoreSummary.catalog_spec e.1 r).mp (List.mem_filter.mp learned).1).2
    refine scoped_entailment_at_same_plan (fit e.1 inScope) narrow small inside (Option.some.inj selected) ?_ a model
    intro b works
    exact (CNF.eval_eq_true_iff ..).mp works r (List.mem_append_right _ used)

theorem finish_eq {cap : Nat} {d : Shared.Layout} {base : CNF Nat} {s : State}
    (small : ∀ r ∈ base,r.length ≤ 2) (fit : ∀ j ∈ jobs d,j.1.length ≤ 3)
    (valid : Valid base d.1 (jobs d) s) :
    finish d (prepareRounds cap d.1 base (jobs d)).1 s = GuardedContext.expand cap d s.1 := by
  let todo := jobs d
  let key := keys todo
  unfold finish GuardedContext.expand
  have same : ((prepareRounds cap d.1 base todo).1.map fun e => recover e.1 (view s.2.1 e)) =
      (GuardedContext.wideBodies d).map (PatternGuard.compilePiece 3 cap s.1 d.1 d.2.1) := by
    unfold prepareRounds todo jobs
    dsimp only
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro f used
    let j : Job := (LocalScope.scope d.2.1 f,f)
    have inJobs : j ∈ jobs d := List.mem_map_of_mem used
    have yes := fit j inJobs
    change recover j.1 (view s.2.1 (capture cap d.1 (plans base key) j)) =
      PatternGuard.compilePiece 3 cap s.1 d.1 d.2.1 f
    rw [valid.2.2.1,view_exact valid.1 small valid.2.1 inJobs yes,ScheduleFeedback.recover_eq]
    unfold PatternGuard.compilePiece
    exact (ite_eq_left yes).symm
  rw [same]

theorem finish_ready {cap : Nat} {d : Shared.Layout} {base : CNF Nat} {s : State}
    (small : ∀ r ∈ base,r.length ≤ 2) (fit : ∀ j ∈ jobs d,j.1.length ≤ 3)
    (valid : Valid base d.1 (jobs d) s)
    (ready : ∀ f ∈ GuardedContext.wideBodies d,
      let ns := LocalScope.scope d.2.1 f
      ∀ w ∈ casesAt 3 ns, PatternGuard.viable s.1 ns w = true →
        ∃ b,Dominance.solve cap (conditioned (f,d.1) ns w) = some b) :
    ∃ g, finish d (prepareRounds cap d.1 base (jobs d)).1 s = some g := by
  rw [finish_eq small fit valid]
  unfold GuardedContext.expand
  apply Binary.assemble_total
  intro out used
  rcases List.mem_cons.mp used with rfl | more
  · exact ⟨_,rfl⟩
  rcases List.mem_append.mp more with ground | wide
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp ground
    exact ⟨GroundRows.rowFormula d.1 t,rfl⟩
  · obtain ⟨f,member,rfl⟩ := List.mem_map.mp wide
    have inJobs : (LocalScope.scope d.2.1 f,f) ∈ jobs d := List.mem_map_of_mem member
    exact PatternGuard.compilePiece_total (fit _ inJobs) (ready f member)

theorem compile_spec {cap : Nat} {q : Query} {candidates : List Nat} {g : CNF Nat}
    (hit : compile cap q candidates = some g) :
    (∀ r ∈ g,r.length ≤ 3) ∧ (g.Satisfiable ↔ Pinned q) := by
  let ks := boundaryNames q candidates
  let d := Shared.layout q ks
  let todo := jobs d
  change (GuardedContext.seed cap d).bind (fun b => withJobs cap d b todo) = some g at hit
  cases seeded : GuardedContext.seed cap d with
  | none => simp [seeded] at hit
  | some base =>
    have emitted : withJobs cap d base todo = some g := by simpa [seeded] using hit
    let first := prepareRounds cap d.1 base todo
    let last := iterate todo first
    change (if todo.all (fun j => SharedSchedules.fits j.1) then finish d first.1 last else none) = some g at emitted
    split at emitted
    · rename_i ok
      have fit (j : Job) (used : j ∈ todo) : j.1.length ≤ 3 := of_decide_eq_true (List.all_eq_true.mp ok j used)
      obtain ⟨small,seedMeaning⟩ := GuardedContext.seed_spec seeded
      have valid : Valid base d.1 todo last := rounds_valid small fit (budget todo)
      rw [finish_eq small fit valid] at emitted
      obtain ⟨width,meaning⟩ := GuardedContext.expand_spec valid.1 emitted
      refine ⟨width,?_⟩
      have unique : ks.Nodup := List.nodup_dedup _
      have hi : q.2.1 ∉ ks := fun h => (boundaryNames_exact.mp h).2.1 rfl
      have lo : q.2.2 ∉ ks := fun h => (boundaryNames_exact.mp h).2.2 rfl
      rw [GroundRows.layout_spec unique hi lo]
      apply exists_congr
      intro a
      change g.eval a = true ↔ a d.1.1 = true ∧ a d.1.2 = false ∧ Source d.2.2.1 a ∧
        ∀ f ∈ d.2.2.2,GuardedContext.extendsPiece d f a
      rw [meaning a]
      refine and_congr_right (fun yes => and_congr_right (fun no => ?_))
      constructor
      · rintro ⟨newGuard,ground,wide⟩
        have inner := ((seedMeaning a).mp (valid.2.1 a newGuard)).2.2
        refine ⟨ground,fun f used => ?_⟩
        cases b : GuardedContext.short d f
        · exact wide f (List.mem_filter.mpr ⟨used,by simp [b]⟩)
        · exact inner f (List.mem_filter.mpr ⟨used,b⟩)
      · rintro ⟨ground,all⟩
        have baseSatisfied := (seedMeaning a).mpr ⟨yes,no,fun f used => all f (List.mem_filter.mp used).1⟩
        have wide (f) (used : f ∈ GuardedContext.wideBodies d) := all f (List.mem_filter.mp used).1
        have newGuard := valid.2.2.2 a baseSatisfied (by
          intro j used
          obtain ⟨f,member,rfl⟩ := List.mem_map.mp used
          exact wide f member)
        exact ⟨newGuard,ground,wide⟩
    · cases emitted

theorem solve_sound {cap : Nat} {q : Query} {candidates : List Nat} {b : Bool}
    (hit : solve cap q candidates = some b) : b = true ↔ Pinned q := by
  cases out : compile cap q candidates with
  | none => simp [solve,out] at hit
  | some g =>
    have result : GroundContext.answer g = some b := by simpa [solve,out] using hit
    exact (GroundContext.answer_sound result).trans (compile_spec out).2

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.FeedbackRounds
