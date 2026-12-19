import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorNineRowLayout

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.NineRow

open Cslib.Logic.PL Cslib.Complexity
open SharedSchedules (Job jobs keys plans)
open ScheduleFeedback (observe observeAt learn possible bit)

set_option maxHeartbeats 2300000
attribute [local irreducible] FeedbackRounds.advance FeedbackRounds.iterate
  Dominance.solve PatternGuard.viable conditioned

private theorem base_small : ∀ r ∈ base,r.length ≤ 2 := Anchors.narrow_exact.mp (by decide)

private theorem job_fit (pass : Bool) : ∀ j ∈ jobs (layout pass),j.1.length ≤ 3 := by
  intro j used
  rw [ordered_jobs] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> exact Nat.le_refl _

private theorem word_three {w : List Bool} (used : w ∈ casesAt 3 candidates) :
    ∃ x y z : Bool,w = [x,y,z] := by
  rw [casesAt_exact (show candidates.length ≤ 3 from Nat.le_refl _),words_exact] at used
  have size : w.length = 3 := used
  rcases w with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨l,tail⟩⟩⟩⟩
  all_goals simp_all [candidates]

private theorem teaching_hint (pass : Bool) :
    [(2,!pass)] ∈ learn candidates (observe 3 1 (supporting pass,pins) base candidates) := by
  apply List.mem_filter.mpr
  refine ⟨(BinaryCoreSummary.catalog_spec ..).mpr
    ⟨Nat.succ_le_succ (Nat.zero_le 1),by simp [candidates]⟩,?_⟩
  apply List.all_eq_true.mpr
  intro e read
  obtain ⟨entry,scheduled,rfl⟩ := List.mem_map.mp read
  obtain ⟨w,used,rfl⟩ := List.mem_map.mp scheduled
  obtain ⟨x,y,z,rfl⟩ := word_three used
  let w := [x,y,z]
  by_cases ok : PatternGuard.viable base candidates w = true
  · change (!possible (w,PatternGuard.viable base candidates w,
      if PatternGuard.viable base candidates w then Dominance.solve 1 (conditioned (supporting pass,pins) candidates w)
      else some true) || Cslib.Logic.PL.Clause.eval (bit candidates w) [(2,!pass)]) = true
    rw [ok,ite_eq_left (show true = true from rfl),show w = [x,y,z] from rfl,teaching_decides]
    cases pass <;> cases x <;> rfl
  · have no : PatternGuard.viable base candidates w = false := Bool.eq_false_iff.mpr ok
    change (!possible (w,PatternGuard.viable base candidates w,
      if PatternGuard.viable base candidates w then Dominance.solve 1 (conditioned (supporting pass,pins) candidates w)
      else some true) || Cslib.Logic.PL.Clause.eval (bit candidates w) [(2,!pass)]) = true
    rw [no]
    rfl

private def first (pass : Bool) : FeedbackRounds.Bank × FeedbackRounds.State :=
  FeedbackRounds.prepareRounds 1 pins base (jobs (layout pass))

private def last (pass : Bool) : FeedbackRounds.State :=
  FeedbackRounds.iterate (jobs (layout pass)) (first pass)

private theorem last_valid (pass : Bool) : FeedbackRounds.Valid base pins (jobs (layout pass)) (last pass) := by
  unfold last FeedbackRounds.iterate first
  exact FeedbackRounds.rounds_valid base_small (job_fit pass) _

private theorem guard_keeps (bank : FeedbackRounds.Bank) (s : FeedbackRounds.State)
    {r : Cslib.Logic.PL.Clause Nat} (seen : r ∈ s.1) : r ∈ (FeedbackRounds.advance bank s).1 := by
  unfold FeedbackRounds.advance
  split
  · exact seen
  · exact List.mem_append_left _ seen

private theorem rounds_keep (bank : FeedbackRounds.Bank) (s : FeedbackRounds.State) (n : Nat)
    {r : Cslib.Logic.PL.Clause Nat} (seen : r ∈ s.1) : r ∈ ((FeedbackRounds.advance bank)^[n] s).1 := by
  induction n with
  | zero => exact seen
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact guard_keeps bank _ ih

theorem selected_unit_in_guard (pass : Bool) : [(2,!pass)] ∈ (last pass).1 := by
  let todo := jobs (layout pass)
  let teach : Job := (candidates,supporting pass)
  have used : teach ∈ todo := by unfold todo; rw [ordered_jobs]; simp [teach]
  let entry := FeedbackRounds.capture 1 pins (plans base (keys todo)) teach
  have saved : entry ∈ (first pass).1 := List.mem_map_of_mem used
  have observed : FeedbackRounds.view (plans base (keys todo)) entry = observe 3 1 (supporting pass,pins) base candidates :=
    FeedbackRounds.view_exact base_small base_small (fun _ h => h) used (job_fit pass _ used)
  have earned : [(2,!pass)] ∈ FeedbackRounds.hints (first pass).1 (first pass).2.2.1 := by
    refine List.mem_flatMap.mpr ⟨entry,saved,?_⟩
    change [(2,!pass)] ∈ learn candidates (FeedbackRounds.view (plans base (keys todo)) entry)
    rw [observed]
    exact teaching_hint pass
  have firstStep : [(2,!pass)] ∈ (FeedbackRounds.advance (first pass).1 (first pass).2).1 := by
    unfold FeedbackRounds.advance
    change [(2,!pass)] ∈ (if false = true then (first pass).2 else _).1
    simp only [Bool.false_eq_true,ite_false]
    exact List.mem_append_right _ earned
  unfold last FeedbackRounds.iterate FeedbackRounds.budget
  change [(2,!pass)] ∈ ((FeedbackRounds.advance (first pass).1)^[8*(keys todo).length+1] (first pass).2).1
  rw [Function.iterate_succ_apply]
  exact rounds_keep (first pass).1 _ _ firstStep

private theorem surviving_x {pass x y z : Bool}
    (keep : PatternGuard.viable (last pass).1 candidates [x,y,z] = true) : x = !pass := by
  have full : ([x,y,z] : List Bool).length = candidates.length := rfl
  obtain ⟨a,model,agree⟩ := (PatternGuard.viable_exact (last_valid pass).1 full).mp keep
  have bitEq : x = a 2 := (List.cons.inj agree).1
  have demanded := (CNF.eval_eq_true_iff ..).mp model _ (selected_unit_in_guard pass)
  have value : a 2 = !pass := by simpa [Cslib.Logic.PL.Clause.eval_cons,Cslib.Logic.PL.Literal.eval] using demanded
  exact bitEq.trans value

private theorem compiled_eq (pass : Bool) :
    FeedbackRounds.compile 1 (exampleQuery pass) candidates = GuardedContext.expand 1 (layout pass) (last pass).1 := by
  unfold FeedbackRounds.compile FeedbackRounds.run
  rw [detected_layout,seed_exact]
  simp only [Option.bind_some]
  unfold FeedbackRounds.withJobs
  have fit : (jobs (layout pass)).all (fun j => SharedSchedules.fits j.1) = true := by
    rw [ordered_jobs]
    rfl
  rw [ite_eq_left fit]
  exact FeedbackRounds.finish_eq base_small (job_fit pass) (last_valid pass)

private theorem compile_all_true {base' : CNF Nat} {f : SignedSharing.Form}
    (fit : LocalScope.scope candidates f = candidates)
    (solved : ∀ w ∈ casesAt 3 candidates, PatternGuard.viable base' candidates w = true →
      Dominance.solve 1 (conditioned (f,pins) candidates w) = some true) :
    PatternGuard.compilePiece 3 1 base' pins candidates f = some [] := by
  unfold PatternGuard.compilePiece
  rw [fit,ite_eq_left (show candidates.length ≤ 3 from Nat.le_refl _)]
  let reports := (PatternGuard.schedule 3 base' candidates).map (PatternGuard.probe 1 (f,pins) candidates)
  have yes : ∀ r ∈ reports,r.2 = some true := by
    intro r used
    obtain ⟨entry,listed,rfl⟩ := List.mem_map.mp used
    obtain ⟨w,spot,rfl⟩ := List.mem_map.mp listed
    change (if PatternGuard.viable base' candidates w then Dominance.solve 1 (conditioned (f,pins) candidates w)
      else some true) = some true
    by_cases allowed : PatternGuard.viable base' candidates w = true
    · exact (ite_eq_left allowed).trans (solved w spot allowed)
    · exact ite_eq_right allowed
  have ready : reports.all (fun r => r.2.isSome) = true := List.all_eq_true.mpr (by
    intro r used
    rw [yes r used]
    rfl)
  have noBans : (reports.filter fun r => r.2 == some false) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r bad
    obtain ⟨used,deny⟩ := List.mem_filter.mp bad
    rw [yes r used] at deny
    contradiction
  change Binary.summarize candidates reports = some []
  unfold Binary.summarize
  rw [ite_eq_left ready,noBans]
  rfl

private theorem all_reports_low_costly :
    PatternGuard.compilePiece 3 1 (last true).1 pins candidates costly = some [] := by
  apply compile_all_true rfl
  intro w used keep
  obtain ⟨x,y,z,rfl⟩ := word_three used
  have low : x = false := surviving_x keep
  rw [low,costly_low_decides]

private theorem all_reports_low_teach :
    PatternGuard.compilePiece 3 1 (last true).1 pins candidates (supporting true) = some [] := by
  apply compile_all_true rfl
  intro w used keep
  obtain ⟨x,y,z,rfl⟩ := word_three used
  have low : x = false := surviving_x keep
  rw [teaching_decides,low]
  rfl

theorem feedback_solves_nine : FeedbackRounds.solve 1 (exampleQuery true) candidates = some true := by
  let g := base ++ (last true).1
  have emitted : FeedbackRounds.compile 1 (exampleQuery true) candidates = some g := by
    rw [compiled_eq,GuardedContext.expand,wide_pieces]
    change Binary.assemble pins (some (last true).1 :: ([] ++
      [PatternGuard.compilePiece 3 1 (last true).1 pins candidates costly,
       PatternGuard.compilePiece 3 1 (last true).1 pins candidates (supporting true)])) = some g
    rw [all_reports_low_costly,all_reports_low_teach]
    change some (base ++ ((last true).1 ++ [])) = some g
    simp [g]
  have width : ∀ r ∈ g,r.length ≤ 2 := fun r hr =>
    (List.mem_append.mp hr).elim (base_small r) ((last_valid true).1 r)
  have model : Pinned (exampleQuery true) := ⟨exampleModel true,example_pinned_model true⟩
  have solve : TwoSAT.solve g = true :=
    (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr ⟨width,(FeedbackRounds.compile_spec emitted).2.mpr model⟩)
  simp [FeedbackRounds.solve,emitted,GroundContext.answer,Anchors.narrow_exact.mpr width,solve]

private theorem old_model_kept (pass : Bool) : (last pass).1.eval (exampleModel pass) = true := by
  obtain ⟨rows,yes,no⟩ := example_pinned_model pass
  have seeded : base.eval (exampleModel pass) = true := by cases pass <;> rfl
  apply (last_valid pass).2.2.2 _ seeded
  intro j used
  rw [ordered_jobs] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact conditioned_model (fun r listed => rows r (List.mem_append_left _ listed)) yes no
  · exact conditioned_model (fun r listed => rows r (List.mem_append_right _ listed)) yes no

private theorem pending_high {guard : CNF Nat}
    (possibleHigh : PatternGuard.viable guard candidates [true,false,false] = true) :
    PatternGuard.compilePiece 3 1 guard pins candidates costly = none := by
  unfold PatternGuard.compilePiece
  rw [show LocalScope.scope candidates costly = candidates from rfl,
    ite_eq_left (show candidates.length ≤ 3 from Nat.le_refl _)]
  let words := PatternGuard.schedule 3 guard candidates
  let reports := words.map (PatternGuard.probe 1 (costly,pins) candidates)
  have listed : [true,false,false] ∈ casesAt 3 candidates := by
    rw [casesAt_exact (show candidates.length ≤ 3 from Nat.le_refl _),words_exact]
    rfl
  have pending : ([true,false,false],none) ∈ reports := by
    have e := List.mem_map_of_mem (f := PatternGuard.probe 1 (costly,pins) candidates)
      (List.mem_map_of_mem (f := fun w => (w,PatternGuard.viable guard candidates w)) listed)
    change ([true,false,false],if PatternGuard.viable guard candidates [true,false,false] then
      Dominance.solve 1 (conditioned (costly,pins) candidates [true,false,false]) else some true) ∈ reports at e
    rw [ite_eq_left possibleHigh,costly_high_unknown] at e
    exact e
  have unresolved : ¬reports.all (fun r => r.2.isSome) = true := by
    intro done
    exact Bool.noConfusion (List.all_eq_true.mp done _ pending)
  change Binary.summarize candidates reports = none
  unfold Binary.summarize
  exact ite_eq_right unresolved

private theorem assemble_pending {p : Ports.Ends} {reports : List (Option (CNF Nat))} (bad : none ∈ reports) :
    Binary.assemble p reports = none := by
  cases attempt : Binary.assemble p reports with
  | none => rfl
  | some g =>
    obtain ⟨f,h⟩ := Binary.assemble_present attempt bad
    cases h

theorem feedback_skips_nine : FeedbackRounds.solve 1 (exampleQuery false) candidates = none := by
  have alive : PatternGuard.viable (last false).1 candidates [true,false,false] = true :=
    (PatternGuard.viable_exact (last_valid false).1 (show ([true,false,false] : List Bool).length = candidates.length from rfl)).mpr
      ⟨exampleModel false,old_model_kept false,rfl⟩
  unfold FeedbackRounds.solve
  rw [compiled_eq,GuardedContext.expand,wide_pieces]
  change (Binary.assemble pins (some (last false).1 :: ([] ++
    [PatternGuard.compilePiece 3 1 (last false).1 pins candidates costly,
     PatternGuard.compilePiece 3 1 (last false).1 pins candidates (supporting false)]))).bind GroundContext.answer = none
  rw [pending_high alive,assemble_pending (by simp)]
  rfl

theorem old_skips_nine (pass : Bool) : SharedSchedules.solve 1 (exampleQuery pass) candidates = none := by
  have model : base.eval (exampleModel false) = true := rfl
  have alive : PatternGuard.viable base candidates [true,false,false] = true :=
    (PatternGuard.viable_exact base_small (show ([true,false,false] : List Bool).length = candidates.length from rfl)).mpr
      ⟨exampleModel false,model,rfl⟩
  rw [SharedSchedules.solve_eq]
  unfold GuardedContext.solve GuardedContext.compile GuardedContext.run
  rw [detected_layout,seed_exact]
  simp only [Option.bind_some]
  rw [GuardedContext.expand,wide_pieces]
  change (Binary.assemble pins (some base :: ([] ++
    [PatternGuard.compilePiece 3 1 base pins candidates costly,
     PatternGuard.compilePiece 3 1 base pins candidates (supporting pass)]))).bind GroundContext.answer = none
  rw [pending_high alive,assemble_pending (by simp)]
  rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.NineRow
