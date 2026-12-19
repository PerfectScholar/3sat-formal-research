import ResidualBinaryBankDenialFeedbackDecision
import ResidualBinaryBankScopedDenialControls

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Feedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open BoundaryStates (majority)
open PairProjection (Input outsideRows localProjection phase)

set_option maxHeartbeats 1800000
set_option maxRecDepth 12500

private abbrev source := ScopedDenial.Controls.longFixture
private def guard : Clause Nat := [(2,true),(3,true)]
private def reused : Clause Nat := [(5,false)]
private def shortLeft : Clause Nat := [(2,true),(6,true)]
private def shortRight : Clause Nat := [(3,true),(6,false)]

private abbrev initial (p : Input) := prepare (cache p.1) p.2

private theorem fixture_width : ∀ r ∈ source.1,r.length ≤ 3 :=
  fun r hr => (ScopedDenial.Controls.untouched_rows_hide_guard.1 r hr).1.le

private theorem original_cut : reused ∈ frame (cache source.1) source.2 := by
  apply frame_exact (p := source) |>.mpr
  refine ⟨by decide +kernel,?_⟩
  have four : directCore reused source =
      [[(7,true),(8,true)],[(7,true),(8,false)],[(7,false),(8,true)],[(7,false),(8,false)]] := by
    decide +kernel
  rw [four]
  rintro ⟨a,yes⟩
  cases z : a 7 <;> cases w : a 8 <;>
    simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,z,w] at yes

private theorem first_cut : reused ∈ facts (step (initial source)) := first_round_covers original_cut

private theorem next_cut {q : Clause Nat} (candidate : q ∈ tests source.1)
    (forces : ∀ a,(directCore q source).eval a = true → a 5 = true) :
    q ∈ facts (step (step (initial source))) := by
  apply next_learns (p := source) (evidence := [reused]) 1 candidate
  · intro r used
    simp only [List.mem_singleton] at used
    exact used.symm ▸ first_cut
  · rintro ⟨a,yes⟩
    simp only [CNF.eval_append,Bool.and_eq_true] at yes
    have no : a 5 = false := by
      simpa [reused,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] using yes.2
    rw [forces a yes.1.1] at no
    contradiction

private theorem guard_second : guard ∈ facts (step (step (initial source))) := by
  apply next_cut (by decide +kernel)
  have two : directCore guard source = [[(5,true),(6,true)],[(5,true),(6,false)]] := by decide +kernel
  rw [two]
  intro a yes
  cases x : a 5 <;> cases y : a 6 <;>
    simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y] at yes ⊢

private theorem left_second : shortLeft ∈ facts (step (step (initial source))) := by
  apply next_cut (by decide +kernel)
  have one : [(5,true)] ∈ directCore shortLeft source := by decide +kernel
  intro a yes
  have hit := (CNF.eval_eq_true_iff ..).mp yes _ one
  simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using hit

private theorem right_second : shortRight ∈ facts (step (step (initial source))) := by
  apply next_cut (by decide +kernel)
  have one : [(5,true)] ∈ directCore shortRight source := by decide +kernel
  intro a yes
  have hit := (CNF.eval_eq_true_iff ..).mp yes _ one
  simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using hit

theorem guard_needs_feedback :
    guard ∉ facts (step (initial source)) ∧ guard ∈ facts (step (step (initial source))) := by
  refine ⟨?_,guard_second⟩
  intro used
  rcases facts_step.mp used with before | ⟨c,listed,yes⟩
  · obtain ⟨v,h⟩ := facts_exact.mp before
    simp [prepare] at h
  · have body := (prepared_exact (p := source).mp listed).2
    change c = directCore guard source ++ denialPins guard at body
    subst c
    have bare : facts (initial source) = [] := by decide +kernel
    have width := conditioned_width source guard (b := facts (initial source)) (by simp [bare])
    have bad := (blocked_exact width).mp yes
    exact bad ⟨fun v => v == 5,by rw [bare]; decide +kernel⟩

private theorem second_learned {q : Clause Nat} (has : q ∈ facts (step (step (initial source)))) :
    q ∈ learned (cache source.1) source.2 := by
  let s := initial source
  have enough : 2 ≤ s.length := by decide +kernel
  have count : s.length = s.length - 2 + 2 := by omega
  unfold learned close
  change q ∈ facts (step^[s.length] s)
  rw [count,Function.iterate_add_apply]
  exact facts_round_mono (step^[2] s) (s.length - 2) has

private theorem local_fit (p : Input) (same : ∀ x y,
    phase p x y = phase (CanonicalResidual.BinaryBankHull.Controls.query true) x y) (a : Nat → Bool) :
    (localProjection p).eval a = true ↔ a 2 = true ∨ a 3 = true ∨ a 4 = true := by
  have eq : localProjection p = localProjection (CanonicalResidual.BinaryBankHull.Controls.query true) := by
    simp only [localProjection,same]
  rw [eq,CanonicalResidual.BinaryBankHull.Controls.projection_eval]
  simp

private theorem source_local (a : Nat → Bool) :
    (localProjection source).eval a = true ↔ a 2 = true ∨ a 3 = true ∨ a 4 = true :=
  local_fit source (by intro x y; cases x <;> cases y <;> decide +kernel) a

theorem old_declines : ScopedDenial.decideWith (cache source.1) source = none := by
  have no : exactCheck (ScopedDenial.ownBanks source) = false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    have closed := (exactCheck_iff_majority (ScopedDenial.ownBanks_size source)
      (ScopedDenial.ownBanks_width fixture_width)).mp accepted
    let a₂ (v : Nat) := v == 2
    let a₃ (v : Nat) := v == 3 || v == 6
    let a₄ (v : Nat) := v == 4
    have m₂ : Models (ScopedDenial.ownBanks source) a₂ :=
      (TernaryTriples.withFrame_model ..).mpr ⟨frame_sound (by decide +kernel),(source_local _).mpr (Or.inl rfl)⟩
    have m₃ : Models (ScopedDenial.ownBanks source) a₃ :=
      (TernaryTriples.withFrame_model ..).mpr ⟨frame_sound (by decide +kernel),(source_local _).mpr (Or.inr (Or.inl rfl))⟩
    have raw4 : (frame (cache source.1) source.2).eval a₄ = true := by decide +kernel
    have m₄ : Models (ScopedDenial.ownBanks source) a₄ :=
      (TernaryTriples.withFrame_model ..).mpr ⟨raw4,(source_local _).mpr (Or.inr (Or.inr rfl))⟩
    have impossible := (TernaryTriples.withFrame_model ..).mp (closed _ _ _ m₂ m₃ m₄)
    have invalid := (source_local _).mp impossible.2
    simp [majority,a₂,a₃,a₄] at invalid
  unfold ScopedDenial.decideWith ScopedDenial.projectWith
  change ((summary (ScopedDenial.ownBanks source)).map (finish source)).bind TwoTerminal.finishBinary = none
  simp [summary,no]

private abbrev result := learned (cache source.1) source.2

private theorem positive_models (a : Nat → Bool) : Models (ownBanks source) a ↔ result.eval a = true := by
  rw [ownBanks,banks,TernaryTriples.withFrame_model]
  refine and_iff_left_of_imp fun h => (source_local a).mpr ?_
  have yes := (CNF.eval_eq_true_iff ..).mp h _ (second_learned guard_second)
  simp only [guard,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false,Bool.or_eq_true] at yes
  exact yes.elim Or.inl (fun good => Or.inr (Or.inl good))

private theorem learned_subsumes {r : Clause Nat} (used : r ∈ outsideRows source) :
    ∃ q ∈ result,q ⊆ r := by
  have rows : outsideRows source =
      [[(2,true),(5,true),(6,true)],[(3,true),(5,true),(6,false)],
       [(5,false),(7,true),(8,true)],[(5,false),(7,true),(8,false)],
       [(5,false),(7,false),(8,true)],[(5,false),(7,false),(8,false)]] := by decide +kernel
  have cut : reused ∈ result := learned_covers original_cut
  rw [rows] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨shortLeft,second_learned left_second,by decide +kernel⟩
  · exact ⟨shortRight,second_learned right_second,by decide +kernel⟩
  all_goals exact ⟨reused,cut,by decide +kernel⟩

theorem new_decides : decideWith (cache source.1) source = some true := by
  have recognized : exactCheck (ownBanks source) = true := by
    apply (exactCheck_iff_majority (ownBanks_size _) (ownBanks_width fixture_width)).mpr
    intro a b c ha hb hc
    exact (positive_models _).mpr (BinaryCoreSummary.widthTwo_majority _ (learned_width source) a b c
      ((positive_models _).mp ha) ((positive_models _).mp hb) ((positive_models _).mp hc))
  let g := compact (hull (ownBanks source))
  have ready : summary (ownBanks source) = some g := by simp [g,summary,recognized]
  obtain ⟨thin,meaning,_⟩ := summary_exact (ownBanks_size _) (ownBanks_width fixture_width) ready
  have noKept : kept source g = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    obtain ⟨q,hq,covers⟩ := learned_subsumes used
    have yes : JointPivot.implies (g,[r]) = true := (JointPivot.implies_spec g [r] thin).mpr fun a model => by
      have live := (positive_models a).mp ((meaning a).mp model)
      have holds := (CNF.eval_eq_true_iff ..).mp live q hq
      obtain ⟨l,hl,ht⟩ := (Clause.eval_eq_true_iff ..).mp holds
      have row := (Clause.eval_eq_true_iff a r).mpr ⟨l,covers hl,ht⟩
      simp [CNF.eval_cons,CNF.eval_nil,row]
    simp [yes]
  have hit : projectWith (cache source.1) source = some g.dedup := by
    unfold projectWith
    rw [ready,Option.map_some,finish,noKept,List.append_nil]
  have available : TwoTerminal.finishBinary g.dedup = some (TwoSAT.solve g.dedup) := by
    unfold TwoTerminal.finishBinary
    split
    · rfl
    · next bad => exact (bad (List.all_eq_true.mpr fun r hr => decide_eq_true (thin r (List.mem_dedup.mp hr)))).elim
  have planned : decideWith (cache source.1) source = some (TwoSAT.solve g.dedup) := by
    rw [decideWith,hit,Option.bind_some,available]
  have good : source.1.Satisfiable := ⟨fun v => v != 5,by decide +kernel⟩
  exact planned.trans (congrArg some ((decideWith_sound fixture_width planned).mpr good))

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Feedback.Controls
