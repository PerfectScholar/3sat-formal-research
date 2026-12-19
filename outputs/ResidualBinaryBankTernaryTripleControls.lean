import ResidualBinaryBankTernaryTripleDecision
import ResidualBinaryBankLearnedFrameControls

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples.Controls

open Cslib.Logic.PL Cslib.Complexity
open BoundaryStates (MajorityClosed majority)
open PairProjection (Input outsideRows localProjection phase)

set_option maxHeartbeats 1280000
set_option maxRecDepth 12500

private def guard : Clause Nat := [(2,true),(3,true)]
private def deny : Clause Nat := [(2,true),(5,false)]
private def seedRow : Clause Nat := [(2,true),(3,true),(5,true)]
private def gate (b : Bool) : Clause Nat := [(2,true),(5,false),(6,b)]

def fixture (b : Bool) : Input :=
  (CanonicalResidual.BinaryBankHull.Controls.source true ++ [seedRow,gate true,gate b],(0,1))

theorem fixture_shape (b : Bool) : (fixture b).1.IsExactThreeDistinct := by
  cases b <;> exact (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem fixture_width (b : Bool) : ∀ r ∈ (fixture b).1,r.length ≤ 3 :=
  fun r hr => (fixture_shape b r hr).1.le

private theorem exterior_rows (b : Bool) : outsideRows (fixture b) = [seedRow,gate true,gate b] := by
  cases b <;> decide +kernel

private theorem phases (b x y : Bool) :
    phase (fixture b) x y = phase (CanonicalResidual.BinaryBankHull.Controls.query true) x y := by
  cases b <;> cases x <;> cases y <;> decide +kernel

private theorem local_model (b : Bool) (a : Nat → Bool) :
    (localProjection (fixture b)).eval a = true ↔ a 2 = true ∨ a 3 = true ∨ a 4 = true := by
  have same : localProjection (fixture b) = localProjection (CanonicalResidual.BinaryBankHull.Controls.query true) := by
    simp only [localProjection,phases]
  rw [same,CanonicalResidual.BinaryBankHull.Controls.projection_eval]
  simp

theorem genuine_three_premises :
    PairCountermodel guard seedRow (gate true) ∧ PairCountermodel guard (gate true) (gate false) ∧
      PairCountermodel guard (gate false) seedRow ∧ Concludes guard seedRow (gate true) (gate false) := by
  refine ⟨⟨fun v => v == 5 || v == 6,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨fun _ => false,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨fun v => v == 5,by decide +kernel,by decide +kernel,by decide +kernel⟩,?_⟩
  exact seed_pattern_sound ⟨(5,true),(6,true),by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem pair_cache_positive :
    TernaryPairs.exterior (TernaryPairs.catalogue (fixture false).1) (0,1) = [deny,deny] := by
  decide +kernel

theorem cached_guard_change :
    guard ∉ TernaryPairs.exterior (TernaryPairs.catalogue (fixture false).1) (0,1) ∧
      guard ∈ collect (cache (fixture false).1) (0,1) ∧
      guard ∉ collect (cache (fixture true).1) (0,1) := by
  decide +kernel

private theorem old_model_positive (a : Nat → Bool) :
    Models (LearnedFrame.banks (fixture false)) a ↔ deny.eval a = true ∧
      (localProjection (fixture false)).eval a = true := by
  rw [LearnedFrame.banks_model,← TernaryPairs.exterior_eval (fixture_shape false)]
  change CNF.eval a (TernaryPairs.exterior (TernaryPairs.catalogue (fixture false).1) (0,1)) = true ∧
    (localProjection (fixture false)).eval a = true ↔ _
  rw [pair_cache_positive]
  simp [CNF.eval_cons,CNF.eval_nil]

theorem old_positive_declines : TernaryPairs.decideWith (TernaryPairs.catalogue (fixture false).1) (fixture false) = none := by
  have no : exactCheck (LearnedFrame.banks (fixture false)) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    have closed := (exactCheck_iff_majority (banks_size _) (LearnedFrame.banks_width (fixture_width false))).mp found
    let one (v n : Nat) : Bool := n == v
    have left := (old_model_positive (one 2)).mpr ⟨by decide +kernel,(local_model ..).mpr (Or.inl rfl)⟩
    have mid := (old_model_positive (one 3)).mpr ⟨by decide +kernel,(local_model ..).mpr (Or.inr (Or.inl rfl))⟩
    have right := (old_model_positive (one 4)).mpr ⟨by decide +kernel,(local_model ..).mpr (Or.inr (Or.inr rfl))⟩
    have invalid := (local_model false _).mp ((old_model_positive _).mp (closed _ _ _ left mid right)).2
    simp [one,majority] at invalid
  rw [TernaryPairs.decideWith_same (fixture_shape false)]
  simp [LearnedFrame.decideAt,LearnedFrame.tryProject,LearnedFrame.narrowPass,summary,no]

private theorem guard_eval (a : Nat → Bool) : guard.eval a = true ↔ a 2 = true ∨ a 3 = true := by
  simp [guard,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_true]

private abbrev positiveFrame :=
  frame (TernaryPairs.catalogue (fixture false).1) (cache (fixture false).1) (0,1)

private theorem guard_mem : guard ∈ positiveFrame :=
  List.mem_append_right _ cached_guard_change.2.1

private theorem deny_mem : deny ∈ positiveFrame :=
  List.mem_append_left _ (by rw [pair_cache_positive]; simp)

private theorem positive_models (a : Nat → Bool) :
    Models (ownBanks (fixture false)) a ↔ positiveFrame.eval a = true := by
  rw [ownBanks,banks,withFrame_model]
  refine and_iff_left_of_imp fun base => (local_model false a).mpr ?_
  have guardHolds := (guard_eval a).mp ((CNF.eval_eq_true_iff ..).mp base _ guard_mem)
  exact guardHolds.elim Or.inl (fun yes => Or.inr (Or.inl yes))

private theorem positive_recognized : exactCheck (ownBanks (fixture false)) = true := by
  apply (exactCheck_iff_majority (ownBanks_size _) (ownBanks_width (fixture_shape false))).mpr
  intro a b c ha hb hc
  exact (positive_models _).mpr (BinaryCoreSummary.widthTwo_majority _ (ownFrame_width (fixture_shape false))
    a b c ((positive_models a).mp ha) ((positive_models b).mp hb) ((positive_models c).mp hc))

private theorem entails_exterior {g : CNF Nat} (summaryHit : summary (ownBanks (fixture false)) = some g) :
    kept (fixture false) g = [] := by
  obtain ⟨thin,model,_⟩ := summary_exact (ownBanks_size _) (ownBanks_width (fixture_shape false)) summaryHit
  apply List.filter_eq_nil_iff.mpr
  intro c hc
  have cited : guard ⊆ c ∨ deny ⊆ c := by
    rw [exterior_rows] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact .inl (by decide +kernel)
    · exact .inr (by decide +kernel)
    · exact .inr (by decide +kernel)
  have all : JointPivot.implies (g,[c]) = true := (JointPivot.implies_spec _ _ thin).mpr fun a good => by
    have base := (positive_models a).mp ((model a).mp good)
    have transfer (d : Clause Nat) (hd : d ∈ positiveFrame) (sub : d ⊆ c) : c.eval a = true := by
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp base d hd)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub hl,value⟩
    have yes := cited.elim (transfer guard guard_mem) (transfer deny deny_mem)
    simp [CNF.eval_cons,CNF.eval_nil,yes]
  simp [all]

theorem new_positive_decides :
    decideWith (TernaryPairs.catalogue (fixture false).1) (cache (fixture false).1) (fixture false) = some true := by
  let g := compact (hull (ownBanks (fixture false)))
  have ready : summary (ownBanks (fixture false)) = some g := by simp [g,summary,positive_recognized]
  obtain ⟨thin,_,_⟩ := summary_exact (ownBanks_size _) (ownBanks_width (fixture_shape false)) ready
  have hit : projectWith (TernaryPairs.catalogue (fixture false).1) (cache (fixture false).1) (fixture false) =
      some g.dedup := by
    change (summary (ownBanks (fixture false))).map (finish (fixture false)) = _
    rw [ready,Option.map_some,finish,entails_exterior ready,List.append_nil]
  have available : TwoTerminal.finishBinary g.dedup = some (TwoSAT.solve g.dedup) := by
    unfold TwoTerminal.finishBinary
    split
    · rfl
    · next bad => exact (bad (List.all_eq_true.mpr fun r hr => decide_eq_true (thin r (List.mem_dedup.mp hr)))).elim
  have planned : decideWith (TernaryPairs.catalogue (fixture false).1) (cache (fixture false).1) (fixture false) =
      some (TwoSAT.solve g.dedup) := by rw [decideWith,hit,Option.bind_some,available]
  have good : (fixture false).1.Satisfiable := ⟨fun _ => true,by decide +kernel⟩
  exact planned.trans (congrArg some ((decideWith_sound (fixture_shape false) planned).mpr good))

theorem new_same_sign_declines :
    decideWith (TernaryPairs.catalogue (fixture true).1) (cache (fixture true).1) (fixture true) = none := by
  have no : exactCheck (ownBanks (fixture true)) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    have closed := (exactCheck_iff_majority (ownBanks_size _) (ownBanks_width (fixture_shape true))).mp found
    let a (v n : Nat) := (n == v) || (n == 5) || (n == 6)
    have outer (v : Nat) : (outsideRows (fixture true)).eval (a v) = true := by
      rw [exterior_rows]
      simp [a,seedRow,gate,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]
    have single (v : Nat) (good : (localProjection (fixture true)).eval (a v) = true) :
        Models (ownBanks (fixture true)) (a v) :=
      (withFrame_model _ _ _).mpr ⟨ownFrame_sound (fixture_shape true) (outer v),good⟩
    have impossible := (withFrame_model _ _ _).mp (closed _ _ _
      (single 2 ((local_model ..).mpr (Or.inl rfl)))
      (single 3 ((local_model ..).mpr (Or.inr (Or.inl rfl))))
      (single 4 ((local_model ..).mpr (Or.inr (Or.inr rfl)))))
    have bad := (local_model true _).mp impossible.2
    simp [a,majority] at bad
  unfold decideWith projectWith
  change ((summary (ownBanks (fixture true))).map (finish (fixture true))).bind TwoTerminal.finishBinary = none
  simp [summary,no]

end CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples.Controls
