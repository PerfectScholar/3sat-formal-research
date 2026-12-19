import ResidualBinaryBankLearnedFrameNative
import ResidualBinaryBankHullControls

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.Controls

open Cslib.Logic.PL Cslib.Complexity
open BoundaryStates (MajorityClosed majority)
open PairProjection (Input outsideRows localProjection phase)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxHeartbeats 1250000
set_option maxRecDepth 12500

private def gate (b : Bool) : Clause Nat := [(2,true),(3,true),(5,b)]
private def guard : Clause Nat := [(2,true),(3,true)]

def fixture (b : Bool) : Input :=
  (CanonicalResidual.BinaryBankHull.Controls.source true ++ [gate true,gate b],(0,1))

theorem fixture_shape (b : Bool) : (fixture b).1.IsExactThreeDistinct := by
  cases b <;> exact (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem fixture_width (b : Bool) : ∀ r ∈ (fixture b).1, r.length ≤ 3 :=
  fun r hr => (fixture_shape b r hr).1.le

theorem fixture_exterior (b : Bool) : outsideRows (fixture b) = [gate true,gate b] := by
  cases b <;> decide +kernel

private theorem phase_same (b x y : Bool) :
    phase (fixture b) x y = phase (CanonicalResidual.BinaryBankHull.Controls.query true) x y := by
  cases b <;> cases x <;> cases y <;> decide +kernel

private theorem local_same (b : Bool) :
    localProjection (fixture b) = localProjection (CanonicalResidual.BinaryBankHull.Controls.query true) := by
  simp only [localProjection,phase_same]

private theorem fixture_local (b : Bool) (a : Nat → Bool) :
    (localProjection (fixture b)).eval a = true ↔ a 2 = true ∨ a 3 = true ∨ a 4 = true := by
  rw [local_same,CanonicalResidual.BinaryBankHull.Controls.projection_eval]
  simp

theorem old_entries_decline (b : Bool) :
    tryLocal (fixture b) = none ∧ tryFramed (fixture b) = none := by
  have same : JointPivot.pool (fixture b) = JointPivot.pool (CanonicalResidual.BinaryBankHull.Controls.query true) := by
    simp [JointPivot.pool,phase_same]
  have absent : exactCheck (JointPivot.pool (CanonicalResidual.BinaryBankHull.Controls.query true)) = false :=
    Bool.eq_false_iff.mpr fun accepted =>
      CanonicalResidual.BinaryBankHull.Controls.majority_counterexample
        ((exactCheck_iff_majority (by rfl) (fun _ used =>
          localBank_width (CanonicalResidual.BinaryBankHull.Controls.width true) used)).mp accepted)
  constructor
  · simp [tryLocal,same,summary,absent]
  · rw [tryFramed,fixture_exterior]
    rfl

private theorem guard_eval (a : Nat → Bool) :
    guard.eval a = true ↔ a 2 = true ∨ a 3 = true := by
  simp [guard,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_true]

theorem opposite_learns_guard : guard ∈ Outside.frame (fixture false) := by
  apply List.mem_append_right
  rw [fixture_exterior]
  apply (TwoClauseConsequences.learned_exact _ _).mpr
  have empty : ImplicationCover.base [gate true,gate false] = [] := by decide +kernel
  rw [empty]
  refine ⟨by decide +kernel,⟨fun _ => false,by decide +kernel,by decide +kernel⟩,
    gate true,by decide +kernel,gate false,by decide +kernel,?_⟩
  intro a holds
  cases p : a 2 <;> cases q : a 3 <;> cases s : a 5 <;>
    simp_all [TwoClauseConsequences.full,gate,guard,CNF.eval_cons,CNF.eval_nil,
      Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem opposite_model (a : Nat → Bool) :
    Models (banks (fixture false)) a ↔ (Outside.frame (fixture false)).eval a = true := by
  rw [banks_model]
  exact and_iff_left_of_imp fun h =>
    (fixture_local false a).mpr (((guard_eval a).mp ((CNF.eval_eq_true_iff ..).mp h _ opposite_learns_guard)).elim
      Or.inl (fun v => Or.inr (Or.inl v)))

theorem opposite_recognized : exactCheck (banks (fixture false)) = true := by
  apply (exactCheck_iff_majority (banks_size _) (banks_width (fixture_width false))).mpr
  intro a b c ha hb hc
  exact (opposite_model _).mpr (BinaryCoreSummary.widthTwo_majority _ (Outside.frame_width _) a b c
    ((opposite_model _).mp ha) ((opposite_model _).mp hb) ((opposite_model _).mp hc))

private theorem opposite_kept_empty {g : CNF Nat} (hit : summary (banks (fixture false)) = some g) :
    kept (fixture false) g = [] := by
  obtain ⟨binary,model,_⟩ := summary_exact (banks_size _) (banks_width (fixture_width false)) hit
  have entailed (b : Bool) : JointPivot.implies (g,[gate b]) = true := by
    apply (JointPivot.implies_spec _ _ binary).mpr
    intro a agrees
    have basic := (opposite_model a).mp ((model a).mp agrees)
    have atGuard := (guard_eval a).mp ((CNF.eval_eq_true_iff ..).mp basic _ opposite_learns_guard)
    rcases atGuard with left | right
    · simp [gate,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Literal.eval,left]
    · simp [gate,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Literal.eval,right]
  rw [kept,fixture_exterior]
  simp [entailed]

theorem opposite_decides : decideAt (fixture false) = some true := by
  let g := compact (hull (banks (fixture false)))
  have summarized : summary (banks (fixture false)) = some g := by
    simp [summary,opposite_recognized,g]
  have narrow : ∀ r ∈ g, r.length ≤ 2 :=
    (summary_exact (banks_size _) (banks_width (fixture_width false)) summarized).1
  have projected : tryProject (fixture false) = some g.dedup := by
    simp only [tryProject,(widthCheck_exact _).mpr (fixture_width false),ite_true,narrowPass,
      summarized,Option.map_some,finish,opposite_kept_empty summarized,List.append_nil]
  have allTrue : ((fixture false).1).eval (fun _ => true) = true := by decide +kernel
  have holds : CNF.Satisfiable g.dedup := by
    have narrowHit : narrowPass (fixture false) = some g.dedup := by
      simpa [tryProject,(widthCheck_exact _).mpr (fixture_width false)] using projected
    exact (narrowPass_sat narrowHit (fixture_width false)).mpr ⟨_,allTrue⟩
  have ready : TwoTerminal.finishBinary g.dedup = some (TwoSAT.solve g.dedup) := by
    unfold TwoTerminal.finishBinary
    split
    · rfl
    · next no => exact (no (List.all_eq_true.mpr fun r hr => decide_eq_true (narrow r (List.mem_dedup.mp hr)))).elim
  have solved := (TwoTerminal.finishBinary_sound ready).mpr holds
  rw [decideAt,projected,Option.bind_some,ready,solved]

theorem opposite_scan : scan (fixture false).1 = some true := by
  exact scan_covers (p := (0,1)) (by decide +kernel) opposite_decides

private def unitWithSpare (v : Nat) (x : Nat) : Bool := (x == 5) || (x == v)

theorem same_sign_not_representable : exactCheck (banks (fixture true)) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepts
  have closed := (contextual_check_iff (fixture_width true)).mp accepts
  have first : (localProjection (fixture true)).eval (unitWithSpare 2) = true :=
    (fixture_local ..).mpr (Or.inl rfl)
  have second : (localProjection (fixture true)).eval (unitWithSpare 3) = true :=
    (fixture_local ..).mpr (Or.inr (Or.inl rfl))
  have third : (localProjection (fixture true)).eval (unitWithSpare 4) = true :=
    (fixture_local ..).mpr (Or.inr (Or.inr rfl))
  have exterior (v : Nat) : (outsideRows (fixture true)).eval (unitWithSpare v) = true := by
    rw [fixture_exterior]
    simp [unitWithSpare,gate,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  have impossible := (fixture_local true _).mp (closed _ _ _
    ⟨Outside.frame_sound _ _ (exterior 2),first⟩
    ⟨Outside.frame_sound _ _ (exterior 3),second⟩
    ⟨Outside.frame_sound _ _ (exterior 4),third⟩).2
  simp [majority,unitWithSpare] at impossible

theorem same_sign_declines : decideAt (fixture true) = none := by
  simp [decideAt,tryProject,narrowPass,summary,same_sign_not_representable]

end CanonicalResidual.BinaryBankHull.LearnedFrame.Controls
