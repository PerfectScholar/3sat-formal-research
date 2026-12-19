import ResidualBinaryBankScopedDenialDecision
import ResidualBinaryBankLearnedFrameControls

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Controls

open Cslib.Logic.PL Cslib.Complexity
open BoundaryStates (majority)
open PairProjection (Input outsideRows localProjection phase)

set_option maxHeartbeats 1300000
set_option maxRecDepth 12500

private def guard : Clause Nat := [(2,true),(3,true)]

private def exterior (flip : Bool) : CNF Nat :=
  [[(2,true),(5,true),(6,true)],[(3,true),(5,true),(6,false)],
   [(2,true),(5,false),(7,true)],[(3,true),(5,false),(7,flip)]]

def fixture (flip : Bool) : Input :=
  (CanonicalResidual.BinaryBankHull.Controls.source true ++ exterior flip,(0,1))

theorem fixture_shape (flip : Bool) : (fixture flip).1.IsExactThreeDistinct := by
  cases flip <;> exact (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem fixture_width (flip : Bool) : ∀ r ∈ (fixture flip).1,r.length ≤ 3 :=
  fun r hr => (fixture_shape flip r hr).1.le

private theorem exterior_rows (flip : Bool) : outsideRows (fixture flip) = exterior flip := by
  cases flip <;> decide +kernel

private theorem phases (flip x y : Bool) :
    phase (fixture flip) x y = phase (CanonicalResidual.BinaryBankHull.Controls.query true) x y := by
  cases flip <;> cases x <;> cases y <;> decide +kernel

private theorem local_model (flip : Bool) (a : Nat → Bool) :
    (localProjection (fixture flip)).eval a = true ↔ a 2 = true ∨ a 3 = true ∨ a 4 = true := by
  have same : localProjection (fixture flip) = localProjection (CanonicalResidual.BinaryBankHull.Controls.query true) := by
    simp only [localProjection,phases]
  rw [same,CanonicalResidual.BinaryBankHull.Controls.projection_eval]
  simp

private abbrev core := directCore guard (fixture false)

private theorem four_rows : core =
    [[(5,true),(6,true)],[(5,true),(6,false)],[(5,false),(7,true)],[(5,false),(7,false)]] := by
  decide +kernel

theorem no_unit_four_premises :
    (∀ r ∈ core,r.length = 2) ∧ ¬core.Satisfiable ∧
      ∀ k ∈ [0,1,2,3],CNF.Satisfiable (core.eraseIdx k) := by
  rw [four_rows]
  refine ⟨by decide +kernel,?_,?_⟩
  · rintro ⟨a,ha⟩
    cases x : a 5 <;> cases y : a 6 <;> cases z : a 7 <;>
      simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y,z] at ha
  · intro k used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => false,by decide +kernel⟩
    · exact ⟨fun v => v == 6,by decide +kernel⟩
    · exact ⟨fun v => v == 5,by decide +kernel⟩
    · exact ⟨fun v => v == 5 || v == 7,by decide +kernel⟩

private theorem old_frame_empty :
    TernaryTriples.frame (TernaryPairs.catalogue (fixture false).1) (TernaryTriples.cache (fixture false).1) (0,1) = [] := by
  decide +kernel

theorem old_positive_declines :
    TernaryTriples.decideWith (TernaryPairs.catalogue (fixture false).1) (TernaryTriples.cache (fixture false).1)
      (fixture false) = none := by
  have old_model (a : Nat → Bool) : Models (TernaryTriples.ownBanks (fixture false)) a ↔
      (localProjection (fixture false)).eval a = true := by
    rw [TernaryTriples.ownBanks,TernaryTriples.banks,TernaryTriples.withFrame_model]
    change (TernaryTriples.frame (TernaryPairs.catalogue (fixture false).1) (TernaryTriples.cache (fixture false).1)
      (0,1)).eval a = true ∧ _ ↔ _
    rw [old_frame_empty]
    simp [CNF.eval_nil]
  have no : exactCheck (TernaryTriples.ownBanks (fixture false)) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    have closed := (exactCheck_iff_majority (TernaryTriples.ownBanks_size _)
      (TernaryTriples.ownBanks_width (fixture_shape false))).mp found
    let one (v n : Nat) := n == v
    have left := (old_model (one 2)).mpr ((local_model false _).mpr (Or.inl rfl))
    have mid := (old_model (one 3)).mpr ((local_model false _).mpr (Or.inr (Or.inl rfl)))
    have right := (old_model (one 4)).mpr ((local_model false _).mpr (Or.inr (Or.inr rfl)))
    have invalid := (local_model false _).mp ((old_model _).mp (closed _ _ _ left mid right))
    simp [one,majority] at invalid
  unfold TernaryTriples.decideWith TernaryTriples.projectWith
  change ((summary (TernaryTriples.ownBanks (fixture false))).map (finish (fixture false))).bind TwoTerminal.finishBinary = none
  simp [summary,no]

private theorem guard_mem : guard ∈ frame (cache (fixture false).1) (0,1) := by
  apply frame_exact (p := fixture false) |>.mpr
  exact ⟨by decide +kernel,no_unit_four_premises.2.1⟩

private theorem positive_models (a : Nat → Bool) :
    Models (ownBanks (fixture false)) a ↔ (frame (cache (fixture false).1) (0,1)).eval a = true := by
  rw [ownBanks,banks,TernaryTriples.withFrame_model]
  refine and_iff_left_of_imp fun h => (local_model false a).mpr ?_
  have yes := (CNF.eval_eq_true_iff ..).mp h _ guard_mem
  simp only [guard,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false,Bool.or_eq_true] at yes
  exact yes.elim Or.inl (fun good => Or.inr (Or.inl good))

theorem new_positive_projects : ∃ out,
    projectWith (cache (fixture false).1) (fixture false) = some out ∧ out.Satisfiable := by
  have recognized : exactCheck (ownBanks (fixture false)) = true := by
    apply (exactCheck_iff_majority (ownBanks_size _) (ownBanks_width (fixture_width false))).mpr
    intro a b c ha hb hc
    exact (positive_models _).mpr (BinaryCoreSummary.widthTwo_majority _ (frame_width (fixture false)) a b c
      ((positive_models _).mp ha) ((positive_models _).mp hb) ((positive_models _).mp hc))
  let g := compact (hull (ownBanks (fixture false)))
  have ready : summary (ownBanks (fixture false)) = some g := by simp [g,summary,recognized]
  have hit : projectWith (cache (fixture false).1) (fixture false) = some (finish (fixture false) g) := by
    unfold projectWith
    rw [ready,Option.map_some]
  exact ⟨_,hit,(project_sat (fixture_width false) hit).mpr ⟨fun _ => true,by decide +kernel⟩⟩

theorem new_flipped_declines : projectWith (cache (fixture true).1) (fixture true) = none := by
  have no : exactCheck (ownBanks (fixture true)) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    have closed := (exactCheck_iff_majority (ownBanks_size _) (ownBanks_width (fixture_width true))).mp found
    let a (v n : Nat) := n == v || n == 5 || n == 7
    have outer (v : Nat) : (outsideRows (fixture true)).eval (a v) = true := by
      rw [exterior_rows]
      simp [a,exterior,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]
    have single (v : Nat) (good : (localProjection (fixture true)).eval (a v) = true) :
        Models (ownBanks (fixture true)) (a v) :=
      (TernaryTriples.withFrame_model _ _ _).mpr ⟨frame_sound (outer v),good⟩
    have impossible := (TernaryTriples.withFrame_model _ _ _).mp (closed _ _ _
      (single 2 ((local_model ..).mpr (Or.inl rfl)))
      (single 3 ((local_model ..).mpr (Or.inr (Or.inl rfl))))
      (single 4 ((local_model ..).mpr (Or.inr (Or.inr rfl)))))
    have bad := (local_model true _).mp impossible.2
    simp [a,majority] at bad
  change (summary (ownBanks (fixture true))).map (finish (fixture true)) = none
  simp [summary,no]

private def longExterior : CNF Nat :=
  [[(2,true),(5,true),(6,true)],[(3,true),(5,true),(6,false)],
   [(5,false),(7,true),(8,true)],[(5,false),(7,true),(8,false)],
   [(5,false),(7,false),(8,true)],[(5,false),(7,false),(8,false)]]

def longFixture : Input :=
  (CanonicalResidual.BinaryBankHull.Controls.source true ++ longExterior,(0,1))

theorem untouched_rows_hide_guard : longFixture.1.IsExactThreeDistinct ∧
    (∀ a,(outsideRows longFixture).eval a = true → guard.eval a = true) ∧
    guard ∉ frame (cache longFixture.1) longFixture.2 := by
  refine ⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel),?_,?_⟩
  · have rows : outsideRows longFixture = longExterior := by decide +kernel
    intro a outside
    rw [rows] at outside
    cases a2 : a 2 <;> cases a3 : a 3 <;> cases a5 : a 5 <;> cases a6 : a 6 <;>
      cases a7 : a 7 <;> cases a8 : a 8 <;>
      simp [longExterior,guard,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
        a2,a3,a5,a6,a7,a8] at outside ⊢
  · intro learned
    have rows : directCore guard longFixture = [[(5,true),(6,true)],[(5,true),(6,false)]] := by
      decide +kernel
    exact (frame_exact (p := longFixture).mp learned).2
      ⟨fun v => v == 5,by rw [rows]; decide +kernel⟩

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Controls
