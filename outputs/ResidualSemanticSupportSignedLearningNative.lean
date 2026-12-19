import ResidualSemanticSupportSignedLearning
import ResidualSemanticSupportSignedSaturationNative

/-! Account for the repeated phase scans, duplicate tests, and the binary rows they retain. -/
namespace CanonicalResidual.SemanticSupport.SignedLearning

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 650000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow

theorem fresh_poly (k : Nat) : ComputableInPolyTime (fresh k) C C := by
  have generated : ComputableInPolyTime (guards k) C C :=
    ForcedFlood.guards_poly.comp (SignedFlood.planList_poly k)
  have check : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => !(p.1.contains p.2))
      (encPair C R) encBool := bool_not.comp (contains (fst C R) (snd C R))
  exact filterWithInput generated check

private theorem unary_poly (k : Nat) : ComputableInPolyTime (unary k) C C :=
  AutarkyProfile.uniqueRows_poly.comp (FloodClosure.saturate_poly k)

private theorem signed_poly (k : Nat) : ComputableInPolyTime (signed k) C C :=
  AutarkyProfile.uniqueRows_poly.comp (SignedFlood.prepare_poly k)

theorem initial_poly (k : Nat) : ComputableInPolyTime (initial k) C C :=
  (unary_poly k).comp AutarkyProfile.uniqueRows_poly

private theorem select_poly {rebuild otherwise : CNF Nat → CNF Nat}
    (rebuildPoly : ComputableInPolyTime rebuild C C) (otherwisePoly : ComputableInPolyTime otherwise C C) :
    ComputableInPolyTime (fun f => if (rebuild f).numVars < f.numVars then rebuild f else otherwise f) C C := by
  let count := SignedSaturation.count_poly
  let old := fst C C
  let new := snd C C
  have cond := unary_lt' (count.comp new) (count.comp old)
  have output := cond.ite new (otherwisePoly.comp old)
  exact (output.comp (id'.prod rebuildPoly)).of_enc_eq (fun _ => by simp [decide_eq_true_eq])

theorem advance_poly (k : Nat) : ComputableInPolyTime (advance k) C C := by
  have learn := listAppend' id' (fresh_poly k)
  exact select_poly (unary_poly k) (select_poly (signed_poly k) learn)

theorem fuel_poly : ComputableInPolyTime fuel C encUnary := by
  have test : ComputableInPolyTime (fun r : Clause Nat => decide (2 < r.length)) R encBool :=
    unary_lt' (const 2) (length_list BatchBinary.encLit)
  have wide := (length_list R).comp (filter test)
  have count := SignedSaturation.count_poly
  have twice := unary_mul' (const 2) count
  have short := unary_add' (unary_add' (const 1) twice) (unary_mul' twice twice)
  have rows := unary_add' (unary_add' wide short) (const 1)
  have run := unary_mul' rows (unary_add' count (const 1))
  exact run.of_enc_eq (fun f => by simp [fuel,SignedSaturation.rowBudget,SignedSaturation.wideRows,pow_two])

theorem saturate_poly (k : Nat) : ComputableInPolyTime (saturate k) C C := by
  have run := (iterate_spec fuel_poly (initial_poly k) (advance_poly k)
    (fun f _ g => SignedSaturation.StateBound f g ∧ g.Nodup) (initial_bound k)
    (fun _ _ _ _ h => advance_bound k h)
    (size := SignedSaturation.bitBudget) SignedSaturation.bitBudget_poly
    (fun _ _ _ _ h => SignedSaturation.state_bits h.1)).1
  exact run.of_enc_eq (fun _ => rfl)

private def widthCheck (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 3))

private theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

def prepareThree (k : Nat) (f : CNF Nat) : CNF Nat := if widthCheck f then saturate k f else [[]]

theorem prepareThree_poly (k : Nat) : ComputableInPolyTime (prepareThree k) C C := by
  have check : ComputableInPolyTime widthCheck C encBool :=
    allWithInput id' (unary_le' ((length_list BatchBinary.encLit).comp (snd C R)) (const 3))
  exact (check.ite (saturate_poly k) (const ([[]] : CNF Nat))).of_enc_eq (fun _ => rfl)

def Fixed (k : Nat) (f : CNF Nat) : Prop :=
  (∀ r ∈ f, r.length ≤ 3) ∧ f.Nodup ∧ advance k f = f

theorem prepareThree_fixed (k : Nat) (f : CNF Nat) : Fixed k (prepareThree k f) := by
  unfold prepareThree
  split
  · rename_i good
    exact ⟨saturate_width k (by decide : 2 ≤ 3) ((widthCheck_iff f).mp good),
      (iterate_bound k (fuel f) f).2,saturate_fixed k f⟩
  · exact ⟨by simp,by simp,rfl⟩

theorem prepareThree_exact (k : Nat) (f : CNF Nat) : (prepareThree k f).Satisfiable ↔ f ∈ ThreeSAT := by
  change (prepareThree k f).Satisfiable ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases good : widthCheck f = true
  · simpa [prepareThree,good] using saturate_sat k f
  · simp [prepareThree,good,CNF.Satisfiable,CNF.eval_cons]

def FixedThreeSAT (k : Nat) : Set (CNF Nat) := {f | Fixed k f ∧ f.Satisfiable}

theorem fixedThreeSAT_hard (k : Nat) : NPHard C (FixedThreeSAT k) := by
  apply ThreeSAT_npHard.trans ⟨prepareThree k,prepareThree_poly k,?_⟩
  intro f
  change f ∈ ThreeSAT ↔ Fixed k (prepareThree k f) ∧ (prepareThree k f).Satisfiable
  rw [and_iff_right (prepareThree_fixed k f)]
  exact (prepareThree_exact k f).symm

theorem P_eq_NP_of_fixed_solver (k : Nat) (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask C encBool)
    (correct : ∀ f, Fixed k f → (ask f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ prepareThree k)
    (native.comp (prepareThree_poly k))
    (fun f => (correct _ (prepareThree_fixed k f)).trans (prepareThree_exact k f)) enc

end CanonicalResidual.SemanticSupport.SignedLearning
