import ResidualSemanticSupportBinaryQuotient
import ResidualSemanticSupportSignedLearningNative
import ResidualPhaseCommonQuotientNative

/-! Charge the global implication queries, quotient, and remaining learning rounds in bit time. -/
namespace CanonicalResidual.SemanticSupport.BinaryQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityReach (encEdge encEdges)

set_option maxHeartbeats 650000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow

private theorem background_poly : ComputableInPolyTime background C ProjectionWidth.Unate.encPhases := by
  have narrow : ComputableInPolyTime (fun r : Clause Nat => decide (r.length ≤ 2)) R encBool :=
    unary_le' (length_list BatchBinary.encLit) (const 2)
  have keep : ComputableInPolyTime SignedSaturation.smallRows C C := by
    change ComputableInPolyTime (List.filter (fun r : Clause Nat => decide (r.length ≤ 2)))
      (encList R) (encList R)
    exact filter narrow
  change ComputableInPolyTime background C (encPair C C)
  unfold background
  exact keep.prod keep

theorem edges_poly : ComputableInPolyTime edges C encEdges := by
  let a := fst encNat BatchBinary.encLit
  let b := (snd encNat BatchBinary.encLit).fst'
  have useful := bool_not.comp (beq a b)
  exact (filter useful).comp (ProjectionWidth.CommonQuotient.plan_poly.comp background_poly)

theorem contract_poly : ComputableInPolyTime (fun p : CNF Nat × List ParityReach.Edge => contract p.1 p.2)
    (encPair C encEdges) C :=
  AutarkyProfile.uniqueRows_poly.comp (HornPair.clean_poly.comp HornPair.quotientWith_poly)

private theorem package_poly : ComputableInPolyTime (fun f : CNF Nat => (f,edges f)) C (encPair C encEdges) :=
  id'.prod edges_poly

theorem prepare_poly : ComputableInPolyTime prepare C C := by
  apply (contract_poly.comp package_poly).of_enc_eq
  intro f
  unfold prepare
  rfl

private theorem choose_poly (k : Nat) : ComputableInPolyTime (fun p : CNF Nat × List ParityReach.Edge =>
    if p.2.isEmpty then SignedLearning.advance k p.1 else contract p.1 p.2) (encPair C encEdges) C := by
  have gate : ComputableInPolyTime (fun p : CNF Nat × List ParityReach.Edge => p.2.isEmpty)
      (encPair C encEdges) encBool := (listIsEmpty' encEdge).comp (snd C encEdges)
  have fallback : ComputableInPolyTime (fun p : CNF Nat × List ParityReach.Edge => SignedLearning.advance k p.1)
      (encPair C encEdges) C := (SignedLearning.advance_poly k).comp (fst C encEdges)
  exact gate.ite fallback contract_poly

theorem advance_poly (k : Nat) : ComputableInPolyTime (advance k) C C := by
  apply ((choose_poly k).comp package_poly).of_enc_eq
  intro f
  unfold advance
  rfl

theorem saturate_poly (k : Nat) : ComputableInPolyTime (saturate k) C C := by
  have run := (iterate_spec SignedLearning.fuel_poly (SignedLearning.initial_poly k) (advance_poly k)
    (fun f _ g => SignedSaturation.StateBound f g ∧ g.Nodup) (SignedLearning.initial_bound k)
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
      (iterate_bound k (SignedLearning.fuel f) f).2,saturate_fixed k f⟩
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

end CanonicalResidual.SemanticSupport.BinaryQuotient
