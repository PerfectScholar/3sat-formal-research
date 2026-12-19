import ResidualCofactorSchedule
import AffinePeriodHardness
import PvsNPNativeBridge

/-! Equality of the two cofactors has a short counterexample certificate, and exact equality is hard. -/
namespace CanonicalResidual.PhaseJoin.Cofactor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def EqualAtZero (f : CNF Nat) : Prop :=
  ∀ a, restrict f.eval 0 false a = restrict f.eval 0 true a

private theorem flip_update (a : Assignment) :
    AffinePeriodHardness.flip a = Function.update a 0 (!a 0) := by
  funext w
  cases w <;> simp [AffinePeriodHardness.flip]

theorem equal_iff_period (f : CNF Nat) : EqualAtZero f ↔ AffinePeriodHardness.HasPeriod f := by
  constructor
  · intro equal a
    have flipped : f.eval (AffinePeriodHardness.flip a) = restrict f.eval 0 (!a 0) a := by
      rw [flip_update,restrict]
    have original : f.eval a = restrict f.eval 0 (a 0) a := by rw [restrict,Function.update_eq_self]
    change f.eval (AffinePeriodHardness.flip a) = f.eval a
    rw [flipped,original]
    cases high : a 0
    · exact (equal a).symm
    · exact equal a
  · intro period a
    let high := Function.update a 0 true
    have flipped : AffinePeriodHardness.flip high = Function.update a 0 false := by
      funext w
      cases w <;> simp [AffinePeriodHardness.flip,high]
    have check := period high
    rw [flipped] at check
    exact check

private abbrev Certificate := CNF Nat × List Bool
private abbrev encCertificate := encPair encCNF encBits

def different (q : Certificate) : Bool :=
  restrict q.1.eval 0 false (SAT.assignment q.1 q.2) ^^ restrict q.1.eval 0 true (SAT.assignment q.1 q.2)

private theorem different_poly : ComputableInPolyTime different encCertificate encBool := by
  have overwrite (bit : Bool) : ComputableInPolyTime
      (fun p : Certificate × Nat => Function.update (SAT.assignment p.1.1 p.1.2) 0 bit p.2)
      (encPair encCertificate encNat) encBool := by
    have test := decide_eq' (snd encCertificate encNat) (const (encOut := encNat) 0)
    refine (ite_decide test (const bit) SAT.computableInPolyTime_assignment).of_enc_eq ?_
    intro p
    by_cases atZero : p.2 = 0 <;> simp [atZero]
  have cofactor (bit : Bool) : ComputableInPolyTime
      (fun q : Certificate => restrict q.1.eval 0 bit (SAT.assignment q.1 q.2)) encCertificate encBool :=
    CNF.computableInPolyTime_eval (fst encCNF encBits) (overwrite bit)
  exact bool_xor.comp ((cofactor false).prod (cofactor true))

private theorem xor_true_iff (x y : Bool) : (x ^^ y) = true ↔ x ≠ y := by
  cases x <;> cases y <;> decide

def equalityLanguage : Set (CNF Nat) := {f | EqualAtZero f}

private theorem verifies_difference : IsVerifier encCNF Polynomial.X different equalityLanguageᶜ := by
  classical
  apply IsVerifier.of_padding
  · intro f bits _ found equal
    have mismatch := (xor_true_iff ..).mp found
    exact mismatch (equal (SAT.assignment f bits))
  · intro f notEqual
    change ¬ ∀ a, restrict f.eval 0 false a = restrict f.eval 0 true a at notEqual
    obtain ⟨a,diff⟩ := not_forall.mp notEqual
    refine ⟨f.vars.map a,by simpa using SAT.length_vars_le f,fun pad => ?_⟩
    let b := SAT.assignment f (f.vars.map a ++ List.replicate pad false)
    have sides (bit : Bool) : restrict f.eval 0 bit b = restrict f.eval 0 bit a := by
      apply CNF.eval_congr
      intro v live
      by_cases atZero : v = 0
      · simp [atZero]
      · simp only [Function.update_of_ne atZero]
        exact SAT.assignment_vars_map_append f a _ live
    change (restrict f.eval 0 false b ^^ restrict f.eval 0 true b) = true
    rw [sides false,sides true]
    exact (xor_true_iff ..).mpr diff

theorem equal_coNP_complete : coNPComplete encCNF equalityLanguage := by
  have upper : equalityLanguage ∈ coNP encCNF :=
    mem_coNP.mpr (mem_NP.mpr ⟨_,_,different_poly,verifies_difference⟩)
  have lower : PolyTimeReducible encCNF encCNF UNSAT equalityLanguage :=
    ⟨AffinePeriodHardness.query,AffinePeriodHardness.query_polynomial,fun f =>
      mem_UNSAT.trans ((equal_iff_period _).trans (AffinePeriodHardness.period_iff_unsat f)).symm⟩
  exact ⟨upper,CookLevin.UNSAT_coNPComplete.2.trans lower⟩

theorem equality_hard_on_satisfiable_width_three (f : CNF Nat) :
    ResidualThresholdCNF.WidthThree (AffinePeriodHardness.query f) ∧
    (AffinePeriodHardness.query f).Satisfiable ∧
    (EqualAtZero (AffinePeriodHardness.query f) ↔ ¬ f.Satisfiable) :=
  ⟨AffinePeriodHardness.query_width f,AffinePeriodHardness.query_sat f,
    (equal_iff_period _).trans (AffinePeriodHardness.period_iff_unsat f)⟩

private def widthTest (f : CNF Nat) : Bool := f.all fun row => decide (row.length ≤ 3)

theorem P_eq_NP_of_cofactor_equality (check : CNF Nat → Bool)
    (native : ComputableInPolyTime check encCNF encBool)
    (correct : ∀ f, ResidualThresholdCNF.WidthThree f → f.Satisfiable → (check f = true ↔ EqualAtZero f))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  have testPoly : ComputableInPolyTime widthTest encCNF encBool := by unfold widthTest; fun_prop
  have satPoly := bool_not.comp (native.comp AffinePeriodHardness.query_polynomial)
  refine PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider
    (fun f => widthTest f && !check (AffinePeriodHardness.query f)) (bool_and' testPoly satPoly) ?_ enc
  intro f
  obtain ⟨width,sat,sound⟩ := equality_hard_on_satisfiable_width_three f
  have upper := (correct _ width sat).trans sound
  change (widthTest f && !check (AffinePeriodHardness.query f)) = true ↔
    (∀ row ∈ f, row.length ≤ 3) ∧ f.Satisfiable
  simp only [Bool.and_eq_true,widthTest,List.all_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  by_cases yes : check (AffinePeriodHardness.query f) = true
  · simp [yes,upper.mp yes]
  · have hasModel : f.Satisfiable := by
      by_contra no
      exact yes (upper.mpr no)
    simp [Bool.eq_false_iff.mpr yes,hasModel]

end CanonicalResidual.PhaseJoin.Cofactor

#print axioms CanonicalResidual.PhaseJoin.Cofactor.equal_coNP_complete
#print axioms CanonicalResidual.PhaseJoin.Cofactor.equality_hard_on_satisfiable_width_three
#print axioms CanonicalResidual.PhaseJoin.Cofactor.P_eq_NP_of_cofactor_equality
