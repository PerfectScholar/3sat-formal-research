import ResidualPivotChainClosure
import ResidualBoundedPivotNative
import ResidualNAEChainSaturateNative

/-! The shared state bound covers a single program on binary-encoded CNF. -/
namespace CanonicalResidual.PivotChainClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open NAEChain.Rewrite (encSweep bounded_sweep_poly)

theorem advance_poly : ComputableInPolyTime advance encSweep encSweep := by
  let formula := snd encBool encCNF
  let view := ((fst encSweep encNat).snd').prod (snd encSweep encNat)
  have hit : ComputableInPolyTime (fun p : Stage × Nat => (false,BoundedPivot.output (p.1.2,p.2)))
      (encPair encSweep encNat) encSweep :=
    (const false).prod (BoundedPivot.output_poly.comp view)
  have scan := optionElimWithInput
    (body := fun (s : Stage) v => (false,BoundedPivot.output (s.2,v)))
    (BoundedPivot.pick_poly.comp formula) NAEChain.Rewrite.advance_poly hit
  exact (fst encBool encCNF).ite id' scan

theorem prepareState_poly : ComputableInPolyTime prepareState encCNF encSweep :=
  bounded_sweep_poly advance advance_poly advance_potential
    (fun _ _ hr => advance_rows hr) advance_names

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF :=
  (snd encBool encCNF).comp prepareState_poly

abbrev FixedThreeSATInput :=
  {f : CNF Nat // (∀ r ∈ f, r.length ≤ 3) ∧ fixed f}

def encFixed : FixedThreeSATInput ↪ List Bool :=
  (Function.Embedding.subtype _).trans encCNF

private def widthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [widthCheck, List.all_eq_true]

def reduceToFixed (f : CNF Nat) : FixedThreeSATInput :=
  if pass : widthCheck f then
    ⟨prepare f, prepare_width ((widthCheck_iff f).mp pass), prepare_fixed f⟩
  else
    ⟨prepare [[]], prepare_width (by simp), prepare_fixed [[]]⟩

theorem reduceToFixed_poly : ComputableInPolyTime reduceToFixed encCNF encFixed := by
  have check : ComputableInPolyTime widthCheck encCNF encBool := by unfold widthCheck; fun_prop
  apply (check.ite prepare_poly (const (prepare [[]]))).of_enc_eq
  intro f
  by_cases pass : widthCheck f = true <;> simp [reduceToFixed, pass, encFixed]

theorem reduceToFixed_correct (f : CNF Nat) : (reduceToFixed f).1.Satisfiable ↔ f ∈ ThreeSAT := by
  change (reduceToFixed f).1.Satisfiable ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases pass : widthCheck f = true
  · simpa [reduceToFixed, pass] using prepare_sat f
  · have no : ¬ (prepare [[]]).Satisfiable := by
      rw [prepare_sat]
      simp [CNF.Satisfiable, CNF.eval_cons]
    simp [reduceToFixed, pass, no]

theorem P_eq_NP_of_joint_fixed_solver (solver : FixedThreeSATInput → Bool)
    (native : ComputableInPolyTime solver encFixed encBool)
    (correct : ∀ f, solver f = true ↔ f.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ reduceToFixed)
    (native.comp reduceToFixed_poly) (fun f => (correct _).trans (reduceToFixed_correct f)) enc

end CanonicalResidual.PivotChainClosure

#print axioms CanonicalResidual.PivotChainClosure.prepareState_poly
#print axioms CanonicalResidual.PivotChainClosure.prepare_poly
#print axioms CanonicalResidual.PivotChainClosure.reduceToFixed_poly
#print axioms CanonicalResidual.PivotChainClosure.reduceToFixed_correct
#print axioms CanonicalResidual.PivotChainClosure.P_eq_NP_of_joint_fixed_solver
