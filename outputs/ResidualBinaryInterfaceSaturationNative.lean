import ResidualBinaryInterfaceSaturation
import ResidualBinaryInterfaceNative
import ResidualPivotChainClosureNative

/-! Charge the full rescan schedule on the binary-encoded input. -/
namespace CanonicalResidual.BinaryInterfaceSaturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open NAEChain.Rewrite (encSweep bounded_sweep_poly)

private abbrev encRegion := encPair (encPair encNat encNat) (encList encNat)

private def scan (s : Stage) : Stage :=
  (BinaryInterface.locate s.2).elim (true,s.2)
    (fun q => (false,BinaryInterface.replace s.2 q))

private theorem scan_poly : ComputableInPolyTime scan encSweep encSweep := by
  let formula := snd encBool encCNF
  have read : ComputableInPolyTime (fun p : Stage × TwoTerminal.Region => (p.1.2,p.2))
      (encPair encSweep encRegion) (encPair encCNF encRegion) :=
    (fst encSweep encRegion).snd'.prod (snd encSweep encRegion)
  have hit : ComputableInPolyTime (fun p : Stage × TwoTerminal.Region =>
      (false,BinaryInterface.replace p.1.2 p.2)) (encPair encSweep encRegion) encSweep :=
    (const false).prod (BinaryInterface.replace_poly.comp read)
  exact optionElimWithInput (body := fun (s : Stage) q => (false,BinaryInterface.replace s.2 q))
    (BinaryInterface.locate_poly.comp formula) ((const true).prod formula) hit

theorem advance_poly : ComputableInPolyTime advance encSweep encSweep := by
  let earlier := snd encSweep encSweep
  have choose : ComputableInPolyTime (fun p : Stage × Stage =>
      if p.2.1 then scan p.1 else p.2) (encPair encSweep encSweep) encSweep :=
    earlier.fst'.ite (scan_poly.comp (fst encSweep encSweep)) earlier
  have moving := choose.comp (id'.prod PivotChainClosure.advance_poly)
  exact (fst encBool encCNF).ite id' moving

theorem prepareState_poly : ComputableInPolyTime prepareState encCNF encSweep :=
  bounded_sweep_poly advance advance_poly advance_potential (fun _ _ hr => advance_rows hr) advance_names

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF :=
  (snd encBool encCNF).comp prepareState_poly

abbrev FixedThreeSATInput := {f : CNF Nat // (∀ r ∈ f, r.length ≤ 3) ∧ fixed f}

def encFixed : FixedThreeSATInput ↪ List Bool :=
  (Function.Embedding.subtype _).trans encCNF

private def widthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

def reduceToFixed (f : CNF Nat) : FixedThreeSATInput :=
  if h : widthCheck f then
    ⟨prepare f,prepare_width ((widthCheck_iff f).mp h),prepare_fixed f⟩
  else
    ⟨prepare [[]],prepare_width (by simp),prepare_fixed [[]]⟩

theorem reduceToFixed_poly : ComputableInPolyTime reduceToFixed encCNF encFixed := by
  have check : ComputableInPolyTime widthCheck encCNF encBool := by unfold widthCheck; fun_prop
  apply (check.ite prepare_poly (const (prepare [[]]))).of_enc_eq
  intro f
  by_cases h : widthCheck f = true <;> simp [reduceToFixed,h,encFixed]

theorem reduceToFixed_correct (f : CNF Nat) : (reduceToFixed f).1.Satisfiable ↔ f ∈ ThreeSAT := by
  change (reduceToFixed f).1.Satisfiable ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases h : widthCheck f = true
  · simpa [reduceToFixed,h] using prepare_sat f
  · have no : ¬ (prepare [[]]).Satisfiable := by rw [prepare_sat]; simp [CNF.Satisfiable,CNF.eval_cons]
    simp [reduceToFixed,h,no]

theorem P_eq_NP_of_fixed_solver (ask : FixedThreeSATInput → Bool)
    (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀ f, ask f = true ↔ f.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduceToFixed)
    (native.comp reduceToFixed_poly) (fun f => (correct _).trans (reduceToFixed_correct f)) enc

end CanonicalResidual.BinaryInterfaceSaturation

#print axioms CanonicalResidual.BinaryInterfaceSaturation.prepare_poly
#print axioms CanonicalResidual.BinaryInterfaceSaturation.reduceToFixed_correct
#print axioms CanonicalResidual.BinaryInterfaceSaturation.P_eq_NP_of_fixed_solver
