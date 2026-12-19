import ResidualNAEChainSaturateNative
import PvsNPNativeBridge

/-! The fixed-point promise still carries the full 3-SAT decision task. -/
namespace CanonicalResidual.NAEChain.Rewrite

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime

private def widthCheck (f : CNF Nat) : Bool := f.all (fun c => decide (c.length ≤ 3))

private theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀ c ∈ f, c.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

theorem P_eq_NP_of_fixed_decider (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f, (∀ r ∈ f, r.length ≤ 3) → locate f = none → (ask f = true ↔ f.Satisfiable)) :
    ∀ {Input : Type} (enc : Input ↪ List Bool), P enc = NP enc := by
  let run (f : CNF Nat) := if widthCheck f then ask (prepare f) else false
  have check : ComputableInPolyTime widthCheck encCNF encBool := by unfold widthCheck; fun_prop
  have machine : ComputableInPolyTime run encCNF encBool := check.ite (native.comp prepare_poly) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider run machine
  intro f
  change run f = true ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases pass : widthCheck f = true
  · have width := (widthCheck_iff f).mp pass
    have decided := (correct (prepare f) (prepare_width width) (prepare_fixed f)).trans (prepare_sat f)
    simpa [run,pass] using decided
  · simp [run,pass]

end CanonicalResidual.NAEChain.Rewrite

#print axioms CanonicalResidual.NAEChain.Rewrite.P_eq_NP_of_fixed_decider
