import ResidualChainResourceTicketPivotProjection
import ResidualSilentPivotNative

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.PivotProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open LiveDemand

set_option maxHeartbeats 750000

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

def reduce (f : CNF Nat) : CNF Nat := SilentPivot.closure (prepare f)

theorem reduce_poly : ComputableInPolyTime reduce C C := SilentPivot.closure_poly.comp prepare_poly

theorem reduce_project (f : CNF Nat) : (reduce f).Satisfiable ↔ (board f).Satisfiable :=
  (SilentPivot.closure_sat (prepare f)).trans (prepare_project f)

def inspect (cap : Nat) (f : CNF Nat) : Option Bool :=
  (terminal cap (reduce f)).elim none (DemandTrim.accept f)

attribute [local irreducible] terminal reduce checked in
theorem inspect_exact {cap : Nat} {f : CNF Nat} {answer : Bool} (found : inspect cap f = some answer) :
    answer = true ↔ f.Satisfiable := by
  cases result : terminal cap (reduce f) with
  | none => simp [inspect,result] at found
  | some b =>
    have correct := (terminal_exact result).trans (reduce_project f)
    cases b
    · have no : ¬ f.Satisfiable := fun ⟨a,yes⟩ => Bool.false_ne_true (correct.mpr ⟨a,project_model yes⟩)
      have same : answer = false := by simpa [inspect,result,DemandTrim.accept] using found.symm
      simp [same,no]
    · by_cases ready : checked f = true
      · have same : answer = true := by simpa [inspect,result,DemandTrim.accept,ready] using found.symm
        rw [same]
        exact correct.trans (checked_sat ready)
      · simp [inspect,result,DemandTrim.accept,ready] at found

attribute [local irreducible] terminal reduce checked in
theorem inspect_poly (cap : Nat) : ComputableInPolyTime (inspect cap) C O := by
  let entered := (terminal_poly cap).comp reduce_poly
  let ok := checked_poly.comp (fst C B)
  let yes := ok.ite (const (encOut := O) (some true)) (const none)
  let no := const (encIn := encPair C B) (encOut := O) (some false)
  exact optionElimWithInput (body := fun f b => DemandTrim.accept f b) entered (const none) ((snd C B).ite yes no)

attribute [local irreducible] reduce checked smallDecision in
theorem inspect_small {cap : Nat} {f : CNF Nat} (ready : checked f = true)
    (fits : (reduce f).distinctVars.length ≤ cap) : (inspect cap f).isSome = true := by
  cases h : smallDecision cap (reduce f) <;> simp [inspect,terminal,fits,h,DemandTrim.accept,ready]

attribute [local irreducible] inspect checked in
theorem padded_small {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (fits : f.distinctVars.length ≤ cap) : (inspect cap (Barrier.raw cap f)).isSome = true := by
  have ready : checked (Barrier.raw cap f) = true :=
    ((Split.shapeCheck_exact _).mp (Split.encode_shape _ (Barrier.pad_width cap shape))).1
  exact inspect_small ready ((padded_support (cap := cap) shape).trans fits)

attribute [local irreducible] inspect checked in
theorem guarded_small {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (fits : f.distinctVars.length ≤ cap) : (inspect cap (ParityGuards.rawGuarded cap f)).isSome = true := by
  have ready : checked (ParityGuards.rawGuarded cap f) = true :=
    ((Split.shapeCheck_exact _).mp (Split.encode_shape _ (Barrier.pad_width cap (ParityGuards.guarded_exact shape)))).1
  exact inspect_small ready ((guarded_support (cap := cap) shape).trans fits)

def solve (cap : Nat) (f : CNF Nat) : Option Bool :=
  (inspect cap f).orElse (fun _ => AutarkyRecovery.solve cap f)

attribute [local irreducible] inspect AutarkyRecovery.solve in
theorem solve_exact {cap : Nat} {f : CNF Nat} {answer : Bool} (found : solve cap f = some answer) :
    answer = true ↔ f.Satisfiable := by
  cases h : inspect cap f with
  | none => exact AutarkyRecovery.solve_exact (by simpa [solve,h] using found)
  | some b =>
    have same : b = answer := by simpa [solve,h] using found
    exact same ▸ inspect_exact h

attribute [local irreducible] inspect AutarkyRecovery.solve in
theorem solve_extends {cap : Nat} {f : CNF Nat} {answer : Bool} (old : AutarkyRecovery.solve cap f = some answer) :
    solve cap f = some answer := by
  cases h : inspect cap f with
  | none => simp [solve,h,old]
  | some b =>
    have same : b = answer := Bool.eq_iff_iff.mpr ((inspect_exact h).trans (AutarkyRecovery.solve_exact old).symm)
    simp [solve,h,same]

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) C O :=
  BinaryTorsoPath.Mixed.orElse_poly (inspect_poly cap) (AutarkyRecovery.solve_poly cap)

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.PivotProjection
