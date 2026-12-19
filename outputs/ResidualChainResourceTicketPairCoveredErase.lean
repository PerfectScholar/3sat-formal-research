import ResidualPairCoveredEraseNative
import ResidualChainResourceTicketPairErase

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.PairCovered

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open LiveDemand

set_option maxHeartbeats 790000

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

def reduce (f : CNF Nat) : CNF Nat := PairCoveredErase.closure (CoveredProjection.reduce f)

theorem reduce_poly : ComputableInPolyTime reduce C C := PairCoveredErase.closure_poly.comp CoveredProjection.reduce_poly

theorem reduce_project (f : CNF Nat) : (reduce f).Satisfiable ↔ (board f).Satisfiable :=
  (PairCoveredErase.closure_sat (CoveredProjection.reduce f)).trans (CoveredProjection.reduce_project f)

theorem reduce_sublist_absolute (f : CNF Nat) : (reduce f).Sublist (PairErase.reduce f) :=
  PairCoveredErase.closure_sublist_absolute (CoveredProjection.reduce f)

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

def solve (cap : Nat) (f : CNF Nat) : Option Bool :=
  (inspect cap f).orElse (fun _ => PairErase.solve cap f)

attribute [local irreducible] inspect PairErase.solve in
theorem solve_exact {cap : Nat} {f : CNF Nat} {answer : Bool} (found : solve cap f = some answer) :
    answer = true ↔ f.Satisfiable := by
  cases h : inspect cap f with
  | none => exact PairErase.solve_exact (by simpa [solve,h] using found)
  | some b =>
    have same : b = answer := by simpa [solve,h] using found
    exact same ▸ inspect_exact h

attribute [local irreducible] inspect PairErase.solve in
theorem solve_extends {cap : Nat} {f : CNF Nat} {answer : Bool} (old : PairErase.solve cap f = some answer) :
    solve cap f = some answer := by
  cases h : inspect cap f with
  | none => simp [solve,h,old]
  | some b =>
    have same : b = answer := Bool.eq_iff_iff.mpr ((inspect_exact h).trans (PairErase.solve_exact old).symm)
    simp [solve,h,same]

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) C O :=
  BinaryTorsoPath.Mixed.orElse_poly (inspect_poly cap) (PairErase.solve_poly cap)

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.PairCovered
