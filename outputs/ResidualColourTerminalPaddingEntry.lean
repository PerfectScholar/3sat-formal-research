import ResidualColourTerminalPaddingEraseNative
import ResidualColourTerminalPaddingHardness

namespace CanonicalResidual.ColourApexFold.TerminalPadding.Erase

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Verdict := Option Bool
private abbrev H := TerminalPadding.encNetwork
private abbrev D := encOption encBool

def answerGraph (g : Graph) : Verdict := (scan g).bind BalancedPort.evaluate

theorem answer_graph_exact {g : Graph} {b : Bool} (result : answerGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  cases found : scan g with
  | none => simp [answerGraph,found] at result
  | some out =>
    have reduced : BalancedPort.evaluate out = some b := by simpa only [answerGraph,found,Option.bind_some] using result
    exact (BalancedPort.evaluate_exact reduced).trans (scan_exact found)

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  (optionElimWithInput (body := fun (_ : Graph) out => BalancedPort.evaluate out)
    scan_poly (const (encOut := D) none) (BalancedPort.evaluate_poly.comp (snd H H))).of_enc_eq
    (fun g => by cases found : scan g <;> simp [answerGraph,found])

def solveCNF (cap : Nat) (f : CNF Nat) : Verdict :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => BalancedPort.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact BalancedPort.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : BalancedPort.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (BalancedPort.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (BalancedPort.solve_cnf_poly cap) ((optionSome encBool).comp (snd encCNF encBool))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.Erase
