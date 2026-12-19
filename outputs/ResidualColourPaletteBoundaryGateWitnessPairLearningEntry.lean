import ResidualColourPaletteBoundaryGateWitnessPairLearning

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairLearning

open Cslib.Logic.PL
open Support (Bank Setup Scope)
open WitnessSplit (Covered)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

def solveFormula (f : CNF Nat) : Option Bool :=
  (WitnessClosure.verdict f).orElse fun _ => WitnessClosure.decideFormula f

def solveLearned (q : Scope × CNF Nat) : Option Bool :=
  if q.2.isEmpty then none else solveFormula (WitnessBinary.formula q.1 ++ q.2)

def decideLocal (s : Scope) : Option Bool := solveLearned (s,learned s)

def direct (s : Scope) : Option Bool :=
  WitnessSeparator.meetAnswers ((WitnessSplit.components s).map fun g => decideLocal (s.1,g))

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else direct (q.2.1.1,WitnessSplit.trim q.2.1)

def runBank (b : Bank) : Option Bool :=
  (attempt (WitnessSplit.prepare b.flatten)).orElse fun _ => WitnessClosure.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

theorem solve_formula_exact {f : CNF Nat} {b : Bool} (hit : solveFormula f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : WitnessClosure.verdict f with
  | none => exact WitnessClosure.decide_formula_exact (by simpa [solveFormula,h] using hit)
  | some v =>
    have eq : v = b := by simpa [solveFormula,h] using hit
    exact eq ▸ WitnessClosure.verdict_exact h

theorem decide_local_exact {s : Scope} {b : Bool} (hit : decideLocal s = some b) :
    b = true ↔ Covered s.1 s.2 := by
  unfold decideLocal solveLearned at hit
  split at hit
  · cases hit
  · exact (solve_formula_exact (f := strengthen s) hit).trans (strengthen_exact s)

theorem direct_exact {s : Scope} {b : Bool} (hit : direct s = some b) :
    b = true ↔ ∀ g ∈ WitnessSplit.components s,Covered s.1 g := by
  change WitnessSeparator.meetAnswers _ = some b at hit
  cases b
  · refine ⟨Bool.noConfusion,?_⟩
    intro each
    obtain ⟨g,hg,bad⟩ := List.mem_map.mp (WitnessSeparator.meet_false hit)
    exact Bool.noConfusion ((decide_local_exact bad).mpr (each g hg))
  · exact ⟨fun _ g hg => (decide_local_exact
      (WitnessSeparator.meet_true hit _ (List.mem_map_of_mem hg))).mp rfl,fun _ => rfl⟩

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt (WitnessSplit.prepare f) = some b) :
    b = true ↔ f.Satisfiable := by
  classical
  unfold attempt at hit
  split at hit
  · rename_i no
    cases hit
    exact ⟨Bool.noConfusion,fun yes => ((WitnessSeparator.board_flag f).mp no)
      ((WitnessSplit.decomposition_exact f).mp yes).1 |>.elim⟩
  · rename_i live
    have sat : (Cones.board f).Satisfiable :=
      not_not.mp (fun no => live ((WitnessSeparator.board_flag f).mpr no))
    exact (direct_exact hit).trans ⟨fun each => (WitnessSplit.decomposition_exact f).mpr ⟨sat,each⟩,
      fun yes => ((WitnessSplit.decomposition_exact f).mp yes).2⟩

theorem run_bank_exact {b : Bank} {r : Bool} (hit : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  cases h : attempt (WitnessSplit.prepare b.flatten) with
  | none => exact WitnessClosure.run_bank_exact (by simpa [runBank,h] using hit)
  | some v =>
    have same : v = r := by simpa [runBank,h] using hit
    exact same ▸ attempt_exact h

theorem run_exact {q : Input} {r : Bool} (hit : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,hs,found⟩ := Option.bind_eq_some_iff.mp hit
  exact (run_bank_exact found).trans (Leaves.compile_exact hs)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairLearning
