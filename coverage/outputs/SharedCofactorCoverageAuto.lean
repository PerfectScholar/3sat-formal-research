import SharedCofactorCoverageCost
import ResidualScopeConsistencyNative
import Lean.Data.Json

namespace CanonicalResidual.Coverage.SharedCofactorFold.Automatic

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SemanticSupport
open ThreeGroupsOneException (Formula)

private def iterateStable (step : Formula → Formula) : Nat → Formula → Formula
  | 0, f => f
  | n + 1, f =>
    let next := step f
    if next == f then f else iterateStable step n next

private theorem iterateStable_eq (step : Formula → Formula) (n : Nat) (f : Formula) :
    iterateStable step n f = (step^[n]) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [iterateStable, Function.iterate_succ_apply]
    split
    · rename_i hit
      have fixed : step f = f := beq_iff_eq.mp hit
      rw [fixed, Function.iterate_fixed fixed]
    · exact ih (step f)

private def prepare (f : Formula) : Formula :=
  if PairLearning.widthCheck f then
    iterateStable (ChoiceLearning.advance 1) (SignedLearning.fuel f) (SignedLearning.initial 1 f)
  else [[]]

private theorem prepare_eq (f : Formula) : prepare f = ChoiceLearning.prepareThree 1 f := by
  simp only [prepare, ChoiceLearning.prepareThree, ChoiceLearning.saturate, iterateStable_eq]

/-- Compare #374 at cap zero with the same decision entry extended by one
checked cofactor fold. Share normalization and stop each pass at a fixed point. -/
def inspect (f : Formula) : Option Bool × Option Bool :=
  let prepared := prepare f
  let before := DirectRecognition.solve CoverageGain.cap prepared
  (before, before.orElse (fun _ =>
    (Compaction.run prepared).bind (fun g => DirectRecognition.solve CoverageGain.cap (prepare g))))

private theorem inspect_eq (f : Formula) :
    inspect f = (CoverageGain.old f, (CoverageGain.old f).orElse (fun _ => CoverageGain.improved f)) := by
  simp only [inspect, prepare_eq, CoverageGain.old, CoverageGain.improved, DirectRecognition.normalizedSolve]
  rfl

def solve (f : Formula) : Option Bool := (inspect f).2

theorem keeps_old {f : Formula} {b : Bool} (hit : CoverageGain.old f = some b) :
    inspect f = (some b, some b) := by
  simp [inspect_eq, hit]

theorem new_coverage_iff {f : Formula} {b : Bool} :
    inspect f = (none, some b) ↔ CoverageGain.old f = none ∧ CoverageGain.improved f = some b := by
  cases before : CoverageGain.old f <;> simp [inspect_eq, before]

theorem solve_sound {f : Formula} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases before : CoverageGain.old f with
  | none =>
    apply CoverageGain.improved_sound
    simpa [solve, inspect_eq, before] using hit
  | some oldAnswer =>
    have same : oldAnswer = b := by simpa [solve, inspect_eq, before] using hit
    subst b
    exact DirectRecognition.normalized_sound before

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b)
    CoverageGain.old_poly CoverageGain.improved_poly
    ((optionSome encBool).comp (snd encCNF encBool))).of_enc_eq (fun f => by
      cases before : CoverageGain.old f <;> simp [solve, inspect_eq, before])

theorem known_gain : inspect SearchFixture.formula = (none, some true) :=
  new_coverage_iff.mpr ⟨CoverageGain.fixture_old_none, CoverageGain.fixture_improved_true⟩

/-- Forward an answer only when the designated core entry is undecided on the
same input. An existing core answer skips the coverage solver entirely. -/
def newAgainst (core : Formula → Option Bool) (f : Formula) : Option Bool :=
  match core f with
  | some _ => none
  | none => solve f

theorem newAgainst_iff {core : Formula → Option Bool} {f : Formula} {b : Bool} :
    newAgainst core f = some b ↔ core f = none ∧ solve f = some b := by
  cases prior : core f <;> simp [newAgainst, prior]

theorem newAgainst_sound {core : Formula → Option Bool} {f : Formula} {b : Bool}
    (hit : newAgainst core f = some b) : b = true ↔ f ∈ ThreeSAT :=
  solve_sound (newAgainst_iff.mp hit).2

theorem newAgainst_poly {core : Formula → Option Bool}
    (cost : ComputableInPolyTime core encCNF (encOption encBool)) :
    ComputableInPolyTime (newAgainst core) encCNF (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : Formula) (_ : Bool) => (none : Option Bool))
    cost solve_poly (const none)).of_enc_eq (fun f => by
      cases prior : core f <;> simp [newAgainst, prior])

def handoff405 : Formula → Option Bool := newAgainst ScopeConsistency.run

theorem handoff405_certificate :
    ComputableInPolyTime handoff405 encCNF (encOption encBool) ∧
    ∀ f b, handoff405 f = some b →
      ScopeConsistency.run f = none ∧ solve f = some b ∧ (b = true ↔ f ∈ ThreeSAT) :=
  ⟨newAgainst_poly ScopeConsistency.run_poly, fun _ _ hit =>
    ⟨(newAgainst_iff.mp hit).1, (newAgainst_iff.mp hit).2, newAgainst_sound hit⟩⟩

private abbrev SignedFormula := List (List Int)

private def decodeFormula (rows : SignedFormula) : Except String Formula :=
  rows.mapM fun row => do
    if row.length > 3 then throw "expected clauses of width at most three"
    row.mapM fun literal => do
      if literal == 0 then throw "a literal cannot be zero"
      return (literal.natAbs - 1, decide (literal > 0))

private def encodeFormula (formula : Formula) : SignedFormula :=
  formula.map fun row => row.map fun (var, positive) =>
    let id := Int.ofNat (var + 1)
    if positive then id else -id

private def readBatch (path : System.FilePath) : IO (List Formula) := do
  let content ← IO.FS.readFile path
  let parsed : Except String (List SignedFormula) := do
    Lean.fromJson? (← Lean.Json.parse content)
  let rows ← IO.ofExcept parsed
  IO.ofExcept <| rows.zipIdx.mapM fun (formula, index) =>
    (decodeFormula formula).mapError fun message => s!"case {index + 1}: {message}"

private def answerJson (answer : Option Bool) : Lean.Json :=
  match answer with
  | none => .null
  | some value => .bool value

private def report (label : String) (f : Formula) (result : Option Bool × Option Bool) : IO Unit := do
  let status := match result with
    | (some _, _) => "covered"
    | (none, some _) => "newly_covered"
    | (none, none) => "unknown"
  IO.println <| (Lean.Json.mkObj [
    ("case", Lean.toJson label), ("status", Lean.toJson status),
    ("baseline", answerJson result.1), ("answer", answerJson result.2),
    ("clauses", Lean.toJson (encodeFormula f))]).compress

private def runStage (path : System.FilePath) : IO Unit := do
  let formulas ← readBatch path
  let mut count := 0
  for (formula, index) in formulas.zipIdx do
    if let some answer := handoff405 formula then
      IO.println <| (Lean.Json.mkObj [
        ("case", Lean.toJson (index + 1)), ("coreMilestone", Lean.toJson (405 : Nat)),
        ("baseline", .null), ("answer", .bool answer),
        ("clauses", Lean.toJson (encodeFormula formula))]).compress
      count := count + 1
  IO.eprintln s!"Core #405: {count} handoffs from {formulas.length} candidates."

def runCli (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    let gained := inspect SearchFixture.formula
    let prior := inspect FourColumnDisjointExceptions.formula
    unless gained == (none, some true) && prior == (some true, some true) do
      throw (IO.userError "coverage replay failed")
    report "cofactor-gain" SearchFixture.formula gained
    report "existing-coverage" FourColumnDisjointExceptions.formula prior
  | [path] =>
    for (formula, index) in (← readBatch path).zipIdx do
      report (toString (index + 1)) formula (inspect formula)
  | ["--stage", path] => runStage path
  | _ => throw (IO.userError "usage: [--stage] BATCH.json, or no arguments for the replay")
  return 0

end CanonicalResidual.Coverage.SharedCofactorFold.Automatic

def main (args : List String) : IO UInt32 :=
  CanonicalResidual.Coverage.SharedCofactorFold.Automatic.runCli args
