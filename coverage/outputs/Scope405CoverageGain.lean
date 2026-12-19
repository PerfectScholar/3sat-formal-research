import ResidualScopeConsistencyNative
import DirectRecognitionNative

/-! Compare the full #405 entry with a conservative cap-zero extension. -/
namespace CanonicalResidual.Coverage.Scope405CoverageGain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticSupport


set_option maxRecDepth 12000
set_option maxHeartbeats 600000

private abbrev O := encOption encBool

def extension (f : CNF Nat) : Option Bool :=
  (ScopeConsistency.run f).orElse (fun _ => DirectRecognition.solve 0 f)

theorem extension_retains {f : CNF Nat} {b : Bool} (hit : ScopeConsistency.run f = some b) :
    extension f = some b := by
  simp only [extension, hit, Option.orElse_some]

theorem extension_sound {f : CNF Nat} {b : Bool} (hit : extension f = some b) :
    b = true ↔ f.Satisfiable := by
  cases earlier : ScopeConsistency.run f with
  | none =>
    exact DirectRecognition.sound (by simpa only [extension, earlier, Option.orElse_none] using hit)
  | some a =>
    exact ScopeConsistency.run_exact (earlier.trans
      (by simpa only [extension, earlier, Option.orElse_some] using hit))

/-- The bound charges #405 itself and the fallback, including graph construction,
recognition, and fixed-cap zero decision, all in the original CNF bit length. -/
theorem extension_poly : ComputableInPolyTime extension encCNF O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    ScopeConsistency.run_poly (DirectRecognition.solve_poly 0)
    ((optionSome encBool).comp (snd encCNF encBool))).of_enc_eq
      (fun f => by cases h : ScopeConsistency.run f <;> simp [extension,h])

/-- Generate one positive clause per row and one negative pair per color
and distinct pair of rows. Option variable names are unique row/slot IDs. -/
def make (rows colors : Nat) : CNF Nat :=
  let opts := List.range colors
  let ids := List.range rows
  let positive := ids.map (fun i => opts.map (fun c => (i*colors+c,true)))
  let negative := ids.flatMap fun i => ids.flatMap fun j =>
    if i < j then opts.map (fun c => [(i*colors+c,false),(j*colors+c,false)]) else []
  negative ++ positive

def candidates : List (Nat × Nat) := [(2,3),(3,3),(4,3)]

def accepts (p : Nat × Nat) : Bool :=
  let f := make p.1 p.2
  (ScopeConsistency.run f).isNone && (DirectRecognition.solve 0 f).isSome

def first := candidates.find? accepts

def witness := make 2 3

theorem witness_formula :
    witness = [[(0,false),(3,false)],[(1,false),(4,false)],[(2,false),(5,false)],
      [(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)]] := by
  decide +kernel

private def model (v : Nat) : Bool := v == 0 || v == 4

private theorem model_valid : witness.eval model = true := by decide +kernel

theorem witness_sat : witness.Satisfiable := ⟨model, model_valid⟩

set_option maxRecDepth 12000 in
theorem no_scope_order :
    ScopeConsistency.checkOrder ((ScopeConsistency.tables witness).map Prod.fst) = false := by
  decide +kernel

theorem first_hit : first = some (2,3) := by decide +native

section
attribute [local irreducible] ScopeConsistency.run DirectRecognition.solve

private theorem witness_check :
    (ScopeConsistency.run witness).isNone = true ∧
    (DirectRecognition.solve 0 witness).isSome = true := by
  have accepted : accepts (2,3) = true := List.find?_some (p := accepts) first_hit
  exact (Bool.and_eq_true _ _).mp accepted

theorem core_declines : ScopeConsistency.run witness = none :=
  Option.isNone_iff_eq_none.mp witness_check.1

private theorem orElse_declines {a b : Option Bool}
    (hit : a.orElse (fun _ => b) = none) : a = none ∧ b = none := by
  cases a <;> simp_all

theorem core_stages_decline :
    ScopeConsistency.attempt witness = none ∧ ScopeInterface.solve witness = none :=
  orElse_declines (a := ScopeConsistency.attempt witness)
    (b := ScopeInterface.solve witness) (by simpa only [ScopeConsistency.run] using core_declines)

theorem cover_answers : DirectRecognition.solve 0 witness = some true := by
  obtain ⟨b, ret⟩ := Option.isSome_iff_exists.mp witness_check.2
  exact ret.trans (congrArg some ((DirectRecognition.sound ret).mpr witness_sat))

theorem extension_answers : extension witness = some true := by
  simp only [extension,core_declines,Option.orElse_none,cover_answers]
end

theorem certified_gain :
    ComputableInPolyTime extension encCNF O ∧
    ∃ f : CNF Nat, ScopeConsistency.run f = none ∧ extension f = some true ∧ f.Satisfiable :=
  ⟨extension_poly, witness, core_declines, extension_answers, witness_sat⟩

end CanonicalResidual.Coverage.Scope405CoverageGain

#print axioms CanonicalResidual.Coverage.Scope405CoverageGain.certified_gain


