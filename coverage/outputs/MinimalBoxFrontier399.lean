import MinimalBoxBridge
import ResidualChoiceBipartiteNative

namespace CanonicalResidual.Coverage.MinimalBoxFrontier399

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth
open EffectiveHandoff (C O)
open MinimalBoxBridge
open ThreeGroupsOneException (Formula Domain)

def bipartiteAnswer (f : Formula) : Option Bool :=
  (ChoiceBipartite.solve f).map (fun _ => true)

theorem bipartiteAnswer_poly : ComputableInPolyTime bipartiteAnswer C O := by
  apply (optionElimWithInput (body := fun (_ : Formula) (_ : List Nat) => some true)
    ChoiceBipartite.solve_poly (const (encOut := O) none) (const (some true))).of_enc_eq
  intro f
  cases hit : ChoiceBipartite.solve f <;> simp [bipartiteAnswer, hit]

theorem bipartiteAnswer_sound {f : Formula} {b : Bool} (hit : bipartiteAnswer f = some b) :
    b = true ↔ f.Satisfiable := by
  cases report : ChoiceBipartite.solve f with
  | none => simp [bipartiteAnswer, report] at hit
  | some labels =>
    have answer : b = true := by simpa [bipartiteAnswer, report] using hit.symm
    exact iff_of_true answer ⟨fun v => labels.contains v, ChoiceBipartite.solve_model report⟩

def withBipartite (box : Procedure) : Procedure :=
  addMethod box bipartiteAnswer bipartiteAnswer_poly (fun _ hit => bipartiteAnswer_sound hit)

/-- The classified frontier after adding the actual #399 method to the old box. -/
def Known (f : Formula) : Prop :=
  CoverageBoxV2.Inside CoverageBoxV2.auditCap f ∨
    ∃ labels, ChoiceBipartite.solve f = some labels

theorem missing_iff {f : Formula} :
    Missing Known f ↔ CoverageBoxV2.Outside CoverageBoxV2.auditCap f ∧
      ChoiceBipartite.solve f = none := by
  constructor
  · intro missing
    refine ⟨⟨missing.1, fun inside => missing.2 (Or.inl inside)⟩, ?_⟩
    cases report : ChoiceBipartite.solve f with
    | none => rfl
    | some labels => exact (missing.2 (Or.inr ⟨labels, report⟩)).elim
  · rintro ⟨outside, report⟩
    refine ⟨outside.1, ?_⟩
    rintro (inside | ⟨labels, hit⟩)
    · exact outside.2 inside
    · rw [report] at hit
      cases hit

theorem missing_on_unsat {f : Formula} (unsat : ¬ f.Satisfiable) :
    Missing Known f ↔ CoverageBoxV2.Outside CoverageBoxV2.auditCap f := by
  constructor
  · exact fun miss => (missing_iff.mp miss).1
  · intro outside
    apply missing_iff.mpr
    refine ⟨outside, ?_⟩
    cases report : ChoiceBipartite.solve f with
    | none => rfl
    | some labels =>
      exact (unsat ⟨fun v => labels.contains v, ChoiceBipartite.solve_model report⟩).elim

end CanonicalResidual.Coverage.MinimalBoxFrontier399
