import ThreeGroupsOneException

namespace CanonicalResidual.Coverage.ThreeGroupsOneException.V2

open Cslib.Logic.PL

inductive Column where
  | localCompatibility | anchorCapacity | affine | matching
  deriving DecidableEq

/-- The matching column includes the original one-exception case and
positive answers from the direct Hall solver with deficit cap zero. -/
def InColumn (v : View) : Column → Prop
  | .localCompatibility => ThreeGroupsOneException.InColumn v .localCompatibility
  | .anchorCapacity => ThreeGroupsOneException.InColumn v .anchorCapacity
  | .affine => ThreeGroupsOneException.InColumn v .affine
  | .matching => WholeTableSingle v.source ∨ DirectRecognition.solve 0 v.source = some true

def Covered (v : View) : Prop := ∃ c, InColumn v c

def OriginalCoverageHypothesis : Prop := ∀ f, Domain f → Covered (original f)

def RewriteCoverageHypothesis (version : Version) : Prop :=
  ∀ f, Domain f → Covered (original f) ∨ ∃ v, version.rewrite f v ∧ Covered v

theorem old_covered_included {v : View} (hit : ThreeGroupsOneException.Covered v) :
    Covered v := by
  rcases hit with ⟨c, hit⟩
  cases c with
  | localCompatibility => exact ⟨.localCompatibility, hit⟩
  | anchorCapacity => exact ⟨.anchorCapacity, hit⟩
  | affine => exact ⟨.affine, hit⟩
  | oneException => exact ⟨.matching, Or.inl hit⟩

theorem cap_zero_sound {f : Formula} (hit : DirectRecognition.solve 0 f = some true) :
    f.Satisfiable :=
  (DirectRecognition.sound hit).mp rfl

theorem four_row_in_matching :
    InColumn (original FourColumnDisjointExceptions.formula) .matching := by
  have hit := FourColumnDisjointExceptions.four_row_core_answers
  unfold DirectRecognition.normalizedSolve at hit
  rw [FourColumnDisjointExceptions.normalized_id] at hit
  exact Or.inr hit

theorem four_row_covered : Covered (original FourColumnDisjointExceptions.formula) :=
  ⟨.matching, four_row_in_matching⟩

end CanonicalResidual.Coverage.ThreeGroupsOneException.V2

#print axioms CanonicalResidual.Coverage.ThreeGroupsOneException.V2.four_row_covered
