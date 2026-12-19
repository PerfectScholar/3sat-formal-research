import FourColumnClassificationV2
import CoveragePortfolio
import ResidualChoiceAffinePairSaturationNative
import ResidualChoiceAffinePairBinaryReplay

namespace CanonicalResidual.Coverage.CoverageBoxV2

open CanonicalResidual.ProjectionWidth
open ThreeGroupsOneException (Formula Domain KnownRewrite original)

/-- The cap is fixed before choosing a witness. This version includes the
previously certified cap-15 control as well as all smaller caps. -/
def auditCap : Nat := 15

def CoreAnswered (maxCap : Nat) (f : Formula) : Prop :=
  (∃ cap : Nat, cap ≤ maxCap ∧ ∃ b : Bool, CoveragePortfolio.run cap f = some b) ∨
    AffinePairSaturation.rejectBeforeCover f = true ∨
    AffinePairSaturation.BinaryReplay.rejectAfterTwo f = true

/-- Known for this snapshot means direct V2 coverage, V2 coverage after a
registered single rewrite, or an answer through a specified core route. -/
def Inside (maxCap : Nat) (f : Formula) : Prop :=
  ThreeGroupsOneException.V2.Covered (original f) ∨
    (∃ v, KnownRewrite f v ∧ ThreeGroupsOneException.V2.Covered v) ∨
    CoreAnswered maxCap f

/-- A witness must be in the input domain and escape every route in this box. -/
def Outside (maxCap : Nat) (f : Formula) : Prop :=
  Domain f ∧ ¬ Inside maxCap f

def CoverageHypothesis (maxCap : Nat) : Prop :=
  ∀ f, Domain f → Inside maxCap f

theorem outside_refutes {maxCap : Nat} {f : Formula} (outside : Outside maxCap f) :
    ¬ CoverageHypothesis maxCap := fun cover => outside.2 (cover f outside.1)

theorem four_row_inside (maxCap : Nat) : Inside maxCap FourColumnDisjointExceptions.formula :=
  Or.inl ThreeGroupsOneException.V2.four_row_covered

theorem k33_inside : Inside auditCap K33.formula :=
  Or.inr (Or.inr (Or.inl ⟨3, by decide, true, CoveragePortfolio.k33_uses_biclique⟩))

end CanonicalResidual.Coverage.CoverageBoxV2
