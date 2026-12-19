import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotientNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotientRows

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Fixture

open Cslib.Logic.PL
open CommonQuotient (rows)
open SignedSharing (Triple)

set_option maxHeartbeats 850000
set_option maxRecDepth 4096

def frame : CNF Nat := rows 0 1 true ++ rows 0 2 true

def rejected : State := (frame,[(0,1,2)])

def accepted : State := (frame,[(1,0,2)])

def oneOpposition : State := (rows 0 1 true,[(0,1,2)])

def independent : State := ([],[(0,1,2)])

theorem same_support :
    rejected.1 = accepted.1 ∧
      (Pivot.names rejected.2).toFinset = (Pivot.names accepted.2).toFinset := by decide +kernel

theorem opposite_polarities :
    substitution rejected 0 = (0,false) ∧ substitution rejected 1 = (0,true) ∧
      substitution rejected 2 = (0,true) := by decide +kernel

theorem equal_only_misses_rejected :
    MixedRegion.answer (EqualQuotient.reduce rejected) = none := by decide +kernel

theorem rejected_contracts : reduce rejected = [[(0,false)],[(0,true)]] := by decide +kernel

theorem accepted_contracts : reduce accepted = [] := by decide +kernel

theorem opposite_decisions :
    decide rejected = some false ∧ decide accepted = some true := by decide +kernel

theorem opposition_leaves_equality :
    reduce oneOpposition = rows 0 2 false ∧ decide oneOpposition = some true := by decide +kernel

theorem independent_retains_arity : decide independent = none := by decide +kernel

def ignoreRowSigns (s : State) : CNF Nat :=
  contract (buildPlan s) s.1 ++
    (s.2.map (Pivot.rename (fun x => (substitution s x).1))).flatMap Anchors.rowCNF

theorem ignoring_signs_loses_answer : (ignoreRowSigns rejected).Satisfiable ∧ ¬ Sat rejected := by
  have width : Width rejected := by change ∀ c ∈ frame,c.length ≤ 2; decide +kernel
  refine ⟨⟨fun _ => false,by decide +kernel⟩,?_⟩
  intro live
  have no := (decide_sound width opposite_decisions.1).mpr live
  contradiction

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Fixture
