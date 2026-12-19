import ResidualUnatePhaseWidthSummary
import ResidualLiteralSelectorRun

namespace CanonicalResidual.ProjectionWidth.Unate

open Cslib.Logic.PL

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

def collective : CNF Nat :=
  [[(5,true),(0,false),(3,true)],[(5,true),(1,false),(4,true)],
   [(5,false),(0,true),(4,true)],[(5,false),(1,true),(2,false)],[(5,false),(2,false),(3,true)]]

def collectiveOutput : CNF Nat :=
  [[(0,false),(2,false),(3,true)],[(1,false),(0,true),(4,true)]]

def wideRow : Clause Nat := [(1,false),(4,true),(2,false),(3,true)]

theorem collective_previous :
    LiteralSelector.pickSelector (collective,5) = none ∧
    PhaseSubclause.accepts (collective,5) = false ∧ wideRow ∈ WidthThreeProjection.candidate (collective,5) := by
  decide +kernel

theorem collective_recognized :
    recognize (localPhases (collective,5)) = some true ∧
    projectAt (collective,5) = some collectiveOutput := by
  decide +kernel

theorem collective_refutation :
    Probe.scan 0 (AffineCertificate.assumptions wideRow ++ collectiveOutput) = true := by
  decide +kernel

private def separated : Phases := ([[(0,true),(1,true)]], [[(2,false),(3,false)]])

theorem separated_refused :
    recognize separated = some false ∧ summarize separated = none ∧ ¬ WidthThree separated := by
  have no : recognize separated = some false := by decide +kernel
  refine ⟨no, by decide +kernel, ?_⟩
  exact fun h => Bool.false_ne_true ((recognize_exact no).mpr h)

end CanonicalResidual.ProjectionWidth.Unate

#print axioms CanonicalResidual.ProjectionWidth.Unate.collective_previous
#print axioms CanonicalResidual.ProjectionWidth.Unate.collective_recognized
#print axioms CanonicalResidual.ProjectionWidth.Unate.collective_refutation
#print axioms CanonicalResidual.ProjectionWidth.Unate.separated_refused
