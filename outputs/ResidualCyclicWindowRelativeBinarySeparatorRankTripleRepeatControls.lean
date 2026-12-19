import ResidualCyclicWindowRelativeBinarySeparatorRankTripleRepeat
import ResidualCyclicWindowRelativeBinarySeparatorRankTripleSubbatchControls
import ResidualCyclicWindowRelativeBinarySeparatorRankTripleEvidenceControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleRepeat.Control

open Cslib.Logic.PL
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxRecDepth 27000
set_option maxHeartbeats 12500000

def shifted (n : Nat) (s : State) : State :=
  (s.1.map fun e => ⟨e.vars.map (·+n),e.rhs⟩,
    s.2.map fun r => r.map fun l => (l.1+n,l.2))

def two : State :=
  let left := TripleSubbatch.Control.fixture true
  let right := shifted 12 left
  (left.1 ++ right.1,left.2 ++ right.2)

theorem two_satisfiable : Satisfiable two := by
  let a (v : Nat) := ([0,1,2,8,12,13,14,20] : List Nat).contains v
  refine ⟨a,?_,?_⟩
  · simp [two,shifted,TripleSubbatch.Control.fixture,TripleSubbatch.Control.arm,
      AffineSystem.Holds,AffineEquation.Holds,a]
    decide +kernel
  · decide +kernel

#eval let t := JointSaturation.run 2 two
  let once := around 2 (t,(0,1,2))
  let twice := once.bind fun u => around 2 (u,(12,13,14))
  ((candidates two).length,(candidates t).length,
    once.map fun u => ((candidates u).length,JointSaturation.solveFixed 2 u),
    twice.map fun u => ((candidates u).length,JointSaturation.solveFixed 2 u))

#eval let s := TripleEvidence.Control.exampleState true
  let t := run 0 s
  ((candidates s).length,(candidates t).length,(next 0 s t).isNone,
    ComponentRank.solveParts 0 t (AffineFrameConsequences.hull t.2))

#print axioms two_satisfiable

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleRepeat.Control
