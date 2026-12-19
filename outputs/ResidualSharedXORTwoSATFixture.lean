import ResidualAffineHornSwitches
import ResidualSharedXORTwoSATBarrier
import ResidualSharedXORFactorsFixture

namespace CanonicalResidual.PhaseJoin.SharedXORFactors.Binary.Fixture

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)

private def parity : Equations := [⟨[0,1,2],false⟩]

def hiddenParity : State := ((parity,[]),SharedXORFactors.Fixture.stalled.2)

theorem projection_is_needed : AffineWidthTwo.replace parity = none ∧ forget (prepare hiddenParity) = [2] ∧
    Propagation.solve hiddenParity = none ∧ solve hiddenParity = some false := by decide +kernel

private def readEveryName : State :=
  ((parity,[[(0,true),(0,false)],[(1,true),(1,false)],[(2,true),(2,false)]]),[])

theorem full_boundary_refuses : forget (prepare readEveryName) = [] ∧ solve readEveryName = none := by decide +kernel

private def trimmedSource : State := ((⟨[3],false⟩ :: parity,[[(3,true),(0,true),(1,false)]]),hiddenParity.2)

theorem trims_ordinary_clause : (prepare trimmedSource).1.2 = [[(0,true),(1,false)]] ∧
    solve trimmedSource = some false := by decide +kernel

private def dropsAnAlternative : State := (([⟨[0],true⟩],[]),
  [([(0,false),(5,true)],[(1,true),(2,true)],[(3,true),(4,true)])])

theorem only_feasible_choices_remain : (prepare dropsAnAlternative).2 =
    [[[(1,true),(2,true)],[(3,true),(4,true)]]] ∧ solve dropsAnAlternative = some true := by decide +kernel

private def source : CNF Nat :=
  [[(0,true),(1,true)],[(0,false),(1,true)],[(0,true),(1,false)],[(0,false),(1,false)]]

private def mixed := AffinePropagationBarrier.encode source

theorem on_selector_encoding : solveQuery mixed = some false := by decide +kernel

private def raw : Cofactor.HornBlock.Query :=
  (AffinePropagationBarrier.asCNF mixed,XORSAT.labels mixed.1 ++ mixed.2.distinctVars)

set_option maxHeartbeats 4000000 in
theorem raw_uses_binary_branch : solveQuery
    (Cofactor.AffineHorn.conditionInput (Cofactor.AffineHorn.extract raw,[])) = some false := by decide +kernel

theorem raw_refutes : Cofactor.AffineHorn.evaluateCNFSwitches (raw,[]) = some false := by
  simp [Cofactor.AffineHorn.evaluateCNFSwitches,Cofactor.AffineHorn.evaluateSwitches,
    Cofactor.AffineHorn.solveWithSwitches,raw_uses_binary_branch]

end CanonicalResidual.PhaseJoin.SharedXORFactors.Binary.Fixture

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Binary.Fixture.projection_is_needed
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Binary.Fixture.full_boundary_refuses
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Binary.Fixture.only_feasible_choices_remain
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Binary.Fixture.raw_refutes
