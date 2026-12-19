import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorProgressionParity

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Progression.Controls

open Direction (TallyRow TallyState)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
open Iteration (Feasible)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def clauseRow : TallyRow := ([(0,1),(1,1),(2,1)],[-1,1,3])
def gapRow : TallyRow := ([(0,1),(1,1),(2,1)],[-3,-1,3])
def clauseBank : TallyState := ([],[clauseRow])
def pinConflict : TallyState := ([⟨[0],true⟩,⟨[0],false⟩],[])
def evenImpossible : TallyState := ([⟨[],true⟩],[])
def parityExample : Eqn := ⟨[0,1,2,3,4,5,6,7,8],true⟩

theorem clause_recognized : Factor.recognize clauseRow.2=none ∧ recognize clauseRow.2=some (-1,[2,2]) := by decide +kernel

theorem clause_shape : ((rowVectors 0 clauseRow).map List.length).sum=11 ∧
    ((row 0 clauseRow).map List.length).sum=6 := by decide +kernel

theorem clause_live : Feasible (compiled clauseBank) := by
  apply (compiled_exact clauseBank).mpr
  refine ⟨fun _=>true,?_,?_⟩
  · intro e em
    exact False.elim (List.not_mem_nil em)
  · intro r rm
    obtain rfl := List.mem_singleton.mp rm
    change (3 : Int)∈[-1,1,3]
    decide

theorem nonprogression_fallback : recognize gapRow.2=none ∧ row 0 gapRow=Factor.compactRow 0 gapRow := by decide +kernel

theorem five_values : recognize [-10,-5,0,5,10]=some (-10,[10,5,5]) := by decide +kernel

theorem binary_stride : recognize [1000000000000,0,-1000000000000,0]=some (-1000000000000,[1000000000000,1000000000000]) := by decide +kernel

theorem direct_parity_shape : parityCode parityExample=(-7,[8,4,4]) ∧
    ((directParity 0 parityExample).map List.length).sum=13 ∧
    ((rowVectors 0 (parityRow parityExample)).map List.length).sum=21 := by decide +kernel

theorem conflict_decides : Progression.decide 0 pinConflict=some false := by decide +kernel

theorem impossible_decides : Progression.decide 0 evenImpossible=some false := by decide +kernel

#print axioms clause_recognized
#print axioms clause_shape
#print axioms clause_live
#print axioms nonprogression_fallback
#print axioms five_values
#print axioms binary_stride
#print axioms direct_parity_shape
#print axioms conflict_decides
#print axioms impossible_decides

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Progression.Controls

