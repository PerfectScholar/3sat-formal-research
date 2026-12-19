import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open Iteration (Feasible)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def gap : TallyRow := ([(0,1),(1,1),(2,1)],[-3,-1,3])
def gapBank : TallyState := ([],[gap])
def affineYes : TallyState := ([⟨[0],true⟩],[])
def affineNo : TallyState := ([⟨[0],false⟩],[([(0,1)],[1])])
def repeatedNo : TallyState := ([⟨[0,0],true⟩],[])
def emptyBank : TallyState := ([],[([(0,1)],[])])

theorem gap_centered_not_tight : Centered.tight (Centered.profile 3 gap)=false := by decide +kernel

theorem gap_vector_shape : (vectors gapBank).length=2 ∧ ((vectors gapBank).map List.length).sum=11 := by decide +kernel

theorem gap_energy_live : Feasible (compiled gapBank) := by
  apply (compiled_exact gapBank).mpr
  refine ⟨fun _=>false,?_,?_⟩
  · intro e em
    exact False.elim (List.not_mem_nil em)
  · intro r rm
    obtain rfl := List.mem_singleton.mp rm
    change (-3 : Int) ∈ [-3,-1,3]
    decide

theorem affine_energy_live : Feasible (compiled affineYes) := by
  apply (compiled_exact affineYes).mpr
  refine ⟨fun _=>true,?_,?_⟩
  · intro e em
    obtain rfl := List.mem_singleton.mp em
    rfl
  · intro r rm
    exact False.elim (List.not_mem_nil rm)

theorem affine_energy_dead : ¬Feasible (compiled affineNo) := by
  intro live
  obtain ⟨a,fit⟩ := (compiled_exact affineNo).mp live
  have pin := fit.1 (⟨[0],false⟩ : Eqn) List.mem_cons_self
  have row := fit.2 ([(0,1)],[1]) List.mem_cons_self
  cases h : a 0 <;> simp [AffineEquation.Holds,Direction.Holds,Gram.read,Gram.entryValue,Gram.spinVal,h] at pin row

theorem repeated_energy_dead : ¬Feasible (compiled repeatedNo) := by
  intro live
  obtain ⟨a,fit⟩ := (compiled_exact repeatedNo).mp live
  have pin := fit.1 (⟨[0,0],true⟩ : Eqn) List.mem_cons_self
  cases h : a 0 <;> simp [AffineEquation.Holds,h] at pin; revert pin; decide

theorem empty_decides : decideExact 0 emptyBank=some false := by decide +kernel

#print axioms gap_centered_not_tight
#print axioms gap_vector_shape
#print axioms gap_energy_live
#print axioms affine_energy_live
#print axioms affine_energy_dead
#print axioms repeated_energy_dead
#print axioms empty_decides

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Controls



