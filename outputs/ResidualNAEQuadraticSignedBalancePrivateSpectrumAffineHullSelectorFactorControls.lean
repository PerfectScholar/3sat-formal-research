import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorFactorEnergy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Factor.Controls

open Direction (TallyRow TallyState)
open Iteration (Feasible)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def factorRow : TallyRow := ([(0,1),(1,1),(2,1),(3,1),(4,1),(5,1)],[-6,-2,0,4])
def gapRow : TallyRow := ([(0,1),(1,1),(2,1)],[-3,-1,3])
def singleton : TallyState := ([],[([(0,1)],[1])])
def factorBank : TallyState := ([],[factorRow])
def conflict : TallyState := ([],[([(0,1)],[1]), ([(0,1)],[-1])])

theorem factor_detected : recognize factorRow.2=some (-6,[6,4]) := by decide +kernel

theorem factor_shape :
    ((rowVectors 0 factorRow).map List.length).sum=16 ∧
    ((compactRow 0 factorRow).map List.length).sum=9 := by decide +kernel

theorem factor_live : Feasible (compactEnergy factorBank) := by
  apply (compact_energy_exact factorBank).mpr
  refine ⟨fun _=>false,?_,?_⟩
  · intro e em
    exact False.elim (List.not_mem_nil em)
  · intro r rm
    obtain rfl := List.mem_singleton.mp rm
    change (-6 : Int)∈[-6,-2,0,4]
    decide

theorem gap_fallback : recognize gapRow.2=none ∧ compactRow 0 gapRow=rowVectors 0 gapRow := by decide +kernel

theorem unordered_duplicate : recognize [10,0,4,6,4]=some (0,[6,4]) := by decide +kernel

theorem full_cube : recognize [0,1,2,3,4,5,6,7]=some (0,[4,2,1]) := by decide +kernel

theorem binary_scale : recognize [-1000000000000,-999999999997,4,7]=some (-1000000000000,[1000000000004,3]) := by decide +kernel

theorem singleton_decides : decideCompact 0 singleton=some true := by decide +kernel

theorem conflict_decides : decideCompact 0 conflict=some false := by decide +kernel

#print axioms factor_detected
#print axioms factor_shape
#print axioms factor_live
#print axioms gap_fallback
#print axioms unordered_duplicate
#print axioms full_cube
#print axioms binary_scale
#print axioms singleton_decides
#print axioms conflict_decides

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Factor.Controls

