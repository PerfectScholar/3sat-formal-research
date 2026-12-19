import ResidualScopeGuardAnchorPolarity
import ResidualScopeGuardAnchorChainExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorPolarity.Examples

open Cslib.Logic.PL
open GuardAnchorChain.Examples (motifs)

def pool : List Nat := [1,3]

def coupled (last : Bool) : CNF Nat :=
  GuardAnchorChain.network [[(1,false),(3,false)],[(4,false)],[(5,last)]] motifs

theorem mixed_polarities_decide :
    GuardAnchorOrder.solve (coupled true,signed pool (fun _ => true)) = none ∧
      orient (GuardFactor.frame (coupled true),pool) = [(1,true),(3,false)] ∧
      solve (coupled true,pool) = some true ∧ solve (coupled false,pool) = some false := by
  decide +kernel

theorem forced_name_skipped :
    reference ([(9,true)] :: GuardFactor.frame (coupled true),9::pool) = some 1 ∧
      solve ([(9,true)] :: coupled true,9::pool) = some true := by
  decide +kernel

def odd : CNF Nat := [[(0,false),(1,false)],[(1,false),(2,false)],[(2,false),(0,false)]]

theorem every_pair_orients :
    solve (odd,[0,1]) = some true ∧ solve (odd,[1,2]) = some true ∧ solve (odd,[0,2]) = some true := by
  decide +kernel

theorem triangle_has_no_orientation : ¬ Orientable (odd,[0,1,2]) := by
  intro possible
  have missed : solve (odd,[0,1,2]) = none := by decide +kernel
  have frame : GuardFactor.frame odd = odd := by decide +kernel
  have accepted := (solve_ready (odd,[0,1,2])).mpr ⟨by decide,by simpa only [frame] using possible⟩
  simp [missed] at accepted

def whole : CNF Nat :=
  [[(0,false),(1,false)],[(1,true),(2,true)],[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

theorem all_names_from_raw_formula : solveAll whole = some true := by decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorPolarity.Examples
