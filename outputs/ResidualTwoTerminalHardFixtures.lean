import ResidualTwoTerminalHardRegion

/-! The full regions have three easy phases, with two possible exact summaries. -/
namespace CanonicalResidual.TwoTerminalHardPhase

open Cslib.Logic.PL

private def satInput : CNF Nat := [[(0,true),(1,false),(2,true)]]
private def unsatInput : CNF Nat := [[(0,true),(1,true)],[(0,true),(1,false)],[(0,false)]]

#guard (interior satInput).toFinset = ({2,4,6,8,12} : Finset Nat)
#guard (interior unsatInput).toFinset = ({2,4,5,6,8} : Finset Nat)
#guard TwoTerminal.valid 6 (build satInput) (terminals,interior satInput)
#guard TwoTerminal.valid 6 (build unsatInput) (terminals,interior unsatInput)
#guard TwoTerminal.summary 6 (build satInput) terminals (interior satInput) = []
#guard TwoTerminal.summary 6 (build unsatInput) terminals (interior unsatInput) = [[(0,true),(1,true)]]
#guard !(TwoTerminal.valid 2 (build unsatInput) (terminals,interior unsatInput))

end CanonicalResidual.TwoTerminalHardPhase
