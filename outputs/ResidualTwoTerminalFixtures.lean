import ResidualTwoTerminalEntry

/-! Exact projection of a Fano plane with one edge removed, then two copies in series. -/
namespace CanonicalResidual.TwoTerminal.Fixtures

open Cslib.Logic.PL

def link (x y base : Nat) : CNF Nat :=
  let z := base
  let a := base+1
  let b := base+2
  let c := base+3
  let d := base+4
  [[x,a,b],[x,c,d],[y,a,c],[y,b,d],[z,a,d],[z,b,c]].flatMap
    fun names => [names.map (·,true),names.map (·,false)]

def firstLink : CNF Nat := link 1 2 4
def inside : Names := [4,5,6,7,8]

set_option maxRecDepth 12000 in
theorem link_summary :
    summary 5 firstLink (1,2) inside = [[(1,true),(2,false)],[(1,false),(2,true)]] := by decide

theorem link_allowed : Allowed firstLink 5 (1,2) inside :=
  (valid_iff 5 firstLink ((1,2),inside)).mp (by decide)

def chain (last : Bool) : CNF Nat :=
  [[(1,true)],[(3,last)]] ++ firstLink ++ link 2 3 9

#eval (chain false).length
#eval (run 5 (chain false)).length
#eval (run 5 (chain false)).all fun r => decide (r.length ≤ 2)
#eval tryBinary 5 (chain false)
#eval tryBinary 5 (chain true)
#eval tryBinary 5 ([[ (1,true),(2,true),(3,true),(4,true) ]] : CNF Nat)
#eval tryBinary 0 (chain true)

end CanonicalResidual.TwoTerminal.Fixtures

#print axioms CanonicalResidual.TwoTerminal.Fixtures.link_summary
