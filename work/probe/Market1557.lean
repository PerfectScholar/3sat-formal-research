import ResidualTwoNameComponentQuotient

namespace CanonicalResidual.PinSummary.ExteriorScope.TwoNameComponentQuotient.Market

open Cslib.Logic.PL

set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def market : CNF Nat :=
  [[(1,true),(3,false),(4,false)],
   [(2,true),(3,false),(5,false)],
   [(3,true),(4,true),(5,true)],
   [(3,false),(4,false),(5,false)],
   [(1,false),(2,false),(3,true)],
   [(1,true),(2,true),(4,true)],
   [(1,true),(6,false),(7,false)],
   [(2,true),(6,false),(8,false)],
   [(6,true),(7,true),(8,true)],
   [(6,false),(7,false),(8,false)],
   [(1,false),(2,false),(6,true)],
   [(1,true),(2,true),(7,true)]]

def fansOnly (v : Nat) : Bool := v == 4 || v == 7

def selected (f : CNF Nat) : Option (Names × Nat × Nat) :=
  (locate (budget f) f).map fun p =>
    (p.1,(GuardComponents.splitComponents (GuardComponents.splitRows (f,p.1))).length,
      p.2.length)

#eval (solve market, selected market, market.eval fansOnly)

theorem market_verdict : solve market = some true := by decide +kernel

theorem market_arrangement : market.eval fansOnly = true := by decide +kernel

theorem market_cut : selected market = some ([1,2],2,1) := by decide +kernel

#print axioms market_verdict
#print axioms market_cut
#print axioms market_arrangement

end CanonicalResidual.PinSummary.ExteriorScope.TwoNameComponentQuotient.Market
