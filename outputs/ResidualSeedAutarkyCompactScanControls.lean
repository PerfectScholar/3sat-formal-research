import ResidualSeedAutarkyCompactScan

namespace CanonicalResidual.SeedAutarky.Compact.Controls

open Cslib.Logic.PL

set_option maxRecDepth 42000
set_option maxHeartbeats 18000000

/-- The first two clauses rule out selecting the shared variable negatively.
The remaining obligations can then share the resulting binary consequences. -/
def repairable : CNF Nat :=
  [[(0,true),(3,false)],[(0,true),(3,true)],
    [(0,false),(1,true),(2,true)],[(0,false),(3,true),(2,false)],
    [(0,false),(1,false),(2,true)]]

theorem repairable_scan : scan repairable = some repairable.distinctVars := by
  decide +kernel

def unresolved : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

theorem unresolved_declines :
    scan unresolved = none ∧ step unresolved = unresolved ∧
      unresolved.eval (fun v => v == 0) = true := by
  decide +kernel

#print axioms repairable_scan
#print axioms unresolved_declines

end CanonicalResidual.SeedAutarky.Compact.Controls
