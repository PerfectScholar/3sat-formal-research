import ResidualParityDiscovery
import ResidualDenseSwitchRecovery

namespace CanonicalResidual.ParityReach

open Cslib.Logic.PL

private def source : CNF Nat := [[(200,true),(201,false),(202,true)]]

private def demo : CNF Nat :=
  [[(10,true),(40,false)],[(40,false),(70,true)],[(70,true),(90,false)],
   [(10,false),(40,false),(200,false)],[(40,true),(70,true),(201,true)],
   [(70,false),(90,false),(202,false)],[(90,true),(10,true),(200,true)]] ++ source

private def path : Problem := (evidence demo ++ [(300,400,true)],[(10,true)])

private def odd : CNF Nat :=
  [[(500,true),(600,true)],[(600,true),(700,true)],[(700,true),(500,false)]]

#guard (evidence demo).length = 3
#guard !(List.contains (grow path path.2) (90,false))
#guard (anchored path).contains (90,false)
#guard !((anchored path).contains (300,true) || (anchored path).contains (300,false))
#guard !conflict (anchored path)
#guard selfConflict (evidence odd,[])
#guard odd.eval (fun _ => true)
#guard discover odd = none
#guard DenseRecovery.locate demo = none && DenseSwitchRecovery.run demo = none
#guard UniformAutarky.step demo false = demo && UniformAutarky.step demo true = demo
#guard discover demo = some source
#guard prepare demo = []

end CanonicalResidual.ParityReach
