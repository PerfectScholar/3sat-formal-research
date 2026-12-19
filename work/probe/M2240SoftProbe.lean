import ResidualNAEQuadraticCliqueDensePairsPortFixed

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftProbe

def soft (e : Energy) (magnitudeFactor : Int := 9) : Energy :=
  let e := Budget.normalize e
  let ns := owners e.2
  let k := magnitude e.2
  let m := magnitudeFactor*k
  Budget.normalize (e.1-m*(ns.length : Int),
    e.2.map sourceRow ++ ns.map (lockRow m) ++ neutralRows k ns)

def trial (target : Int) : Energy := (target,[((1,2),3),((1,3),-2),((2,3),1)])

#eval let e := soft (trial (-6)); ((liveNames e.2).length,e.2.length,e.1-Budget.floor e.2,(Budget.pins e).length)
#eval let e := soft (trial (-7)); ((liveNames e.2).length,e.2.length,e.1-Budget.floor e.2,(Budget.pins e).length)
#eval let e := soft (-1,[]); ((liveNames e.2).length,e.2.length,e.1-Budget.floor e.2,(Budget.pins e).length)

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftProbe
