import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourRawNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

private def pair : ColourGraph := ([0,1],[(0,1)])
private def path : ColourGraph := ([0,1,2],[(0,1),(1,2)])
private def triangle : ColourGraph := ([0,1,2],[(0,1),(0,2),(1,2)])
private def clique : ColourGraph := ([0,1,2,3],[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])

def probe (g : ColourGraph) :=
  let f := rawColourQuery g
  let q := paritySource f
  let direct := solveDualParity q
  let older := if direct.isNone then solveParityCNF f else none
  (solveSharedParity q,dualParitySurvival q,direct,older)

#eval probe pair
#eval probe path
#eval probe triangle
#eval probe clique

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
