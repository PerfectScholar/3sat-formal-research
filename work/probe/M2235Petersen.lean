import ResidualNAEQuadraticCliqueCubicClosure
open CanonicalResidual.NAE.QuadraticStar
open CanonicalResidual.NAE.QuadraticStar.Batch
open CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover
def dataRows : List Coupling :=
  ([((0,1),2),((1,2),2),((2,3),2),((3,4),2),((0,4),2),((5,7),2),((7,9),2),((6,9),2),
    ((6,8),2),((5,8),2),((0,5),2),((1,6),2),((2,7),2),((3,8),2),((4,9),2)])
def main : IO Unit := do
  let e : Energy := (-18,dataRows)
  let one := Cubic.next e
  IO.println (repr (one.map fun r => (r.2.length,(liveNames r.2).length)))
  (← IO.getStdout).flush
  let out := Cubic.Closure.close 30 e
  IO.println (repr (out.1,out.2.length,(liveNames out.2).length))
  (← IO.getStdout).flush
  IO.println (repr (Cubic.Closure.run 30 e,Cubic.Closure.run 30 (-19,dataRows)))