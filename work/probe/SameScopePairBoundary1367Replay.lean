import ResidualSameScopePairBoundaryControls

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary

#eval [false,true].map fun b =>
  let f := xorCycle b
  let input := tables f
  let once := advance input
  let output := reduce input
  (input.length,once.length,output.length,output.map (fun t => t.1.length),Boundary.run f,run f)

#eval [false,true].map fun b => runRecovered (PairEraseSemantic.guarded (xorCycle b))

#eval [NAE.fano,Leaf.almostFano].map fun f =>
  ((tables f).length,(reduce (tables f)).length,run f)

#eval
  let parts := tables wideFormula
  let p := (parts[0]!,parts[1]!)
  let ts := parts ++ externalTables
  (privateOverlap (rest ts p) p,boundary (rest ts p) p,eligible ts p)

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary

