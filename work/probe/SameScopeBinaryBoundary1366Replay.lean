import ResidualSameScopeBinaryBoundaryControls

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.Boundary

#eval [splitCycle,NAE.fano,Leaf.almostFano].map fun f =>
  let start := tables f
  let core := reduce start
  (start.map (fun t => t.1.length),core.map (fun t => t.1.length),Leaf.run f,run f)

#eval (summary opposite tied,solveClosed (Leaf.strip (tied :: opposite) tied),
  solveClosed (reduce (tied :: opposite)))

#eval runRecovered (PairEraseSemantic.guarded splitCycle)

end CanonicalResidual.SameScopeTrim.BinaryClosure.Boundary

