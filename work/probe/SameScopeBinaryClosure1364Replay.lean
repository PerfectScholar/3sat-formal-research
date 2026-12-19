import ResidualSameScopeBinaryClosureControls

namespace CanonicalResidual.SameScopeTrim.BinaryClosure

#eval [relay,shutRelay].map fun f =>
  let initial := tables f
  let afterOne := step initial
  let afterTwo := step afterOne
  ([tally initial,tally afterOne,tally afterTwo],solveClosed initial,solveClosed afterTwo)

#eval [PairEraseSemantic.emptyCube,SinglePivotSemantic.missing].map fun f =>
  (f.length,runRecovered (PairEraseSemantic.guarded f))

#eval [NAE.fano,NAE.fano.drop 2].map fun f =>
  let state := tables f
  (f.length,tally state,step state == state,
    Cslib.Complexity.TwoSAT.solve (scaffold state),solveClosed state)

end CanonicalResidual.SameScopeTrim.BinaryClosure

