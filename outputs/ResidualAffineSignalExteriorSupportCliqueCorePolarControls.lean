import ResidualAffineSignalExteriorSupportCliqueCorePolarNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.PolarQuotient.Controls

open Cslib Cslib.Logic.PL

set_option maxRecDepth 15000
set_option maxHeartbeats 9500000

private def same : CNF Nat := [[(0,true)],[(0,true)]]
private def opposite : CNF Nat := [[(0,true)],[(0,false)]]

theorem paired_previous_stall (cap : Nat) : Core.solveCNF cap (Encoding.encode cap same) = none ∧
    Core.solveCNF cap (Encoding.encode cap opposite) = none :=
  ⟨Encoding.encode_undecided cap same,Encoding.encode_undecided cap opposite⟩

theorem padded_pair_quotients :
    (Entry.recognize (Encoding.encode 2 same)).bind compile = some same ∧
    (Entry.recognize (Encoding.encode 2 opposite)).bind compile = some opposite := by decide +kernel

theorem padded_pair_answers : solveCNF 2 (Encoding.encode 2 same) = some true ∧
    solveCNF 2 (Encoding.encode 2 opposite) = some false := by
  have first : run (Encoding.encode 2 same) = some true := by decide +kernel
  have second : run (Encoding.encode 2 opposite) = some false := by decide +kernel
  simp [solveCNF,first,second]

theorem reversed_and_free : compile ([[(1,false),(0,false)]],[[0],[1,8]]) = some [[(0,false)]] := by decide +kernel

theorem cross_denial_refuses : compile ([[(0,false),(1,false)],[(0,false),(2,false)]],[[0],[1,2]]) = none := by decide +kernel

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.PolarQuotient.Controls
