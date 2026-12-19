import ResidualAffineCoverTwoCutsNative
import ResidualAffineCoverTwoCutsRaw

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineCoverLeaf (Query)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (shift_poly)

set_option maxRecDepth 14600
set_option maxHeartbeats 1250000
attribute [local irreducible] ComputableInPolyTime

private abbrev Q := encPair encSystem (encList encSystem)
private abbrev O := encOption encBool

theorem fallback_poly : ComputableInPolyTime fallback Q O := by
  let code := optionElimWithInput (body := fun (_ : Query) b => some b) finish_poly scan_poly
    ((optionSome encBool).comp (snd Q encBool))
  exact code.of_enc_eq (fun q => by cases verdict : AffineCoverPairClosure.finish q <;> simp [fallback,verdict])

theorem run_poly : ComputableInPolyTime run Q O :=
  fallback_poly.comp AffineCoverGrouped.Saturation.close_poly

theorem runCNF_poly : ComputableInPolyTime runCNF encCNF O :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite
    (run_poly.comp (AffineCoverGuard.Restriction.ScopePair.Shared.compile_poly.comp shift_poly)) (const none)

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts

