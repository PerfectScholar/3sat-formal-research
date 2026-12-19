import ResidualNAEQuadraticCliqueDensePairsSoftLock
import ResidualNAEQuadraticCliqueDensePairsNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 6900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy

theorem raw_poly : ComputableInPolyTime (fun e : Energy => rawAt (strength e.2) e) E E := by
  let es := snd I Ws
  let ns := DensePairs.owners_poly.comp es
  let k := DensePairs.magnitude_poly.comp es
  have m : ComputableInPolyTime (fun e : Energy => strength e.2) E I :=
    intBin_mul' (const 9) k
  let t := intBin_sub' (fst I Ws) (intBin_mul' m (intBin_natCast.comp ((length_list_binary N).comp ns)))
  have locks := mapWithInput (f := fun (e : Energy) v => lockRow (strength e.2) v)
    ns (DensePairs.lock_row_poly.comp ((m.comp (fst E N)).prod (snd E N)))
  let stock := (map DensePairs.source_row_poly).comp es
  let extra := DensePairs.neutral_rows_poly.comp (k.prod ns)
  exact t.prod (listAppend' (listAppend' stock locks) extra)

theorem pad_poly : ComputableInPolyTime pad E E :=
  Recover.normalize_poly.comp (raw_poly.comp Recover.normalize_poly)

#print axioms raw_poly
#print axioms pad_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock
