import ResidualNAEQuadraticTwoSumChainQuotient
import ResidualNAEQuadraticTwoSumChainEntryNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 680000
attribute [local irreducible] ComputableInPolyTime

private abbrev K := Match.rosterCode
private abbrev W := Match.rowsCode
private abbrev L := Match.layoutCode
private abbrev E := encEnergy
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev O := encOption E
private abbrev Box := encPair L K
private abbrev D := encPair Box E
private abbrev CheckCode := encPair (encPair (encPair W L) K) I
private abbrev Request := (Layout × List Key) × Energy

theorem recognize_path_poly : ComputableInPolyTime (fun p : Request => recognizePath p.1.1 p.1.2 p.2) D O := by
  let cfg := fst Box E
  let normalized := Recover.normalize_poly.comp (snd Box E)
  have allowed : ComputableInPolyTime
      (fun p : Request => (((((Budget.normalize p.2).2,p.1.1),p.1.2),(-1 : Int)))) D CheckCode :=
    ((normalized.snd'.prod cfg.fst').prod cfg.snd').prod (const (-1))
  have result := ComputableInPolyTime.comp (encMid := CheckCode) decide_path_poly allowed
  let guarded := beq result (const (encOut := encOption B) (some false))
  have contract := validate_with_poly (check := fun _ _ => true)
    (const (encIn := encPair W K) (encOut := B) true)
  exact (guarded.ite (contract.comp (normalized.prod cfg.snd')) (const none)).of_enc_eq (fun _ => rfl)

#print axioms recognize_path_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain
