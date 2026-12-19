import ResidualNAEQuadraticCliqueSymmetricPairMixedObstruction
import ResidualNAEQuadraticCliqueSymmetricPairNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1100000
attribute [local irreducible] ComputableInPolyTime

private abbrev Ws := encList encCoupling
private abbrev Ks := encList encKey
private abbrev Ns := encList encNat
private abbrev X := List Coupling × List Key
private abbrev XCode := encPair Ws Ks
private abbrev Prepared := (List Coupling × List Nat) × List Key
private abbrev PreparedCode := encPair (encPair Ws Ns) Ks
private abbrev PairCode := encPair PreparedCode encKey

theorem has_mixed_mismatch_poly : ComputableInPolyTime (fun p : X => hasMixedMismatch p.1 p.2) XCode encBool := by
  let prep : ComputableInPolyTime (fun p : X => ((p.1,singletons p.1 p.2),p.2)) XCode PreparedCode :=
    ((fst Ws Ks).prod singletons_poly).prod (snd Ws Ks)
  let context := fst PairCode encNat
  let es := context.fst'.fst'.fst'
  let p := context.snd'
  let z := snd PairCode encNat
  let left := TwoClasses.lookup_poly.comp (es.prod (p.fst'.prod z))
  let right := TwoClasses.lookup_poly.comp (es.prod (p.snd'.prod z))
  have byPair : ComputableInPolyTime (fun q : Prepared × Key => q.1.1.2.any fun z =>
      TwoClasses.lookupWeight q.1.1.1 q.2.1 z != TwoClasses.lookupWeight q.1.1.1 q.2.2 z) PairCode encBool :=
    anyWithInput (test := fun (q : Prepared × Key) z =>
      TwoClasses.lookupWeight q.1.1.1 q.2.1 z != TwoClasses.lookupWeight q.1.1.1 q.2.2 z)
      (fst PreparedCode encKey).fst'.snd' (bool_not.comp (beq left right))
  have scan := anyWithInput (test := fun (q : Prepared) p => q.1.2.any fun v =>
    TwoClasses.lookupWeight q.1.1 p.1 v != TwoClasses.lookupWeight q.1.1 p.2 v)
    (snd (encPair Ws Ns) Ks) byPair
  exact scan.comp prep

theorem validate_with_mixed_check_poly {check : List Coupling → List Key → Bool}
    (cost : ComputableInPolyTime (fun p : X => check p.1 p.2) XCode encBool) :
    ComputableInPolyTime (fun p : Energy × List Key => validateWithMixedCheck check p.1 p.2)
      (encPair encEnergy Ks) (encOption encEnergy) := by
  let rows := (fst encEnergy Ks).snd'
  let ps := snd encEnergy Ks
  let guard := bool_and' (roster_poly.comp ps) (bool_not.comp (has_mixed_mismatch_poly.comp (rows.prod ps)))
  exact guard.ite (validate_with_poly cost) (const none)

#print axioms has_mixed_mismatch_poly
#print axioms validate_with_mixed_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair
