import ResidualNAEQuadraticCliqueSymmetricPairPinnedEntry
import ResidualNAEQuadraticCliqueSymmetricPairPinnedProfileNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.Pinned

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 400000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev I := encIntBin
private abbrev B := encBool
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev Ws := encList encCoupling
private abbrev F := encEnergy
private abbrev O := encOption B
private abbrev X := List Coupling × List Key
private abbrev D := encPair Ws Ks
private abbrev H := encPair D I
private abbrev J := encPair H K

private theorem penalty_poly : ComputableInPolyTime
    (fun p : List Coupling × Key => penalty p.1 p.2) (encPair Ws K) I :=
  intBin_mul' (const (-2)) lock_poly

theorem pivot_test_poly : ComputableInPolyTime
    (fun p : (X × Int) × Key => pivotTest p.1.1.1 p.1.1.2 p.1.2 p.2) J O := by
  let request := fst H K
  let root := snd H K
  let es := request.fst'.fst'
  let keep := RootDebit.erase_poly.comp (request.fst'.snd'.prod root)
  let sub := es.prod keep
  let m := ClassCounts.discover_poly.comp sub
  let limit := intBin_sub' request.snd' (penalty_poly.comp (es.prod root))
  let check := ClassCounts.fits_poly.comp (sub.prod m)
  let zero := ClassCounts.net_reaches_poly.comp (m.prod request.snd')
  let one := pinned_reaches_poly.comp ((es.prod root).prod (m.prod limit))
  exact check.ite ((optionSome B).comp (bool_or' zero one)) (const none)

theorem pivot_search_poly : ComputableInPolyTime
    (fun p : X × Int => pivotSearch p.1.1 p.1.2 p.2) H O := by
  let sym := RootDebit.symmetric_bias_poly.comp (fst D I)
  let result := findSome_poly (offer := fun (p : X × Int) r => pivotTest p.1.1 p.1.2 p.2 r)
    (fst D I).snd' pivot_test_poly
  exact sym.ite result (const none)

theorem pin_check_poly : ComputableInPolyTime (fun p : X => pinCheck p.1 p.2) D B :=
  beq (pivot_search_poly.comp ((id' (encIn := D)).prod (const (-1)))) (const (some false))

private theorem prior_poly : ComputableInPolyTime (fun p : X => combinedNet p.1 p.2) D B := by
  let model := ClassCounts.discover_poly
  let fit := ClassCounts.fits_poly.comp ((id' (encIn := D)).prod model)
  let bad := ClassCounts.net_reaches_poly.comp (model.prod (const (-1)))
  exact bool_or' (bool_and' fit (bool_not.comp bad))
    (bool_or' RootDebit.Peel.iterated_check_poly TernaryProfile.profile_check_poly)

theorem recognize_with_pin_poly : ComputableInPolyTime recognizeWithPin F (encOption F) :=
  recognize_with_poly (bool_or' pin_check_poly prior_poly)

#print axioms pivot_test_poly
#print axioms pivot_search_poly
#print axioms pin_check_poly
#print axioms recognize_with_pin_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.Pinned
