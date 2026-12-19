import ResidualNAEQuadraticCliqueSymmetricPairExceptionBudget
import ResidualNAEQuadraticCliqueSymmetricPairExceptionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 270000
attribute [local irreducible] ComputableInPolyTime

private abbrev K := encKey
private abbrev Ks := encKeys
private abbrev Ws := encList encCoupling
private abbrev D := encPair Ws Ks
private abbrev Q := encPair D Ks
private abbrev R := encPair Q K
private abbrev O := encOption Ks
private abbrev X := List Coupling × List Key

theorem bounded_poly (k : Nat) :
    ComputableInPolyTime (fun p : X => bounded p.1 k p.2) D O := by
  induction k with
  | zero =>
    have impl := optionElimWithInput (body := fun (_ : X) (_ : List Key) => none)
      obstruction_poly (const (encOut := O) (some [])) (const (encOut := O) none)
    exact impl.of_enc_eq (fun p => by cases h : obstruction p.1 p.2 <;> simp [bounded,h])
  | succ k ih =>
    let arg := (fst Q K).fst'
    let p := snd Q K
    let rest := RootDebit.erase_poly.comp (arg.snd'.prod p)
    let result := ih.comp (arg.fst'.prod rest)
    let head := (fst R Ks).snd'
    have trial := optionMapWithInput (f := fun (r : (X × List Key) × Key) tail => r.2::tail)
      result (cons' head (snd R Ks))
    have search := findSome_poly (offer := fun (p : X × List Key) r =>
      (bounded p.1.1 k (p.1.2.erase r)).map (r::·)) (snd D Ks) trial
    exact optionElimWithInput (body := fun (p : X) b =>
      b.findSome? (fun r => (bounded p.1 k (p.2.erase r)).map (r::·)))
      obstruction_poly (const (encOut := O) (some [])) search

#print axioms bounded_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet
