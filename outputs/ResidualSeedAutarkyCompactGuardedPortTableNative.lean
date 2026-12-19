import ResidualSeedAutarkyCompactGuardedPortTable
import ResidualConditionalHornRegionalNative
import ResidualSeedDomainImplicationCoverNative

namespace CanonicalResidual.SeedAutarky.Compact.GuardedRegions.PortTable

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConditionalHornPairs.Regional (Names words_poly)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (deny)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxRecDepth 18000
set_option maxHeartbeats 5100000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Rs := encList R
private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev O := GuardImplicationTable.encOracle
private abbrev Os := encList O

private theorem known_poly :
    ComputableInPolyTime (fun p : Clause Nat × Names => known p.1 p.2) (encPair R Ns) R := by
  let d := encPair R Ns
  let ports := (fst d L).snd'
  let one := (snd d L).fst'
  unfold known
  exact filterWithInput (test := fun (p : Clause Nat × Names) l => p.2.contains l.1) (fst R Ns)
    (contains ports one)

theorem free_poly :
    ComputableInPolyTime (fun p : Clause Nat × Names => free p.1 p.2) (encPair R Ns) Ns := by
  let d := encPair R Ns
  let mask := (map (fst N B)).comp (known_poly.comp (fst d N))
  unfold free
  exact filterWithInput (test := fun (p : Clause Nat × Names) v => !((known p.1 p.2).map Prod.fst).contains v)
    (snd R Ns) (bool_not.comp (contains mask (snd d N)))

private theorem feasible_poly :
    ComputableInPolyTime (fun p : List GuardImplicationTable.Oracle × Clause Nat => feasible p.1 p.2)
      (encPair Os R) B := by
  let d := encPair Os R
  let word := (fst d O).snd'
  let o := snd d O
  unfold feasible
  exact anyWithInput (fst Os R) (ImplicationCover.check_poly.comp (o.prod word))

theorem build_poly :
    ComputableInPolyTime (fun p : (Clause Nat × Names) × List (CNF Nat) => build p.1.1 p.1.2 p.2)
      (encPair (encPair R Ns) Cs) C := by
  let p := encPair R Ns
  let layout := encPair (encPair R Rs) Os
  let ranges := words_poly.comp free_poly
  let fixed := known_poly.prod ranges
  let decoded := (fixed.comp (fst p Cs)).prod ((map GuardImplicationTable.build_poly).comp (snd p Cs))
  let inFilter := encPair layout R
  let shared := fst layout R
  let word := snd layout R
  let pins := listAppend' shared.fst'.fst' word
  let ok := feasible_poly.comp (shared.snd'.prod pins)
  let kept := filterWithInput (test := fun (p : (Clause Nat × List (Clause Nat)) × List GuardImplicationTable.Oracle) w =>
    !feasible p.2 (p.1.1 ++ w)) (fst (encPair R Rs) Os).snd' (bool_not.comp ok)
  have block : ComputableInPolyTime deny R R := map ((fst N B).prod (bool_not.comp (snd N B)))
  unfold build
  exact ((map block).comp kept).comp decoded

#print axioms free_poly
#print axioms build_poly

end CanonicalResidual.SeedAutarky.Compact.GuardedRegions.PortTable
