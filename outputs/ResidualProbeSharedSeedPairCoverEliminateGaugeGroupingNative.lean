import ResidualProbeSharedSeedPairCoverEliminateGaugeGrouping
import ResidualProbeSharedSeedPairCoverEliminateGaugeNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Stabilizer

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Ss := encList Ns
private abbrev T := encPair Ns (encList (encPair Ns N))
private abbrev F := encList T

set_option maxRecDepth 21000
set_option maxHeartbeats 3600000
attribute [local irreducible] ComputableInPolyTime CoverEliminate.read

private theorem canonical_poly :
    ComputableInPolyTime (fun p : List Nat × Table => canonical p.1 p.2) (encPair Ns T) Ns :=
  project_poly.comp ((fst Ns T).prod (snd Ns T).fst')

private theorem scopeList_poly : ComputableInPolyTime scopeList F Ss := by
  let root := fst F T
  let factor := snd F T
  let ordered := canonical_poly.comp ((names_poly.comp root).prod factor)
  exact (AutarkyProfile.dedup_poly Ns).comp
    (mapWithInput (f := fun (ts : Network) t => canonical (names ts) t) id' ordered)

private theorem group_poly :
    ComputableInPolyTime (fun p : Network × List Nat => group p.1 p.2) (encPair F Ns) F := by
  let d := encPair F Ns
  let root := fst d T
  let key := root.snd'
  let factor := snd d T
  let ordered := canonical_poly.comp ((names_poly.comp root.fst').prod factor)
  exact filterWithInput (test := fun (p : Network × List Nat) t => canonical (names p.1) t == p.2)
    (fst F Ns) (beq ordered key)

private theorem joined_poly :
    ComputableInPolyTime (fun p : List Nat × Network => joined p.1 p.2) (encPair Ns F) T := by
  let d := encPair Ns F
  let k := encPair d Ns
  let fixed := fst k T
  let t := snd k T
  let cost := read_poly.comp (fixed.snd'.prod t)
  let test := beq cost (const (encIn := encPair k T) (encOut := N) 0)
  let total := allWithInput (test := fun (p : (List Nat × Network) × List Nat) t => read p.2 t == 0)
    (fst d Ns).snd' test
  unfold joined
  exact tableOf_poly 3 (fst Ns F) (total.ite (const 0) (const 1))

theorem merged_poly : ComputableInPolyTime merged F F := by
  let key := snd F Ns
  unfold merged
  exact mapWithInput (f := fun (ts : Network) s => joined s (group ts s)) scopeList_poly
    (joined_poly.comp (key.prod group_poly))

#print axioms merged_poly

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Stabilizer
