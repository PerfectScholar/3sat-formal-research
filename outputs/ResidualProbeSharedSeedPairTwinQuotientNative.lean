import ResidualProbeSharedSeedPairTwinQuotient

/-! Charge neighborhood discovery, grouping, and writing the weighted query in bit time. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwinQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Pivot (neighbors)

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev D := encPair Es N

def encWeightedQuery := encPair (encPair Es Es) N

set_option maxHeartbeats 1200000

theorem representative_poly :
    ComputableInPolyTime (fun p : Edges × Nat => representative p.1 p.2) D N := by
  let q := fst D N
  let y := snd D N
  let row : ComputableInPolyTime (fun p : Edges × Nat => neighbors p.1 p.2) D Ns :=
    Components.neighbors_poly
  have same := beq (row.comp (q.fst'.prod y)) (row.comp q)
  have search := findWithInput (test := fun (p : Edges × Nat) y => neighbors p.1 y == neighbors p.1 p.2)
    (vertices_poly.comp (fst Es N)) same
  exact optionGetDWithInput search (snd Es N)

attribute [local irreducible] representative

theorem roots_poly : ComputableInPolyTime roots Es Ns := by
  let mapNames := mapWithInput (f := representative) vertices_poly representative_poly
  exact (AutarkyProfile.dedup_poly N).comp mapNames

theorem members_poly : ComputableInPolyTime (fun p : Edges × Nat => members p.1 p.2) D Ns := by
  let q := fst D N
  let x := snd D N
  have test := beq (representative_poly.comp (q.fst'.prod x)) q.snd'
  exact filterWithInput (test := fun (p : Edges × Nat) x => representative p.1 x == p.2)
    (vertices_poly.comp (fst Es N)) test

theorem quotient_poly : ComputableInPolyTime quotient Es Es := by
  let g := fst Es E
  let e := snd Es E
  have f := (representative_poly.comp (g.prod e.fst')).prod
    (representative_poly.comp (g.prod e.snd'))
  exact (AutarkyProfile.dedup_poly E).comp
    (mapWithInput (f := fun (g : Edges) (e : Nat × Nat) =>
      (representative g e.1,representative g e.2)) (id' (encIn := Es)) f)

theorem weight_poly : ComputableInPolyTime (fun p : Edges × Nat => weight p.1 p.2) D N :=
  unary_to_binary.comp ((length_list N).comp members_poly)

theorem weights_poly : ComputableInPolyTime weights Es Es :=
  mapWithInput (f := fun g r => (r,weight g r)) roots_poly ((snd Es N).prod weight_poly)

theorem liftNames_poly :
    ComputableInPolyTime (fun p : Edges × List Nat => liftNames p.1 p.2) (encPair Es Ns) Ns := by
  let q := fst (encPair Es Ns) N
  let x := snd (encPair Es Ns) N
  have keep := contains q.snd' (representative_poly.comp (q.fst'.prod x))
  exact filterWithInput (test := fun (p : Edges × List Nat) x =>
    p.2.contains (representative p.1 x)) (vertices_poly.comp (fst Es Ns)) keep

attribute [local irreducible] quotient weights

theorem compress_poly : ComputableInPolyTime compress D encWeightedQuery := by
  let g := fst Es N
  exact ((quotient_poly.comp g).prod (weights_poly.comp g)).prod (snd Es N)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwinQuotient
