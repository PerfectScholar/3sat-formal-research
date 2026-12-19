import ResidualColourBalancedPort
import ResidualColourPortPhaseForceNative

namespace CanonicalResidual.ColourApexFold.BalancedPort

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoPortProjection (interior)
open TwoPortProjection.Discovery (Cut Region frame)
open TilePartialScan (parts)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := TileKeys.encPorts
private abbrev H := TileKeys.encNetwork
private abbrev C := encPair H E
private abbrev R := encPair E V
private abbrev P := encPair C V
private abbrev F := encPair C (encList V)
private abbrev O := encOption R

theorem offer_poly : ComputableInPolyTime offer P O := by
  let q := fst C V
  let r := snd C V
  let localSize := length_list_binary' r
  let allSize := length_list_binary' q.fst'.fst'
  let enough := binary_le' (binary_add' localSize localSize)
    (binary_sub' allSize (const (encOut := N) 2))
  exact (enough.ite ((optionSome R).comp (q.snd'.prod r)) (const (encOut := O) none)).of_enc_eq
    (fun p => by simp [offer,Nat.two_mul])

attribute [local irreducible] offer parts TwoPortProjection.Discovery.frame in
theorem at_pair_poly : ComputableInPolyTime atPair C O := by
  let query := offer_poly.comp ((fst F V).fst'.prod (snd F V))
  let scan := findSome_poly (offer := fun (p : Cut × List (List Nat)) r => offer (p.1,r))
    (snd C (encList V)) query
  exact scan.comp ((id' (encIn := C)).prod (TilePartialScan.parts_poly.comp TileScan.frame_polytime))

attribute [local irreducible] atPair in
theorem locate_poly : ComputableInPolyTime locate H O :=
  findSome_poly (offer := fun g e => atPair (g,e)) TileScan.orderedCuts_polytime at_pair_poly

theorem region_graph_poly : ComputableInPolyTime (fun p : (Graph × Region) × Bool =>
    regionGraph p.1.1 p.1.2 p.2) (encPair (encPair H R) B) H := by
  let q := fst (encPair H R) B
  let e := q.snd'.fst'
  let r := q.snd'.snd'
  let nodes := cons' e.fst' (cons' e.snd' r)
  let inside := induce_poly.comp (q.fst'.prod nodes)
  let phase := (inside.prod e).prod (snd (encPair H R) B)
  exact PairQuotient.normalize_poly.comp (PortPhaseForce.materialize_poly.comp phase)

theorem rewrite_poly : ComputableInPolyTime (fun p : (Graph × Region) × Bool × Bool =>
    TwoPortProjection.rewrite p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (encPair (encPair H R) (encPair B B)) (encOption H) :=
  TwoPortProjection.rewrite_polytime

end CanonicalResidual.ColourApexFold.BalancedPort
