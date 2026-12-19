import ResidualColourTerminalPaddingNative
import ResidualColourTerminalPaddingErase

namespace CanonicalResidual.ColourApexFold.TerminalPadding.Erase

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open ColourDomain.HallPeel (neighbourhood_poly)

private abbrev N := encName
private abbrev V := encNames
private abbrev E := encEdge
private abbrev Es := encEdges
private abbrev H := encNetwork
private abbrev B := encBool
private abbrev A := encPair H N
private abbrev W := encPair A N
private abbrev T := encPair H (encPair V V)
private abbrev U := encPair T N
private abbrev O := encOption H

set_option maxHeartbeats 700000

theorem same_open_poly : ComputableInPolyTime (fun p : (Graph × Nat) × Nat => sameOpen p.1.1 p.1.2 p.2) W B := by
  let p := fst W N
  let name := snd W N
  let g := p.fst'.fst'
  let v := adjacent_poly.comp (g.prod (p.snd'.prod name))
  let h := adjacent_poly.comp (g.prod (p.fst'.snd'.prod name))
  exact allWithInput (test := fun (k : (Graph × Nat) × Nat) n =>
    adjacent k.1.1 k.2 n == adjacent k.1.1 k.1.2 n) (fst A N).fst'.fst' (beq v h)

theorem twin_class_poly : ComputableInPolyTime (fun p : Graph × Nat => twinClass p.1 p.2) A V :=
  filterWithInput (test := fun (p : Graph × Nat) v => sameOpen p.1 p.2 v)
    (fst H N).fst' same_open_poly

theorem inspect_poly : ComputableInPolyTime inspect A T :=
  (fst H N).prod (twin_class_poly.prod neighbourhood_poly)

theorem kept_poly : ComputableInPolyTime (fun p : Pattern × Nat => kept p.1 p.2) U B := by
  let data := (fst T N).snd'
  let v := snd T N
  exact bool_and' (bool_not.comp (contains data.fst' v)) (bool_not.comp (contains data.snd' v))

theorem outside_neighbours_poly :
    ComputableInPolyTime (fun p : Pattern × Nat => outsideNeighbours p.1 p.2) U V := by
  let inputs := (fst T N).fst'.prod (snd T N)
  exact filterWithInput (test := fun (p : Pattern × Nat) v => kept p.1 v)
    (neighbourhood_poly.comp inputs) (kept_poly.comp ((fst U N).fst'.prod (snd U N)))

private theorem cell_check_poly :
    ComputableInPolyTime (fun p : Pattern × Nat =>
      !p.1.2.1.contains p.2 && p.1.2.2.all (fun y => !adjacent p.1.1 p.2 y) &&
        decide ((outsideNeighbours p.1 p.2).length ≤ 1)) U B := by
  let frame := fst T N
  let own := bool_not.comp (contains frame.snd'.fst' (snd T N))
  let q := fst U N
  let pair := q.snd'.prod (snd U N)
  let no := bool_not.comp (adjacent_poly.comp (q.fst'.fst'.prod pair))
  let independent := allWithInput (test := fun (p : Pattern × Nat) y => !adjacent p.1.1 p.2 y)
    frame.snd'.snd' no
  let number := length_list_binary' outside_neighbours_poly
  exact bool_and' (bool_and' own independent) (binary_le' number (const (encOut := N) 1))

theorem check_poly : ComputableInPolyTime check T B :=
  allWithInput (test := fun (p : Pattern) x =>
    !p.2.1.contains x && p.2.2.all (fun y => !adjacent p.1 x y) &&
      decide ((outsideNeighbours p x).length ≤ 1)) (snd H (encPair V V)).snd' cell_check_poly

theorem erase_poly : ComputableInPolyTime erase T H := by
  let g := fst H (encPair V V)
  let stays := filterWithInput (test := kept) g.fst' kept_poly
  exact induce_poly.comp (g.prod stays)

theorem attempt_poly : ComputableInPolyTime attempt A O :=
  (check_poly.ite ((optionSome H).comp erase_poly) (const (encOut := O) none)).comp inspect_poly

theorem scan_poly : ComputableInPolyTime scan H O :=
  findSome_poly (offer := fun g h => attempt (g,h)) (fst V Es) attempt_poly

end CanonicalResidual.ColourApexFold.TerminalPadding.Erase
