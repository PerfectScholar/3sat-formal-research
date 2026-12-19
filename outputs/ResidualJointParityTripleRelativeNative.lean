import ResidualJointParityTripleRelative

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleRelative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TripleProfile (Ports)
open TernaryMixedRelation (Table Point Coordinate encPoint encTable encCoordinate indices toggle_poly mode_poly holeAt)

private abbrev T := encTable
private abbrev P := encPoint
private abbrev F := encPair T T
private abbrev I := encCoordinate
private abbrev B := encBool
private abbrev N := encNat
private abbrev S := encPair N (encPair N N)
private abbrev O := encOption B
private abbrev M := encPair XORSAT.encoding encCNF
private abbrev U := encPair S F

set_option maxHeartbeats 1600000

private theorem separated_poly :
    ComputableInPolyTime (fun q : Table × Table => separated q.1 q.2) F B :=
  allWithInput (test := fun (q : Table × Table) b => !(q.1.contains b)) (snd T T)
    (bool_not.comp (contains (fst F P).fst' (snd F P)))

private theorem hole_poly :
    ComputableInPolyTime (fun q : Table × Point => holeAt q.1 q.2) (encPair T P) B := by
  let K := encPair T P
  let q := fst K I
  let i := snd K I
  let neighbor := toggle_poly.comp (q.snd'.prod i)
  have every := allWithInput (test := fun (q : Table × Point) i => q.1.contains (TernaryMixedRelation.toggle q.2 i))
    (const (encIn := K) (encOut := encList I) indices) (contains q.fst' neighbor)
  exact bool_and' (bool_not.comp (contains (fst T P) (snd T P))) every

private theorem clashes_poly :
    ComputableInPolyTime (fun q : Table × Table => clashes q.1 q.2) F B :=
  anyWithInput (test := fun (q : Table × Table) b => holeAt q.1 b) (snd T T)
    (hole_poly.comp ((fst F P).fst'.prod (snd F P)))

theorem choose_poly :
    ComputableInPolyTime (fun q : Table × Table => choose q.1 q.2) F (encOption O) :=
  separated_poly.ite
    (clashes_poly.ite (mode_poly.comp (fst T T)) (const (encOut := encOption O) (some none)))
    (const (encOut := encOption O) none)

theorem build_poly : ComputableInPolyTime (fun q : Ports × Table × Table => build q.1 q.2.1 q.2.2)
    U (encOption M) := by
  let choice := choose_poly.comp (snd S F)
  let old := fst U O
  let encode := TripleProfile.encode_poly.comp ((old.fst'.prod old.snd'.fst').prod (snd U O))
  exact optionMapWithInput (f := fun (q : Ports × Table × Table) c => TripleProfile.encode q.1 q.2.1 c)
    choice encode

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleRelative

