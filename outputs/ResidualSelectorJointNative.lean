import ResidualSelectorJointProjection
import ResidualAffinePropagationBarrierNative

namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineDenialFusion (encQuery)

private abbrev encRow := BatchBinary.encRow
private abbrev encIndexed := encPair encRow encUnary
abbrev encBitsTriple := encPair encBool (encPair encBool encBool)
abbrev encMask := encList encBitsTriple
abbrev encInput := encPair encCNF encMask

private theorem flags_poly : ComputableInPolyTime (fun p : Mask × Nat => flags p.1 p.2)
    (encPair encMask encUnary) encBitsTriple :=
  listGetDWithInput (fst encMask encUnary) (snd encMask encUnary) (false,false,false)

private theorem full_poly : ComputableInPolyTime full encBitsTriple encBool := by
  let head := fst encBool (encPair encBool encBool)
  let tail := snd encBool (encPair encBool encBool)
  exact bool_and' (bool_and' head tail.fst') tail.snd'

private abbrev encLocal := encPair encIndexed encBitsTriple

private theorem localLinks_poly : ComputableInPolyTime (fun p : (Clause Nat × Nat) × Bits => localLinks p.1 p.2)
    encLocal encCNF := by
  let indexed := fst encIndexed encBitsTriple
  let mark := snd encIndexed encBitsTriple
  let nil := const (encIn := encLocal) (encOut := encCNF) ([] : CNF Nat)
  let linkAt (k : Nat) := cons' ((link_poly k).comp indexed) nil
  exact listAppend' (listAppend' (mark.fst'.ite (linkAt 0) nil) (mark.snd'.fst'.ite (linkAt 1) nil))
    (mark.snd'.snd'.ite (linkAt 2) nil)

private abbrev encItem := encPair encInput encIndexed

private theorem selectedFlags_poly : ComputableInPolyTime
    (fun p : Input × (Clause Nat × Nat) => flags p.1.2 p.2.2) encItem encBitsTriple :=
  flags_poly.comp ((fst encInput encIndexed).snd'.prod (snd encInput encIndexed).snd')

private theorem indexed_poly : ComputableInPolyTime (fun q : Input => q.1.zipIdx) encInput (encList encIndexed) :=
  (zipIdx encRow).comp (fst encCNF encMask)

theorem query_poly : ComputableInPolyTime query encInput encQuery := by
  have board := (fst encSystem encCNF).comp (encode_poly.comp (fst encCNF encMask))
  have step := localLinks_poly.comp ((snd encInput encIndexed).prod selectedFlags_poly)
  exact board.prod (flatMapWithInput (f := fun (q : Input) (p : Clause Nat × Nat) => localLinks p (flags q.2 p.2))
    indexed_poly step)

theorem source_poly : ComputableInPolyTime source encInput encCNF := by
  have keep := filterWithInput (test := fun (q : Input) (p : Clause Nat × Nat) => full (flags q.2 p.2))
    indexed_poly (full_poly.comp selectedFlags_poly)
  exact (map (fst encRow encUnary)).comp keep

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.query_poly
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.source_poly
