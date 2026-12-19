import ResidualConditionalPairParityTransferWitness

namespace CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice_poly)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 9000
set_option maxHeartbeats 2300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev Q := encQuery
private abbrev E := encPair N N
private abbrev T := encPair E B
private abbrev K := encList T
private abbrev D := encPair G G
private abbrev In := encPair Q N
private abbrev Ans := encOption B

theorem frames_poly : ComputableInPolyTime frames In D := by
  let atBit (bit : Bool) := (fst G C).comp (Feedback.snapshot_poly.comp (slice_poly bit))
  exact (atBit false).prod (atBit true)

theorem matched_poly : ComputableInPolyTime matched (encPair D T) B := by
  let boards := fst D T
  let target := snd D T
  let left := Feedback.known_poly.comp (boards.fst'.prod target)
  let flipped := target.fst'.prod (bool_not.comp target.snd')
  let right := Feedback.known_poly.comp (boards.snd'.prod flipped)
  exact bool_and' left right

theorem ternaryRow_poly : ComputableInPolyTime (fun p : Nat × Target => ternaryRow p.1 p.2)
    (encPair N T) (encAffineEquation N) := by
  let u := fst N T
  let t := snd N T
  let v := t.fst'.fst'
  let w := t.fst'.snd'
  let ns := cons' u (cons' v (cons' w (const ([] : List Nat))))
  exact encAffineEquation_mk_polyTime N ns t.snd'

theorem candidates_poly : ComputableInPolyTime candidates (encPair C N) K := by
  let env := encPair C N
  let p := (fst env N).fst'.prod (snd env N)
  exact flatMapWithInput (f := fun (p : CNF Nat × Nat) v => Feedback.targetsFrom (p.1,v))
    Feedback.earlier_poly (Feedback.targetsFrom_poly.comp p)

attribute [local irreducible] frames matched

theorem fromAnchor_poly : ComputableInPolyTime fromAnchor In G := by
  let env := encPair D (encPair N K)
  let p := fst env T
  let t := snd env T
  have test : ComputableInPolyTime (fun p : (Frames × Nat × List Target) × Target => matched (p.1.1,p.2))
      (encPair env T) B := matched_poly.comp (p.fst'.prod t)
  let valid := filterWithInput (test := fun (p : Frames × Nat × List Target) t => matched (p.1,t))
    (snd D (encPair N K)).snd' test
  let chart := mapWithInput (f := fun (p : Frames × Nat × List Target) t => ternaryRow p.2.1 t)
    valid (ternaryRow_poly.comp (p.snd'.fst'.prod t))
  let anchor := snd Q N
  let scan := candidates_poly.comp ((fst Q N).snd'.prod anchor)
  exact (chart.comp (frames_poly.prod (anchor.prod scan))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] fromAnchor

theorem harvest_poly : ComputableInPolyTime harvest Q G :=
  flatMapWithInput (f := fun (q : Query) u => fromAnchor (q,u))
    ((CNF.computableInPolyTime_distinctVars N).comp (snd G C)) fromAnchor_poly

theorem strengthen_poly : ComputableInPolyTime strengthen Q Q :=
  (listAppend' harvest_poly (fst G C)).prod (snd G C)

theorem decide_poly : ComputableInPolyTime decide Q Ans := by
  let viable := XORSAT.computableInPolyTime_solve.comp (fst G C)
  exact (viable.ite Feedback.decide_poly (const (some false))).comp strengthen_poly

theorem run_poly : ComputableInPolyTime run C Ans := by
  let initial := (const (encOut := G) ([] : Equations)).prod (id' (encIn := C))
  exact orElse_poly Feedback.run_poly (decide_poly.comp initial)

end CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary
