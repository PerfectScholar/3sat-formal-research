import ResidualConditionalPairAffineHull

namespace CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (Table encTable)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 9000
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev Q := encQuery
private abbrev D := encPair G G
private abbrev I := encIntBin
private abbrev Ans := encOption B

private theorem pair_poly : ComputableInPolyTime (fun p : Frames => pair p.1 p.2) D encTable := by
  let one := const (1 : Int) (encOut := I) (encIn := D)
  exact cons' ((fst G G).prod one) (cons' ((snd G G).prod one) (const ([] : Table)))

attribute [local irreducible] frames in
theorem common_poly : ComputableInPolyTime common (encPair Q N) G := by
  have asTable : ComputableInPolyTime (fun p : Query × Nat => pair (frames p).1 (frames p).2)
      (encPair Q N) encTable := pair_poly.comp frames_poly
  exact (Envelope.join_poly.comp asTable).of_enc_eq (fun _ => rfl)

attribute [local irreducible] common

theorem harvest_poly : ComputableInPolyTime harvest Q G :=
  flatMapWithInput (f := fun (q : Query) u => common (q,u))
    ((CNF.computableInPolyTime_distinctVars N).comp (snd G C)) common_poly

attribute [local irreducible] harvest

theorem strengthen_poly : ComputableInPolyTime strengthen Q Q :=
  (Envelope.compressFrame_poly.comp (listAppend' harvest_poly (fst G C))).prod (snd G C)

attribute [local irreducible] strengthen in
theorem solve_poly : ComputableInPolyTime solve Q Ans := by
  have branch : ComputableInPolyTime (fun q : Query => Ternary.Closure.decide (strengthen q)) Q Ans :=
    Ternary.Closure.decide_poly.comp strengthen_poly
  exact branch.of_enc_eq (fun _ => rfl)

attribute [local irreducible] solve in
theorem run_poly : ComputableInPolyTime run C Ans := by
  let initial := (const (encOut := G) ([] : Equations)).prod (id' (encIn := C))
  exact orElse_poly Ternary.Closure.run_poly (solve_poly.comp initial)

end CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull
