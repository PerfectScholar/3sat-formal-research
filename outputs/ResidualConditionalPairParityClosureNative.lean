import ResidualConditionalPairParityClosure

namespace CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (implies_poly)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation (envelopeBits_poly)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 9500
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev Q := encQuery
private abbrev Names := encList N
private abbrev S := encPair Q B
private abbrev Ans := encOption B

theorem alphabet_poly : ComputableInPolyTime alphabet Q Names :=
  (CanonicalResidual.AutarkyProfile.dedup_poly N).comp Envelope.alphabet_poly

attribute [local irreducible] harvest

theorem step_poly : ComputableInPolyTime step Q Q := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let old := fst Q G
  let learned := snd Q G
  let covered := implies_poly.comp (old.fst'.prod learned)
  let next := Envelope.compressFrame_poly.comp (listAppend' learned old.fst')
  let onLive := (covered.ite old (next.prod old.snd')).comp (id'.prod harvest_poly)
  exact (live.ite onLive id').of_enc_eq (fun _ => rfl)

attribute [local irreducible] step

theorem advance_poly : ComputableInPolyTime advance S S := by
  let source := fst Q B
  let done := snd Q B
  let next := step_poly.comp source
  let compare := (fst Q Q).prod (beq (fst Q Q) (snd Q Q))
  exact done.ite id' (compare.comp (next.prod source))

theorem fastClose_poly : ComputableInPolyTime fastClose Q Q := by
  let init := (id' (encIn := Q)).prod (const (encOut := B) false)
  let fuel := unary_add' ((length_list N).comp alphabet_poly) (const 1)
  have env := (envelopeBits_poly.comp alphabet_poly).polyBounded
  have extra : PolyBounded (fun q : Query => (Q q).length)
      (fun q => Envelope.boardBudget (alphabet q)) :=
    env.add (.const (G Envelope.impossible).length)
  have budget : PolyBounded (fun q : Query => (Q q).length)
      (fun q => 4*((G q.1).length + Envelope.boardBudget (alphabet q)) + (2*(C q.2).length+4)) :=
    ((PolyBounded.const 4).mul ((fst G C).polyBounded_length.add extra)).add
      (((PolyBounded.const 2).mul (snd G C).polyBounded_length).add (.const 4))
  have size (q : Query) (i : Nat) (_ : i ≤ (alphabet q).length+1) :
      (S (advance^[i] (q,false))).length ≤
        4*((G q.1).length + Envelope.boardBudget (alphabet q)) + (2*(C q.2).length+4) := by
    let state := advance^[i] (q,false)
    have same := (advance_exact q i).1
    have small : (G (step^[i] q).1).length ≤ (G q.1).length + Envelope.boardBudget (alphabet q) :=
      (iterate_bounded q i).trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    have bit : (B state.2).length = 1 := by cases state.2 <;> rfl
    change (S state).length ≤ _
    rw [length_encPair,bit]
    change 2*((encPair G C) state.1).length+1+1 ≤ _
    rw [length_encPair]
    change state.1 = step^[i] q at same
    rw [same,iterate_body q i]
    omega
  have loop := iterateWith (step := fun (_ : Query) s => advance s) (id' (encIn := Q)) fuel init
    (advance_poly.comp (snd Q S)) budget size
  exact (fst Q B).comp loop

theorem decide_poly : ComputableInPolyTime decide Q Ans := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst G C)
  exact (live.ite Feedback.decide_poly (const (some false))).comp fastClose_poly

theorem run_poly : ComputableInPolyTime run C Ans := by
  let initial := (const (encOut := G) ([] : Equations)).prod (id' (encIn := C))
  exact orElse_poly Ternary.run_poly (decide_poly.comp initial)

end CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.Closure
