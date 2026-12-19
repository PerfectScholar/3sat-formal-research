import AffineConditionalSyndromeHallCapacity
import AffineConditionalSyndromeOccurrenceNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.HallCapacity

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Occurrence (Mark marks marks_poly paintBlocks_poly variableBlocks_poly clauseRead)
open CanonicalResidual.PhaseJoin.AffinePropagationBarrier (admissible admissible_poly pickLiteral_poly)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams

set_option maxHeartbeats 1200000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev T := encBool
private abbrev W := encBits
private abbrev L := encPair N T
private abbrev C := encList L
private abbrev M := encPair U (encPair U L)

private theorem slotSources_poly : ComputableInPolyTime slotSources encCNF
    (encList (encPair U encOptions)) :=
  (map ((snd C U).prod (const (encOut := encOptions) slotMasks))).comp (zipIdx C)

private theorem slots_poly : ComputableInPolyTime slots encCNF encBlocks := by
  have read : ComputableInPolyTime (fun q : Mark × Bits => clauseRead q.1 q.2) (encPair M W) T :=
    bitsGetDWithInput (snd M W) (fst M W).snd'.fst' false
  exact (paintBlocks_poly U W Prod.fst clauseRead (fst U (encPair U L)) read).comp
    (marks_poly.prod slotSources_poly)

private theorem signedTarget_poly : ComputableInPolyTime target encCNF W :=
  (listToBits.comp (map (snd U (encPair U L)).snd'.snd')).comp marks_poly

theorem encode_poly : ComputableInPolyTime encode encCNF encInstance :=
  signedTarget_poly.prod (listAppend' variableBlocks_poly (listAppend' slots_poly slots_poly))

private theorem pad_poly : ComputableInPolyTime pad C C :=
  cons' (pickLiteral_poly 0) (cons' (pickLiteral_poly 1) (cons' (pickLiteral_poly 2) (const [])))

theorem prepared_poly : ComputableInPolyTime prepared encCNF encInstance := by
  have format : ComputableInPolyTime Barrier.prepare encCNF encCNF :=
    admissible_poly.ite id' (const ([[(0,true)],[(0,false)]] : CNF Nat))
  exact encode_poly.comp ((map pad_poly).comp format)

theorem prepared_shape (f : CNF Nat) : Shape (prepared f) :=
  encode_shape _

def HallSAT : Set Instance := {q | Shape q ∧ RePair.HasSum q}

theorem hall_hard : NPHard encInstance HallSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨prepared,prepared_poly,fun f => ?_⟩
  change f ∈ ThreeSAT ↔ Shape (prepared f) ∧ RePair.HasSum (prepared f)
  exact (prepared_exact f).symm.trans (and_iff_right (prepared_shape f)).symm

theorem P_eq_NP_of_decider_on_prepared (decider : Instance → Bool)
    (cost : ComputableInPolyTime decider encInstance T)
    (exactOnImage : ∀ f, decider (prepared f) = true ↔ RePair.HasSum (prepared f))
    {Input : Type} (encoding : Input ↪ List Bool) : P encoding = NP encoding := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => decider (prepared f))
    (cost.comp prepared_poly) _ encoding
  exact fun f => (exactOnImage f).trans (prepared_exact f)

end BooleanWitnessAlgebra.Conditional.Syndrome.HallCapacity
