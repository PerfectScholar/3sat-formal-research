import ResidualNonGrowingPivotDirectPacketProjection
import ResidualNonGrowingPivotPacketBarrierNative

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Direct

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoShared (Pair)
open ParityElimination (ParityCNF parityEval encParityLiteral encParityRow encParityCNF)

set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev NS := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev P := encPair L L
private abbrev E := encPair P P
private abbrev G := encList E
private abbrev F := encParityCNF
private abbrev O := encOption F

private theorem pivot_poly : ComputableInPolyTime pivot E N :=
  (fst P P).fst'.fst'

private theorem visibleNames_poly : ComputableInPolyTime visibleNames E NS := by
  let p := fst P P
  let q := snd P P
  exact cons' p.snd'.fst' (cons' q.fst'.fst' (cons' q.snd'.fst' (const [])))

private theorem edgeNames_poly : ComputableInPolyTime Interfaces.edgeNames E NS :=
  cons' pivot_poly visibleNames_poly

theorem privatePivot_poly : ComputableInPolyTime
    (fun p : Bank × Edge => privatePivot p.1 p.2) (encPair G E) B := by
  let ctx := encPair G E
  let e := snd G E
  let pair := fst ctx E
  let q := snd ctx E
  have distinctHere := bool_not.comp (contains (visibleNames_poly.comp e) (pivot_poly.comp e))
  have apart := bool_not.comp
    (contains (edgeNames_poly.comp q) (pivot_poly.comp pair.snd'))
  have check := bool_or' (beq q pair.snd') apart
  have every := allWithInput
    (test := fun (p : Bank × Edge) q => q == p.2 || !(Interfaces.edgeNames q).contains (pivot p.2))
    (fst G E) check
  exact bool_and' distinctHere every

private theorem test_poly (bit : Bool) : ComputableInPolyTime (fun p => test p bit) P encParityLiteral := by
  let l := fst L L
  let r := snd L L
  have names := cons' l.fst' (cons' r.fst' (const (encOut := NS) []))
  have tag := bool_xor.comp ((const (encOut := B) bit).prod (bool_xor.comp (l.snd'.prod r.snd')))
  apply (names.prod tag).of_enc_eq
  rintro ⟨⟨x,b⟩,⟨y,c⟩⟩
  cases b <;> cases c <;> rfl

private theorem full_poly : ComputableInPolyTime full E F := by
  let p := fst P P
  let q := snd P P
  let posL := (test_poly true).comp p
  let negL := (test_poly false).comp p
  let posR := (test_poly true).comp q
  let negR := (test_poly false).comp q
  let cross := (test_poly true).comp (p.fst'.prod q.fst')
  let emptyRow := const (encIn := E) (encOut := encParityRow) []
  let first := cons' negL (cons' posR emptyRow)
  let second := cons' posL (cons' negR emptyRow)
  let third := cons' posL (cons' cross emptyRow)
  exact cons' first (cons' second (cons' third (const [])))

private theorem projected_poly : ComputableInPolyTime projected E F := by
  let base := (fst P P).snd'
  let tail := snd P P
  let left := (test_poly true).comp (base.prod tail.fst')
  let right := (test_poly true).comp (base.prod tail.snd')
  exact cons' (cons' left (cons' right (const []))) (const [])

theorem compile_poly : ComputableInPolyTime compile G F := by
  let e := snd G E
  have step := privatePivot_poly.ite (projected_poly.comp e) (full_poly.comp e)
  exact flatMapWithInput (f := emit) id' step

theorem compileRaw_poly : ComputableInPolyTime compileRaw C F := compile_poly.comp extract_poly

theorem prepare_poly : ComputableInPolyTime prepare C O := by
  let source := fst C G
  let bank := snd C G
  have ready := covered_poly.comp ((encode_poly.comp bank).prod source)
  have result := (optionSome F).comp (compile_poly.comp bank)
  exact (ready.ite result (const none)).comp ((id' (encIn := C)).prod extract_poly)

theorem P_eq_NP_of_direct_decider (decideResidual : ParityCNF → Bool)
    (native : ComputableInPolyTime decideResidual F B)
    (correct : ∀ f, f.IsExactThreeDistinct → PacketBarrier.recognized f = true →
      (decideResidual (compileRaw f) = true ↔ compileRaw f ∈ PacketBarrier.ResidualSAT))
    {InputType : Type} (enc : InputType ↪ List Bool) : Cslib.Complexity.P enc = NP enc := by
  refine PacketBarrier.P_eq_NP_of_recognized_decider (fun f => decideResidual (compileRaw f))
    (native.comp compileRaw_poly) (fun f shape cover => ?_) enc
  exact (correct f shape cover).trans (compileRaw_exact f cover)

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Direct
