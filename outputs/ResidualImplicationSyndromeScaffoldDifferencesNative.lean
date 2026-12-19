import ModThreeSignaturesNative
import ResidualImplicationSyndromeScaffoldDifferences

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ModThreeDense (F encElem encRow encWord)
open ModThreeDense.Signatures (Trace encTrace)
open Barrier (Triple)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1650000
set_option maxRecDepth 14500
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] ModThreeDense.Signatures.signature basis entries report units learn

private abbrev N := encNat
private abbrev V := encList N
private abbrev U := encUnary
private abbrev B := encBool
private abbrev OB := encOption B
private abbrev E := encElem
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev EntryEnc := encPair N encRow
private abbrev Bank := encList EntryEnc
private abbrev T := encPair N (encPair N N)
private abbrev Ts := encList T

theorem basis_poly :
    ComputableInPolyTime (fun p : Nat × Nat => basis p.1 p.2) (encPair U U) encRow := by
  let input := encPair U U
  let context := fst input U
  let index := snd input U
  let indicator := (beq index context.snd').ite' (const (encOut := E) 1) (const (encOut := E) 0)
  have exactBit : ComputableInPolyTime
      (fun p : (Nat × Nat) × Nat => if p.2 = p.1.2 then (1 : F) else 0)
      (encPair input U) E := indicator.of_enc_eq (fun _ => by simp)
  let bits := mapWithInput (f := fun (p : Nat × Nat) j => if j = p.2 then (1 : F) else 0)
    (unary_range' (fst U U)) exactBit
  unfold basis
  exact ModThreeDense.rowMk_poly.comp (bits.prod (const (encOut := E) 0))

theorem entries_poly : ComputableInPolyTime
    (fun p : List Nat × Trace => entries p.1 p.2) (encPair V encTrace) Bank := by
  let input := encPair V encTrace
  let token := encPair N U
  let context := fst input token
  let item := snd input token
  let width := (length_list N).comp context.fst'
  let unit := basis_poly.comp (width.prod item.snd')
  let mapped := ModThreeDense.Signatures.signature_poly.comp (context.snd'.prod unit)
  unfold entries
  exact mapWithInput (f := fun (p : List Nat × Trace) t =>
    (t.1,ModThreeDense.Signatures.signature p.2 (basis p.1.length t.2)))
    ((zipIdx N).comp (fst V encTrace)) (item.fst'.prod mapped)

private theorem offset_poly : ComputableInPolyTime
    (fun p : Entry × Entry => offset p.1 p.2) (encPair EntryEnc EntryEnc) E := by
  let x := (fst EntryEnc EntryEnc).snd'
  let y := (snd EntryEnc EntryEnc).snd'
  have sub : ComputableInPolyTime (fun p : F × F => p.1 - p.2) (encPair E E) E :=
    ComputableInPolyTime.of_finite _
  exact sub.comp ((ModThreeDense.rowRhs_poly.comp y).prod (ModThreeDense.rowRhs_poly.comp x))

theorem report_poly : ComputableInPolyTime
    (fun p : Entry × Entry => report p.1 p.2) (encPair EntryEnc EntryEnc) R := by
  let x := fst EntryEnc EntryEnc
  let y := snd EntryEnc EntryEnc
  let same := beq (ModThreeDense.rowCoeffs_poly.comp x.snd') (ModThreeDense.rowCoeffs_poly.comp y.snd')
  let nonzero := bool_not.comp (beq offset_poly (const (encOut := E) 0))
  let left := x.fst'.prod (beq offset_poly (const (encOut := E) 1))
  let right := y.fst'.prod (beq offset_poly (const (encOut := E) 2))
  unfold report
  exact (bool_and' same nonzero).ite' (cons' left (cons' right (const (encOut := R) []))) (const [])

theorem units_poly : ComputableInPolyTime units Bank R := by
  let input := encPair Bank EntryEnc
  let column := snd input EntryEnc
  let batch := flatMapWithInput (f := fun (p : List Entry × Entry) y => report p.2 y)
    (fst Bank EntryEnc) (report_poly.comp ((fst input EntryEnc).snd'.prod column))
  let all := flatMapWithInput (f := fun (b : List Entry) x => b.flatMap (report x))
    (id' (encIn := Bank)) batch
  unfold units
  exact (AutarkyProfile.dedup_poly L).comp all

private theorem learnTable_poly :
    ComputableInPolyTime (fun ts : List Triple =>
      (ModThreeDense.Signatures.prepare (compile ts)).map fun ps => units (entries (columns ts) ps))
      Ts (encOption R) := by
  let ready := ModThreeDense.Signatures.prepare_poly.comp compile_poly
  let labels := collectColumns_poly.comp (fst Ts encTrace)
  let table := entries_poly.comp (labels.prod (snd Ts encTrace))
  exact optionMapWithInput (f := fun (ts : List Triple) ps => units (entries (columns ts) ps)) ready
    (units_poly.comp table)

theorem learn_poly : ComputableInPolyTime learn C (encOption R) := by
  unfold learn
  exact learnTable_poly.comp recover_poly

theorem clash_poly : ComputableInPolyTime clash R B := by
  let pin := snd R L
  let negative := pin.fst'.prod (bool_not.comp pin.snd')
  exact anyWithInput (test := fun (p : Clause Nat) (l : Literal Nat) => p.contains l.negate)
    (id' (encIn := R)) (contains (fst R L) negative)

theorem pinRows_poly : ComputableInPolyTime ProjectedPins.units R C :=
  map (cons' (id' (encIn := L)) (const (encOut := R) []))

theorem finish_poly (k cap : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × Clause Nat => finish k cap p.1 p.2) (encPair C R) OB := by
  let f := fst C R
  let pins := snd C R
  let direct := (Periods.decideCNF_poly k cap).comp f
  let augmented := listAppend' f (pinRows_poly.comp pins)
  let first := (Periods.decideCNF_poly k cap).comp augmented
  let fallback := optionElimWithInput (body := fun (_ : CNF Nat × Clause Nat) (b : Bool) => some b)
    first direct ((optionSome B).comp (snd (encPair C R) B))
  let dead := clash_poly.comp pins
  let empty := (listIsEmpty (encA := L)).comp pins
  refine (dead.ite' (const (some false)) (empty.ite' direct fallback)).of_enc_eq ?_
  rintro ⟨f,pins⟩
  unfold finish
  simp only [Function.comp_apply]
  cases clash pins <;> cases pins.isEmpty <;> cases Periods.decideCNF k cap (f ++ ProjectedPins.units pins) <;> rfl

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB :=
  optionElimWithInput (body := finish k cap) learn_poly (const (some false)) (finish_poly k cap)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences
