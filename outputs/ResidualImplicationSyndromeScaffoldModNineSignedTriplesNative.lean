import ResidualImplicationSyndromeScaffoldModNineSignedTriples
import ResidualImplicationSyndromeScaffoldModNinePairHullNative
import ResidualImplicationSyndromeScaffoldZeroSumsNative

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.SignedTriples

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ModThreeDense (F encElem encRow encWord)
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 1850000
set_option maxRecDepth 14700
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev OB := encOption B
private abbrev E := encElem
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev W := encPair N encRow
private abbrev Bank := encList W
private abbrev V := encPair L encRow
private abbrev Variants := encList V
private abbrev Key := encPair (encPair N L) encRow

theorem complement_poly : ComputableInPolyTime complement encRow encRow := by
  have neg : ComputableInPolyTime (Neg.neg : F → F) E E := .of_finite _
  have rhs : ComputableInPolyTime (fun x : F => -x-1) E E := .of_finite _
  exact ModThreeDense.rowMk_poly.comp (((map neg).comp ModThreeDense.rowCoeffs_poly).prod
    (rhs.comp ModThreeDense.rowRhs_poly))

theorem target_poly : ComputableInPolyTime (fun p : Row × Row => target p.1 p.2) (encPair encRow encRow) encRow := by
  let x := fst encRow encRow
  let y := snd encRow encRow
  let cs := ModThreeDense.rowCoeffs_poly
  let cr := ModThreeDense.rowRhs_poly
  have neg : ComputableInPolyTime (Neg.neg : F → F) E E := .of_finite _
  have rhs : ComputableInPolyTime (fun p : F × F => -(p.1+p.2)) (encPair E E) E := .of_finite _
  let add := ZeroSums.plus_poly.comp ((cs.comp x).prod (cs.comp y))
  exact ModThreeDense.rowMk_poly.comp (((map neg).comp add).prod (rhs.comp ((cr.comp x).prod (cr.comp y))))

private theorem variants_poly : ComputableInPolyTime variants W Variants := by
  let v := fst N encRow
  let row := snd N encRow
  let positive := (v.prod (const (encOut := B) false)).prod row
  let negative := (v.prod (const (encOut := B) true)).prod (complement_poly.comp row)
  exact cons' positive (cons' negative (const []))

theorem polarities_poly : ComputableInPolyTime polarities Bank Variants :=
  flatMapWithInput (f := fun (_ : List Entry) x => variants x) id' (variants_poly.comp (snd Bank W))

private theorem rows_poly : ComputableInPolyTime (fun p : Nat × Literal Nat => CommonQuotient.rows p.1 p.2.1 p.2.2)
    (encPair N L) C := by
  let x := fst N L
  let b := snd N L
  let tail := const (encIn := encPair N L) (encOut := R) []
  let row0 := cons' (x.prod (const (encOut := B) false)) (cons' (b.fst'.prod (bool_not.comp b.snd')) tail)
  let row1 := cons' (x.prod (const (encOut := B) true)) (cons' b tail)
  exact cons' row0 (cons' row1 (const []))

private theorem emit_poly : ComputableInPolyTime (fun p : (Nat × Literal Nat) × Literal Nat =>
      emit p.1.1 p.1.2 p.2) (encPair (encPair N L) L) C := by
  let xy := fst (encPair N L) L
  let z := snd (encPair N L) L
  exact listAppend' (rows_poly.comp xy) (rows_poly.comp (xy.fst'.prod z))

theorem link_poly : ComputableInPolyTime (fun p : ((Nat × Literal Nat) × Row) × Oriented =>
      link p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair Key V) C := by
  let pair := fst Key V
  let z := snd Key V
  let ordered := binary_lt' pair.fst'.snd'.fst' z.fst'.fst'
  let sameKey := beq pair.snd' z.snd'
  exact (bool_and' ordered sameKey).ite' (emit_poly.comp (pair.fst'.prod z.fst')) (const [])

theorem fromPair_poly : ComputableInPolyTime (fun p : (List Oriented × Entry) × Oriented =>
      fromPair p.1.1 p.1.2 p.2) (encPair (encPair Variants W) V) C := by
  let left := fst (encPair Variants W) V
  let x := left.snd'
  let y := snd (encPair Variants W) V
  let key := target_poly.comp (x.snd'.prod y.snd')
  let tagged := (x.fst'.prod y.fst').prod key
  let root := encPair Variants Key
  let keep := (fst root V).snd'
  let scan := flatMapWithInput
    (f := fun (p : List Oriented × ((Nat × Literal Nat) × Row)) z => link p.2.1.1 p.2.1.2 p.2.2 z)
    (fst Variants Key) (link_poly.comp (keep.prod (snd root V)))
  exact (binary_lt' x.fst' y.fst'.fst').ite' (scan.comp (left.fst'.prod tagged)) (const [])

theorem links_poly : ComputableInPolyTime links Bank C := by
  let ctx := encPair Bank Variants
  let a := fst (encPair ctx W) V
  let y := snd (encPair ctx W) V
  let applyPair := fromPair_poly.comp ((a.fst'.snd'.prod a.snd').prod y)
  let middle := flatMapWithInput
    (f := fun (p : (List Entry × List Oriented) × Entry) y => fromPair p.1.2 p.2 y)
    (fst ctx W).snd' applyPair
  let outer := flatMapWithInput
    (f := fun (p : List Entry × List Oriented) x => p.2.flatMap (fromPair p.2 x))
    (fst Bank Variants) middle
  exact ((AutarkyProfile.dedup_poly R).comp outer).comp ((id' (encIn := Bank)).prod polarities_poly)

theorem contract_poly : ComputableInPolyTime (fun p : List Entry × CNF Nat => contract p.1 p.2) (encPair Bank C) C := by
  have ready : ComputableInPolyTime (fun p : List Entry × CNF Nat => (links p.1,p.2))
      (encPair Bank C) (encPair C C) := (links_poly.comp (fst Bank C)).prod (snd Bank C)
  exact (contractRows_poly.comp ready).of_enc_eq (fun _ => rfl)

theorem tryTriples_poly (k cap : Nat) : ComputableInPolyTime (tryTriples k cap) C OB := by
  have prep : ComputableInPolyTime (fun p : CNF Nat × List Entry => (links p.2,p.1))
      (encPair C Bank) (encPair C C) := (links_poly.comp (snd C Bank)).prod (fst C Bank)
  have empty : ComputableInPolyTime (List.isEmpty : CNF Nat → Bool) C B := listIsEmpty' R
  let blank := empty.comp (fst C C)
  have solve : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => PairHull.decideCNF k cap (contractRows p.1 p.2))
      (encPair C C) OB := (PairHull.decideCNF_poly k cap).comp contractRows_poly
  have test : ComputableInPolyTime (fun p : CNF Nat × CNF Nat =>
      if p.1.isEmpty then none else PairHull.decideCNF k cap (contractRows p.1 p.2))
      (encPair C C) OB := (blank.ite' (const none) solve).of_enc_eq (by
        rintro ⟨rows,f⟩
        cases rows <;> rfl)
  exact optionElimWithInput
    (body := fun f bank => let h := links bank; if h.isEmpty then none else PairHull.decideCNF k cap (contractRows h f))
    discover_poly (const (some false)) (test.comp prep)

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) a => some a)
    (tryTriples_poly k cap) (PairHull.decideCNF_poly k cap)
    ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  unfold decideCNF
  cases tryTriples k cap f <;> rfl

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.SignedTriples
