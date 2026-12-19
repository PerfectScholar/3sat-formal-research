import ResidualImplicationSyndromeScaffoldZeroSums
import ResidualImplicationSyndromeScaffoldDifferencesNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotientNative

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences.ZeroSums

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ModThreeDense (F encElem encRow encWord)
open ModThreeDense.Signatures (Trace encTrace)
open Barrier (Triple)
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

set_option maxHeartbeats 1800000
set_option maxRecDepth 14500
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] plus zeroSum link links bankFor board contract finish

private abbrev N := encNat
private abbrev B := encBool
private abbrev OB := encOption B
private abbrev E := encElem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev W := encPair N encRow
private abbrev Bank := encList W
private abbrev Ts := encList (encPair N (encPair N N))
private abbrev Forms := CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.encForm
private abbrev S := encPair C Forms

private theorem add_poly : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encPair E E) E :=
  ComputableInPolyTime.of_finite _

theorem plus_poly : ComputableInPolyTime (fun p : List F × List F => plus p.1 p.2)
    (encPair encWord encWord) encWord := by
  unfold plus
  exact (map add_poly).comp (zip E E)

theorem zeroSum_poly : ComputableInPolyTime
    (fun p : ModThreeDense.Row × (ModThreeDense.Row × ModThreeDense.Row) => zeroSum p.1 p.2.1 p.2.2)
    (encPair encRow (encPair encRow encRow)) B := by
  let x := fst encRow (encPair encRow encRow)
  let pair := snd encRow (encPair encRow encRow)
  let y := pair.fst'
  let z := pair.snd'
  let cols := ModThreeDense.rowCoeffs_poly
  let rhs := ModThreeDense.rowRhs_poly
  let addXY := plus_poly.comp ((cols.comp x).prod (cols.comp y))
  let total := plus_poly.comp (addXY.prod (cols.comp z))
  let coeffZero := beq (snd (encPair encRow (encPair encRow encRow)) E) (const (encOut := E) 0)
  let sumXY := add_poly.comp ((rhs.comp x).prod (rhs.comp y))
  let sum := add_poly.comp (sumXY.prod (rhs.comp z))
  unfold zeroSum
  exact bool_and' (allWith coeffZero id' total) (beq sum (const (encOut := E) 0))

private theorem eqRows_poly :
    ComputableInPolyTime (fun p : Nat × Nat => CommonQuotient.rows p.1 p.2 false)
      (encPair N N) C := by
  let x := fst N N
  let y := snd N N
  let empty := const (encIn := encPair N N) (encOut := R) []
  let first := cons' (x.prod (const false)) (cons' (y.prod (const true)) empty)
  let second := cons' (x.prod (const true)) (cons' (y.prod (const false)) empty)
  exact cons' first (cons' second (const (encOut := C) []))

theorem link_poly : ComputableInPolyTime (fun p : Entry × (Entry × Entry) => link p.1 p.2.1 p.2.2)
    (encPair W (encPair W W)) C := by
  let x := fst W (encPair W W)
  let pair := snd W (encPair W W)
  let y := pair.fst'
  let z := pair.snd'
  let xy := bool_not.comp (beq x.fst' y.fst')
  let xz := bool_not.comp (beq x.fst' z.fst')
  let yz := bool_not.comp (beq y.fst' z.fst')
  let zero := zeroSum_poly.comp (x.snd'.prod (y.snd'.prod z.snd'))
  let rows := listAppend' (eqRows_poly.comp (x.fst'.prod y.fst')) (eqRows_poly.comp (x.fst'.prod z.fst'))
  unfold link
  exact (bool_and' (bool_and' (bool_and' xy xz) yz) zero).ite' rows (const (encOut := C) [])

theorem links_poly : ComputableInPolyTime links Bank C := by
  let context := encPair (encPair Bank W) W
  let root := fst context W
  let x := root.fst'.snd'
  let y := root.snd'
  let z := snd context W
  let inner := flatMapWithInput
    (f := fun (p : (List Entry × Entry) × Entry) z => link p.1.2 p.2 z)
    ((fst (encPair Bank W) W).fst') (link_poly.comp (x.prod (y.prod z)))
  let middle := flatMapWithInput (f := fun (p : List Entry × Entry) y => p.1.flatMap (link p.2 y))
    (fst Bank W) inner
  let outer := flatMapWithInput (f := fun (b : List Entry) x => b.flatMap fun y => b.flatMap (link x y))
    (id' (encIn := Bank)) middle
  unfold links
  exact (AutarkyProfile.dedup_poly R).comp outer

theorem bankFor_poly : ComputableInPolyTime bankFor C (encOption Bank) := by
  let ps := ModThreeDense.Signatures.prepare_poly.comp compile_poly
  let keys := collectColumns_poly.comp (fst Ts encTrace)
  let table := entries_poly.comp (keys.prod (snd Ts encTrace))
  unfold bankFor
  exact (optionMapWithInput (f := fun (ts : List Triple) ps => entries (columns ts) ps) ps table).comp recover_poly

theorem contract_poly : ComputableInPolyTime
    (fun p : List Entry × CNF Nat => contract p.1 p.2) (encPair Bank C) C := by
  have boardMachine : ComputableInPolyTime board Bank S := by
    unfold board
    exact links_poly.prod (const (encOut := Forms) [])
  let plan := SignedQuotient.buildPlan_poly.comp (boardMachine.comp (fst Bank C))
  unfold contract
  exact SignedQuotient.contract_poly.comp (plan.prod (snd Bank C))

theorem finish_poly (k cap : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × List Entry => finish k cap p.1 p.2) (encPair C Bank) OB := by
  let f := fst C Bank
  let bank := snd C Bank
  let transformed := (Periods.decideCNF_poly k cap).comp (contract_poly.comp (bank.prod f))
  let original := (Differences.finish_poly k cap).comp (f.prod (units_poly.comp bank))
  let same := (optionSome B).comp (snd (encPair C Bank) B)
  refine (optionElimWithInput (body := fun (_ : CNF Nat × List Entry) (b : Bool) => some b)
    transformed original same).of_enc_eq ?_
  rintro ⟨f,bank⟩
  unfold finish
  simp only [Function.comp_apply]
  cases Periods.decideCNF k cap (contract bank f) <;> rfl

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB :=
  optionElimWithInput (body := finish k cap) bankFor_poly (const (some false)) (finish_poly k cap)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences.ZeroSums
