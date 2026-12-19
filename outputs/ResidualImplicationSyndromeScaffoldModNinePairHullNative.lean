import ResidualImplicationSyndromeScaffoldModNinePairHull
import ResidualImplicationSyndromeScaffoldModNineClosureNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotientNative

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ModThreeDense (encElem encRow)
open ModThreeDense.Signatures (encTrace)
open Differences (Entry)

set_option maxHeartbeats 1900000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev E := encElem
private abbrev P := encPair E E
private abbrev Ps := encList P
private abbrev BB := encPair B B
private abbrev Phases := encList BB
private abbrev W := encPair N encRow
private abbrev Bank := encList W
private abbrev RR := encPair encRow encRow
private abbrev ProblemBits := encPair (encList N) ModThreeDense.encInput

theorem spread_poly : ComputableInPolyTime (fun s : List Point × Point => spread s.1 s.2)
    (encPair Ps P) Ps := by
  let args := encPair Ps P
  have shifts : ComputableInPolyTime (fun p : Point × Point => entries3.map (shift p.1 p.2))
      (encPair P P) Ps := .of_finite _
  let emit := shifts.comp ((snd args P).prod (fst args P).snd')
  exact (AutarkyProfile.dedup_poly P).comp
    (flatMapWithInput (f := fun (s : List Point × Point) p => entries3.map (shift p s.2)) (fst Ps P) emit)

private theorem pointList_bits {ps : List Point} (bound : ps.length ≤ 9) : (Ps ps).length ≤ 135 := by
  have size (p : Point) : (P p).length ≤ 7 := by
    rw [length_encPair]
    rfl
  exact (length_encList_le P ps (fun p _ => size p)).trans (Nat.mul_le_mul_right _ bound)

theorem image_poly : ComputableInPolyTime (fun p : ModThreeDense.Row × ModThreeDense.Row => image p.1 p.2) RR Ps := by
  let x := fst encRow encRow
  let y := snd encRow encRow
  let columns := (zip E E).comp ((ModThreeDense.rowCoeffs_poly.comp x).prod (ModThreeDense.rowCoeffs_poly.comp y))
  let rhs := ModThreeDense.rowRhs_poly
  have start : ComputableInPolyTime (fun p : Point => [(-p.1,-p.2)]) P Ps := .of_finite _
  let seed := start.comp ((rhs.comp x).prod (rhs.comp y))
  have stateMachine : ComputableInPolyTime (fun t : (Bool × List Point) × Point => spread t.1.2 t.2)
      (encPair (encPair B Ps) P) Ps := spread_poly.comp ((fst (encPair B Ps) P).snd'.prod (snd (encPair B Ps) P))
  exact (foldlWith_spec (step := fun (_ : Bool) => spread) (const false) columns seed stateMachine
    (fun _ _ ps => ps.length ≤ 9) (fun _ => by change 1 ≤ 9; decide)
    (fun _ _ ps c _ _ => spread_small ps c)
    (size := fun _ => 135) (.const 135) (fun _ _ _ _ bound => pointList_bits bound)).1

private theorem forbid_poly : ComputableInPolyTime
    (fun p : (Nat × Nat) × (Bool × Bool) => forbid p.1.1 p.1.2 p.2)
    (encPair (encPair N N) BB) R := by
  let ids := fst (encPair N N) BB
  let phase := snd (encPair N N) BB
  exact cons' (ids.fst'.prod (bool_not.comp phase.fst'))
    (cons' (ids.snd'.prod (bool_not.comp phase.snd')) (const []))

theorem report_poly : ComputableInPolyTime (fun p : Entry × Entry => report p.1 p.2) (encPair W W) C := by
  let args := encPair W W
  let x := fst W W
  let y := snd W W
  let chosen := fst args BB
  let phase := snd args BB
  let im := image_poly.comp (x.snd'.prod y.snd')
  have lift : ComputableInPolyTime point BB P := .of_finite _
  let missing := bool_not.comp (contains (im.comp chosen) (lift.comp phase))
  let forbidden := filterWithInput (test := fun (p : Entry × Entry) b => !(image p.1.2 p.2.2).contains (point b))
    (const (encOut := Phases) phases) missing
  let clause := forbid_poly.comp (((x.fst'.prod y.fst').comp chosen).prod phase)
  let make := mapWithInput (f := fun (p : Entry × Entry) b => forbid p.1.1 p.2.1 b) forbidden clause
  exact (beq x.fst' y.fst').ite' (const []) make

theorem hull_poly : ComputableInPolyTime hull Bank C := by
  let step := report_poly.comp ((fst (encPair Bank W) W).snd'.prod (snd (encPair Bank W) W))
  let inner := flatMapWithInput (f := fun (p : List Entry × Entry) y => report p.2 y) (fst Bank W) step
  exact (AutarkyProfile.dedup_poly R).comp
    (flatMapWithInput (f := fun (b : List Entry) x => b.flatMap (report x)) id' inner)

theorem afterClosure_poly : ComputableInPolyTime afterClosure ProblemBits (encOption Bank) := by
  let wrapped := encPair ProblemBits (encPair B R)
  let updated := restrict_poly.comp ((fst ProblemBits (encPair B R)).prod (snd ProblemBits (encPair B R)).snd')
  let ps := ModThreeDense.Signatures.prepare_poly.comp updated
  let table := Differences.entries_poly.comp ((fst wrapped encTrace).fst'.fst'.prod (snd wrapped encTrace))
  let body := optionMapWithInput (f := fun (p : Problem × (Bool × Clause Nat)) ps => Differences.entries p.1.1 ps) ps table
  exact optionElimWithInput (body := fun (p : Problem) (w : Bool × Clause Nat) =>
    (ModThreeDense.Signatures.prepare (restrict p w.2)).map (Differences.entries p.1))
    close_poly (const none) body

theorem discover_poly : ComputableInPolyTime discover C (encOption Bank) := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) p => afterClosure p)
    prepare_poly (const none) (afterClosure_poly.comp (snd C ProblemBits))).of_enc_eq ?_
  intro f
  unfold discover
  cases prepare f <;> rfl

open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

private abbrev Forms := CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.encForm
private abbrev Plan := encList (encPair N L)

theorem contractRows_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => contractRows p.1 p.2)
    (encPair C C) C := by
  have plan : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => SignedQuotient.buildPlan (p.1,[]))
      (encPair C C) Plan := SignedQuotient.buildPlan_poly.comp
        ((fst C C).prod (const (encOut := Forms) []))
  have rows : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => p.2 ++ p.1) (encPair C C) C :=
    listAppend' (snd C C) (fst C C)
  exact SignedQuotient.contract_poly.comp (plan.prod rows)

theorem contract_poly : ComputableInPolyTime (fun p : List Entry × CNF Nat => contract p.1 p.2) (encPair Bank C) C := by
  have ready : ComputableInPolyTime (fun p : List Entry × CNF Nat => (hull p.1,p.2))
      (encPair Bank C) (encPair C C) := (hull_poly.comp (fst Bank C)).prod (snd Bank C)
  exact (contractRows_poly.comp ready).of_enc_eq (fun _ => rfl)

theorem tryHull_poly (k cap : Nat) : ComputableInPolyTime (tryHull k cap) C (encOption B) := by
  let compressed := contract_poly.comp ((snd C Bank).prod (fst C Bank))
  exact optionElimWithInput (body := fun f bank => Closure.decideCNF k cap (contract bank f)) discover_poly
    (const (some false)) ((Closure.decideCNF_poly k cap).comp compressed)

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C (encOption B) := by
  let accepted := (optionSome B).comp (snd C B)
  refine (optionElimWithInput (body := fun (_ : CNF Nat) answer => some answer)
    (tryHull_poly k cap) (Closure.decideCNF_poly k cap) accepted).of_enc_eq ?_
  intro f
  unfold decideCNF
  cases tryHull k cap f <;> rfl

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull
