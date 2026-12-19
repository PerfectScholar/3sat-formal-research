import ResidualBinaryBankScopedExchangeFrame
import ResidualBinaryBankScopedAffineNative

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SharedAffineDenialReplay (encBook encCut)
open PairProjection (Input encInput)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1450000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev A := encAffineEquation N
private abbrev F := XORSAT.encoding
private abbrev I := encPair F C
private abbrev W := encPair I C
private abbrev Q := encPair R C
private abbrev Slot := encPair Q B
private abbrev S := encList Slot
private abbrev E := encPair R (encList (encPair R R))
private abbrev Es := encList E
private abbrev SharedCode := encPair Es F
private abbrev P := encPair N N
private abbrev X := encInput
private abbrev D := encPair SharedCode X
private abbrev O := encOption B

theorem zeroLabel_poly : ComputableInPolyTime zeroLabel N A :=
  encAffineEquation_mk_polyTime N (cons' id' (cons' id' (const []))) (const false)

theorem prepare_poly : ComputableInPolyTime (fun p : XORSAT.System × CNF Nat => prepare p.1 p.2) I I := by
  let source := snd F C
  let labels := (map zeroLabel_poly).comp ((CNF.computableInPolyTime_distinctVars N).comp source)
  exact (listAppend' (fst F C) labels).prod source

theorem board_poly : ComputableInPolyTime (fun p : Plan × CNF Nat => board p.1 p.2) (encPair W C) F := by
  let plan := fst W C
  let ordinary := listAppend' plan.snd' (snd W C)
  exact listAppend' plan.fst'.fst' (AffineFrameConsequences.hull_poly.comp ordinary)

theorem step_poly : ComputableInPolyTime (fun p : Plan × CNF Nat => step p.1 p.2) (encPair W C) C := by
  let U := encPair encBook encCut
  let K := encPair U (encPair C C)
  let T := encPair K R
  have start : ComputableInPolyTime (fun b : SharedAffineDenialReplay.Book => (b,SharedAffineDenialReplay.condition b []))
      encBook U := id'.prod (SharedAffineDenialReplay.condition_poly.comp (id'.prod (const [])))
  let p := fst K R
  let r := snd K R
  let denied := bool_not.comp (SharedAffineDenialReplay.survives_poly.comp
    (p.fst'.fst'.prod (p.fst'.snd'.prod r)))
  have filterRows : ComputableInPolyTime (fun p : (SharedAffineDenialReplay.Book × SharedAffineDenialReplay.Cut) ×
      (CNF Nat × CNF Nat) => p.2.1.filter fun r => p.2.2.contains r || !SharedAffineDenialReplay.survives p.1.1 p.1.2 r) K C :=
    filterWithInput (test := fun (p : (SharedAffineDenialReplay.Book × SharedAffineDenialReplay.Cut) ×
      (CNF Nat × CNF Nat)) r => p.2.2.contains r || !SharedAffineDenialReplay.survives p.1.1 p.1.2 r)
      (snd U (encPair C C)).fst' (bool_or' (contains p.snd'.snd' r) denied)
  let args := ((start.comp SharedAffineDenialReplay.build_poly).comp board_poly).prod
    ((fst W C).fst'.snd'.prod (snd W C))
  exact filterRows.comp args

theorem close_poly : ComputableInPolyTime close W C := by
  let catalogue := (fst I C).snd'
  exact iterateWith (par := id) (step := step) (id' (encIn := W)) ((length_list R).comp catalogue)
    (const []) step_poly catalogue.polyBounded_length (fun p n _ => length_encList_sublist R (rounds_bounded p n))

theorem refutes_poly : ComputableInPolyTime refutes W B := contains close_poly (const [])

theorem pool_poly : ComputableInPolyTime pool Es C := map (fst R (encList (encPair R R)))

theorem extend_poly : ComputableInPolyTime
    (fun p : Interface × (CNF Nat × Feedback.State) => extend p.1 p.2.1 p.2.2) (encPair I (encPair C S)) C := by
  let K := encPair I (encPair C S)
  let input := fst K Slot
  let slot := snd K Slot
  let prior := input.snd'.fst'
  let dead := refutes_poly.comp (input.fst'.prod (listAppend' slot.fst'.snd' prior))
  let novel := bool_not.comp (contains prior slot.fst'.fst')
  let filtered := filterWithInput (test := fun (p : Interface × (CNF Nat × Feedback.State)) (e : Feedback.Query × Bool) =>
      !p.2.1.contains e.1.1 && refutes (p.1,e.1.2 ++ p.2.1)) (snd I (encPair C S)).snd' (bool_and' novel dead)
  let found := (map (fst Q B).fst').comp filtered
  exact listAppend' (snd I (encPair C S)).fst' found

theorem frame_poly : ComputableInPolyTime
    (fun p : Shared × (Nat × Nat) => frame p.1 p.2) (encPair SharedCode P) C := by
  let src := fst SharedCode P
  let ends := snd SharedCode P
  let sys := exteriorSystem_poly.comp (src.snd'.prod ends)
  let intake := prepare_poly.comp (sys.prod (pool_poly.comp src.fst'))
  let queries := Feedback.prepare_poly.comp (src.fst'.prod ends)
  exact extend_poly.comp (intake.prod (Affine.frame_poly.prod queries))

theorem banks_poly : ComputableInPolyTime (fun p : Shared × Input => banks p.1 p.2) D (encList C) := by
  let input := snd SharedCode X
  let base := frame_poly.comp ((fst SharedCode X).prod input.snd')
  let K := encPair C (encList C)
  let append := mapWithInput (f := fun (p : CNF Nat × Banks) b => p.1 ++ b) (snd C (encList C))
    (listAppend' (fst K C).fst' (snd K C))
  exact append.comp (base.prod (JointPivot.pool_poly.comp input))

theorem projectWith_poly : ComputableInPolyTime
    (fun p : Shared × Input => projectWith p.1 p.2) D (encOption C) :=
  optionMapWithInput (f := fun (p : Shared × Input) g => finish p.2 g)
    (summary_poly.comp banks_poly) (finish_poly.comp ((fst D C).snd'.prod (snd D C)))

theorem decideWith_poly : ComputableInPolyTime
    (fun p : Shared × Input => decideWith p.1 p.2) D O := by
  let run := optionElimWithInput (body := fun (_ : Shared × Input) g => TwoTerminal.finishBinary g)
    projectWith_poly (const (encOut := O) none) (TwoTerminal.finishBinary_poly.comp (snd D C))
  exact run.of_enc_eq (fun p => by unfold decideWith; cases projectWith p.1 p.2 <;> rfl)

attribute [local irreducible] decideWith in
theorem scan_poly : ComputableInPolyTime (fun p : CNF Nat × Shared => scan p.1 p.2) (encPair C SharedCode) O := by
  let K := encPair C SharedCode
  let data := fst K P
  have args : ComputableInPolyTime (fun p : (CNF Nat × Shared) × (Nat × Nat) =>
      (p.1.2,(p.1.1,p.2))) (encPair K P) D := data.snd'.prod (data.fst'.prod (snd K P))
  have test : ComputableInPolyTime (fun p : (CNF Nat × Shared) × (Nat × Nat) =>
      decideWith p.1.2 (p.1.1,p.2)) (encPair K P) O := decideWith_poly.comp args
  exact findSome_poly (encA := P) (encO := B) (offer := fun p u => decideWith p.2 (p.1,u))
    (PairUniversalErase.pairs_poly.comp (fst C SharedCode)) test

attribute [local irreducible] scan cache in
theorem probe_poly : ComputableInPolyTime probe C O := by
  have prep : ComputableInPolyTime (fun f : CNF Nat => (f,book f)) C (encPair C SharedCode) :=
    id'.prod (cache_poly.prod AffineCertificate.extract_poly)
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite (scan_poly.comp prep) (const none)

theorem solve_poly : ComputableInPolyTime solve C O := BinaryTorsoPath.Mixed.orElse_poly Affine.solve_poly probe_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryBankHull

set_option maxHeartbeats 1150000
attribute [local irreducible] ComputableInPolyTime

def probeScopedExchange (f : ParityCNF) : Option Bool := (reduce f).bind LearnedFrame.ScopedDenial.Affine.Exchange.solve

theorem probeScopedExchange_exact {f : ParityCNF} {b : Bool} (hit : probeScopedExchange f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  obtain ⟨q,projected,answer⟩ := Option.bind_eq_some_iff.mp hit
  exact (LearnedFrame.ScopedDenial.Affine.Exchange.solve_sound answer).trans (reduce_exact projected)

theorem probeScopedExchange_poly :
    ComputableInPolyTime probeScopedExchange encParityCNF (encOption encBool) := by
  let run := optionElimWithInput (body := fun (_ : ParityCNF) q => LearnedFrame.ScopedDenial.Affine.Exchange.solve q)
    reduce_poly (const (encOut := encOption encBool) none)
    (LearnedFrame.ScopedDenial.Affine.Exchange.solve_poly.comp (snd encParityCNF encCNF))
  exact run.of_enc_eq (fun f => by unfold probeScopedExchange; cases reduce f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
