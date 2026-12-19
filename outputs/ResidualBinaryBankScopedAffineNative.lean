import ResidualBinaryBankScopedAffineDecision
import ResidualBinaryBankDenialFeedbackNative

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input encInput)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1450000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev P := encPair encNat encNat
private abbrev X := encInput
private abbrev G := encPair R R
private abbrev E := encPair R (encList G)
private abbrev Es := encList E
private abbrev A := encAffineEquation encNat
private abbrev F := XORSAT.encoding
private abbrev SharedCode := encPair Es F
private abbrev Q := encPair R C
private abbrev Slot := encPair Q B
private abbrev S := encList Slot
private abbrev D := encPair SharedCode X
private abbrev O := encOption B

theorem touchesEquation_poly : ComputableInPolyTime
    (fun p : (Nat × Nat) × AffineEquation Nat => touchesEquation p.1 p.2) (encPair P A) B := by
  let K := encPair P A
  let ends := (fst K encNat).fst'
  let v := snd K encNat
  exact anyWithInput (test := fun (p : (Nat × Nat) × AffineEquation Nat) v => v == p.1.1 || v == p.1.2)
    (encAffineEquation_vars_polyTime encNat (snd P A)) (bool_or' (beq v ends.fst') (beq v ends.snd'))

theorem exteriorSystem_poly : ComputableInPolyTime
    (fun p : XORSAT.System × (Nat × Nat) => exteriorSystem p.1 p.2) (encPair F P) F := by
  let K := encPair F P
  let args := (fst K A).snd'.prod (snd K A)
  exact filterWithInput (test := fun (p : XORSAT.System × (Nat × Nat)) e => !touchesEquation p.2 e)
    (fst F P) (bool_not.comp (touchesEquation_poly.comp args))

theorem mixedSystem_poly : ComputableInPolyTime
    (fun p : XORSAT.System × Feedback.Query => mixedSystem p.1 p.2) (encPair F Q) F :=
  listAppend' (fst F Q) (AffineFrameConsequences.hull_poly.comp (snd F Q).snd')

theorem mixedDenied_poly : ComputableInPolyTime
    (fun p : XORSAT.System × Feedback.Query => mixedDenied p.1 p.2) (encPair F Q) B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp mixedSystem_poly)

theorem seed_poly : ComputableInPolyTime
    (fun p : Shared × (Nat × Nat) => seed p.1.1 p.1.2 p.2) (encPair SharedCode P) S := by
  let K := encPair F S
  let item := snd K Slot
  have denied : ComputableInPolyTime (fun p : (XORSAT.System × Feedback.State) × (Feedback.Query × Bool) =>
      mixedDenied p.1.1 p.2.1) (encPair K Slot) B := mixedDenied_poly.comp ((fst K Slot).fst'.prod item.fst')
  let each := item.fst'.prod (bool_or' item.snd' denied)
  have run : ComputableInPolyTime (fun p : XORSAT.System × Feedback.State => Feedback.mark (mixedDenied p.1) p.2) K S :=
    mapWithInput (f := fun (p : XORSAT.System × Feedback.State) (e : Feedback.Query × Bool) =>
      (e.1,e.2 || mixedDenied p.1 e.1)) (snd F S) each
  let p := fst SharedCode P
  let ends := snd SharedCode P
  exact run.comp ((exteriorSystem_poly.comp (p.snd'.prod ends)).prod (Feedback.prepare_poly.comp (p.fst'.prod ends)))

theorem frame_poly : ComputableInPolyTime
    (fun p : Shared × (Nat × Nat) => frame p.1.1 p.1.2 p.2) (encPair SharedCode P) C :=
  Feedback.facts_poly.comp (Feedback.close_poly.comp seed_poly)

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
theorem probeWith_poly : ComputableInPolyTime (fun p : CNF Nat × XORSAT.System => probeWith p.1 p.2) (encPair C F) O := by
  let input := fst C F
  let sys := snd C F
  have make : ComputableInPolyTime (fun p : CNF Nat × XORSAT.System => (p.1,(cache p.1,p.2)))
      (encPair C F) (encPair C SharedCode) := input.prod ((cache_poly.comp input).prod sys)
  have test := EUThreeSAT.computableInPolyTime_syntaxCheck.comp input
  have search := scan_poly.comp make
  have bad := bool_not.comp (XORSAT.computableInPolyTime_solve.comp sys)
  exact bad.ite (const (some false)) (test.ite search (const none))

theorem probe_poly : ComputableInPolyTime probe C O := probeWith_poly.comp (id'.prod AffineCertificate.extract_poly)

theorem solve_poly : ComputableInPolyTime solve C O := BinaryTorsoPath.Mixed.orElse_poly probe_poly Feedback.solve_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryBankHull

set_option maxHeartbeats 1150000
attribute [local irreducible] ComputableInPolyTime

def probeScopedAffine (f : ParityCNF) : Option Bool := (reduce f).bind LearnedFrame.ScopedDenial.Affine.solve

theorem probeScopedAffine_exact {f : ParityCNF} {b : Bool} (hit : probeScopedAffine f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  obtain ⟨q,projected,answer⟩ := Option.bind_eq_some_iff.mp hit
  exact (LearnedFrame.ScopedDenial.Affine.solve_sound answer).trans (reduce_exact projected)

theorem probeScopedAffine_poly : ComputableInPolyTime probeScopedAffine encParityCNF (encOption encBool) := by
  let run := optionElimWithInput (body := fun (_ : ParityCNF) q => LearnedFrame.ScopedDenial.Affine.solve q)
    reduce_poly (const (encOut := encOption encBool) none)
    (LearnedFrame.ScopedDenial.Affine.solve_poly.comp (snd encParityCNF encCNF))
  exact run.of_enc_eq (fun f => by unfold probeScopedAffine; cases reduce f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
