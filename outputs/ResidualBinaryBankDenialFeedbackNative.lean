import ResidualBinaryBankDenialFeedbackDecision
import ResidualBinaryBankScopedDenialNative

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input encInput)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1400000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev P := encPair encNat encNat
private abbrev X := encInput
private abbrev G := encPair R R
private abbrev E := encPair R (encList G)
private abbrev Es := encList E
private abbrev Q := encPair R C
private abbrev Slot := encPair Q B
private abbrev S := encList Slot
private abbrev D := encPair Es X
private abbrev O := encOption B

theorem denialPins_poly : ComputableInPolyTime denialPins R C :=
  (map (cons' (id' (encIn := L)) (const []))).comp (map TernaryPairs.opposite_poly)

theorem prepare_poly : ComputableInPolyTime
    (fun p : List Entry × (Nat × Nat) => prepare p.1 p.2) (encPair Es P) S := by
  let K := encPair Es P
  let source := snd K E
  let ends := (fst K E).snd'
  let core := visibleCore_poly.comp (source.snd'.prod ends)
  let pins := denialPins_poly.comp source.fst'
  let row := (source.fst'.prod (listAppend' core pins)).prod (const (encOut := B) false)
  exact mapWithInput
    (f := fun (p : List Entry × (Nat × Nat)) e => ((e.1,visibleCore e.2 p.2 ++ denialPins e.1),false))
    (fst Es P) row

theorem facts_poly : ComputableInPolyTime facts S C :=
  (map (fst Q B).fst').comp (filter (snd Q B))

theorem blocked_poly : ComputableInPolyTime
    (fun p : CNF Nat × Query => blocked p.1 p.2) (encPair C Q) B :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (listAppend' (snd C Q).snd' (fst C Q)))

attribute [local irreducible] blocked facts in
theorem step_poly : ComputableInPolyTime step S S := by
  let K := encPair C S
  let item := snd K Slot
  have check : ComputableInPolyTime (fun p : (CNF Nat × State) × (Query × Bool) => blocked p.1.1 p.2.1)
      (encPair K Slot) B := blocked_poly.comp ((fst K Slot).fst'.prod item.fst')
  let each := item.fst'.prod (bool_or' item.snd' check)
  have run : ComputableInPolyTime (fun p : CNF Nat × State => mark (blocked p.1) p.2) K S :=
    mapWithInput (f := fun (p : CNF Nat × State) (e : Query × Bool) => (e.1,e.2 || blocked p.1 e.1))
      (snd C S) each
  exact run.comp (facts_poly.prod id')

private theorem mark_bits (test : Query → Bool) (s : State) : (S (mark test s)).length = (S s).length := by
  induction s with
  | nil => rfl
  | cons e tail ih =>
    change ((encList Slot) ((e.1,e.2 || test e.1) :: mark test tail)).length = ((encList Slot) (e :: tail)).length
    simp only [encList_cons,List.length_append,length_frame,length_encPair,encBool_apply,List.length_singleton]
    change _ + (S (mark test tail)).length = _ + (S tail).length
    rw [ih]

theorem round_bits (s : State) (n : Nat) : (S (step^[n] s)).length = (S s).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',step,mark_bits,ih]

theorem close_poly : ComputableInPolyTime close S S :=
  iterate (length_list Slot) id' step_poly PolyBounded.self (fun s n _ => (round_bits s n).le)

theorem learned_poly : ComputableInPolyTime
    (fun p : List Entry × (Nat × Nat) => learned p.1 p.2) (encPair Es P) C :=
  facts_poly.comp (close_poly.comp prepare_poly)

theorem banks_poly : ComputableInPolyTime (fun p : List Entry × Input => banks p.1 p.2) D (encList C) := by
  let input := snd Es X
  let base := learned_poly.comp ((fst Es X).prod input.snd')
  let K := encPair C (encList C)
  let append := mapWithInput (f := fun (p : CNF Nat × Banks) b => p.1 ++ b) (snd C (encList C))
    (listAppend' (fst K C).fst' (snd K C))
  exact append.comp (base.prod (JointPivot.pool_poly.comp input))

theorem projectWith_poly : ComputableInPolyTime
    (fun p : List Entry × Input => projectWith p.1 p.2) D (encOption C) :=
  optionMapWithInput (f := fun (p : List Entry × Input) g => finish p.2 g)
    (summary_poly.comp banks_poly) (finish_poly.comp ((fst D C).snd'.prod (snd D C)))

theorem decideWith_poly : ComputableInPolyTime
    (fun p : List Entry × Input => decideWith p.1 p.2) D O := by
  let run := optionElimWithInput (body := fun (_ : List Entry × Input) g => TwoTerminal.finishBinary g)
    projectWith_poly (const (encOut := O) none) (TwoTerminal.finishBinary_poly.comp (snd D C))
  exact run.of_enc_eq (fun p => by unfold decideWith; cases projectWith p.1 p.2 <;> rfl)

attribute [local irreducible] decideWith in
theorem scan_poly : ComputableInPolyTime (fun p : CNF Nat × List Entry => scan p.1 p.2) (encPair C Es) O := by
  let K := encPair C Es
  let data := fst K P
  have args : ComputableInPolyTime (fun p : (CNF Nat × List Entry) × (Nat × Nat) =>
      (p.1.2,(p.1.1,p.2))) (encPair K P) D := data.snd'.prod (data.fst'.prod (snd K P))
  have test : ComputableInPolyTime (fun p : (CNF Nat × List Entry) × (Nat × Nat) =>
      decideWith p.1.2 (p.1.1,p.2)) (encPair K P) O := decideWith_poly.comp args
  exact findSome_poly (encA := P) (encO := B) (offer := fun p u => decideWith p.2 (p.1,u))
    (PairUniversalErase.pairs_poly.comp (fst C Es)) test

attribute [local irreducible] scan cache in
theorem probe_poly : ComputableInPolyTime probe C O := by
  have prep : ComputableInPolyTime (fun f : CNF Nat => (f,cache f)) C (encPair C Es) := id'.prod cache_poly
  have search : ComputableInPolyTime (fun f => scan f (cache f)) C O := scan_poly.comp prep
  unfold probe
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite search (const (encOut := O) none)

theorem solve_poly : ComputableInPolyTime solve C O :=
  BinaryTorsoPath.Mixed.orElse_poly ScopedDenial.solve_poly probe_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Feedback

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryBankHull

set_option maxHeartbeats 1100000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

def probeDenialFeedback (f : ParityCNF) : Option Bool :=
  (reduce f).bind LearnedFrame.ScopedDenial.Feedback.solve

theorem probeDenialFeedback_exact {f : ParityCNF} {b : Bool} (hit : probeDenialFeedback f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  obtain ⟨q,projected,answer⟩ := Option.bind_eq_some_iff.mp hit
  exact (LearnedFrame.ScopedDenial.Feedback.solve_sound answer).trans (reduce_exact projected)

theorem probeDenialFeedback_poly :
    ComputableInPolyTime probeDenialFeedback encParityCNF (encOption encBool) := by
  let run := optionElimWithInput (body := fun (_ : ParityCNF) q => LearnedFrame.ScopedDenial.Feedback.solve q)
    reduce_poly (const (encOut := encOption encBool) none)
    (LearnedFrame.ScopedDenial.Feedback.solve_poly.comp (snd encParityCNF encCNF))
  exact run.of_enc_eq (fun f => by unfold probeDenialFeedback; cases reduce f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
