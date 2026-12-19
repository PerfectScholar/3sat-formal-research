import ResidualCNFParityEliminationMatchingComponentHall

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.AffineAbsorption (State)
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport

set_option maxHeartbeats 3600000
set_option maxRecDepth 12300
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev V := encPair encUnary BatchBinary.encLit
private abbrev Vs := encList V
private abbrev Q := encPair V V
private abbrev Qs := encList Q
private abbrev Ds := encList (encPair R encUnary)
private abbrev S := encPair XORSAT.encoding C
private abbrev P := encParityCNF
private abbrev O := encOption B

theorem respectsConflicts_poly : ComputableInPolyTime
    (fun p : CNF Nat × List ChoiceMatching.Tag => respectsConflicts p.1 p.2) (encPair C Qs) B := by
  let K := encPair C Qs
  let outer := fst (encPair K Q) Q
  let a := outer.snd'
  let b := snd (encPair K Q) Q
  let denied := ChoiceMatching.conflict_poly.comp ((outer.fst'.fst'.prod a.fst').prod b.fst')
  let test := bool_or' (bool_not.comp denied) (beq a.snd' b.snd')
  let inner := allWithInput (test := fun (p : (CNF Nat × List ChoiceMatching.Tag) × ChoiceMatching.Tag)
      (q : ChoiceMatching.Tag) =>
    !ChoiceMatching.conflict p.1.1 p.2.1 q.1 || (p.2.2 == q.2))
    (fst K Q).snd' test
  exact allWithInput (snd C Qs) inner

theorem positiveAttempt_poly : ComputableInPolyTime positiveAttempt S O := by
  let table := snd XORSAT.encoding C
  let rows := (zipIdx R).comp choices_poly
  let marked := ChoiceMatching.tags_poly.comp (table.prod (ChoicePair.options_poly.comp rows))
  let preserves := respectsConflicts_poly.comp (table.prod marked)
  let matching := ChoiceMatching.decideMatch_poly.comp (ChoiceMatching.lists_poly.comp (marked.prod rows))
  exact (bool_and' preserves matching).ite (const (some true)) (const none)

theorem componentProbe_poly : ComputableInPolyTime componentProbe P O := by
  let tryBoard := ready_poly.ite positiveAttempt_poly (const (encOut := O) none)
  exact shapeCheck_poly.ite (tryBoard.comp Fundamental.prepare_poly) (const none)

def runWithComponents (k : Nat) (f : ParityCNF) : Option Bool :=
  (specialize f).orElse fun _ => (componentProbe f).orElse fun _ => ConditionalHull.Pair.run k f

theorem runWithComponents_poly (k : Nat) : ComputableInPolyTime (runWithComponents k) P O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly specialize_poly
    (CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly componentProbe_poly (ConditionalHull.Pair.run_poly k))

theorem runWithComponents_exact {k : Nat} {f : ParityCNF} {b : Bool}
    (hit : runWithComponents k f = some b) : b = true ↔ ∃ a,parityEval f a = true := by
  cases first : specialize f with
  | some result => exact specialize_exact (by simpa [runWithComponents,first] using hit)
  | none =>
    cases ho : componentProbe f with
    | some result =>
      have certified := componentProbe_sound (show componentProbe f = some b by
        simpa [runWithComponents,first,ho] using hit)
      exact ⟨fun _ => certified.2,fun _ => certified.1⟩
    | none =>
      apply ConditionalHull.Pair.run_exact
      simpa [runWithComponents,first,ho] using hit

theorem runWithComponents_extends {k : Nat} {f : ParityCNF} {b : Bool} (old : run k f = some b) :
    runWithComponents k f = some b := by
  cases first : specialize f with
  | some result => simpa [run,runWithComponents,first] using old
  | none =>
    cases next : componentProbe f with
    | none => simpa [run,runWithComponents,first,next] using old
    | some result =>
      have claim := componentProbe_sound next
      have oldYes := (run_exact old).mpr claim.2
      simp [runWithComponents,first,next,claim.1,oldYes]

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded
