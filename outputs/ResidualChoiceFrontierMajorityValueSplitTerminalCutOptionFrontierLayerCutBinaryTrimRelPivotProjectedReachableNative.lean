import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedReachableContrast
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedRunNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.Reachable

open SignedSharing (Form encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1950000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Q := encQuery
private abbrev S := encPair encCNF encForm

theorem image_poly : ComputableInPolyTime image Q Q := by
  let full := padded_poly.comp IncidentEquality.LinearImage.transform_poly
  let ends := full.snd'
  let pinnedHigh := ends.fst'.prod (const (encOut := E) (7,7))
  let pinnedLow := ends.snd'.prod (const (encOut := E) (15,15))
  let appendRows := cons' pinnedHigh (cons' pinnedLow (const (encOut := encForm) ([] : Form)))
  exact (listAppend' full.fst' appendRows).prod (const (encOut := E) (7,15))

theorem image_size (q : Query) : (image q).1.length = 22*(19*q.1.length+2)+2 := by
  change ((payload q).1 ++ fixingRows q).length = _
  rw [List.length_append]
  change (Pivot.padRows (mentionTerminals (IncidentEquality.LinearImage.transform q)).1).length+2 = _
  rw [Pivot.padRows_count]
  simp [mentionTerminals,IncidentEquality.LinearImage.transform,IncidentEquality.LinearImage.expanded_size]

theorem normalize_image_poly :
    ComputableInPolyTime (fun q => (normalize (image q)).1) Q S :=
  normalize_poly.fst'.comp image_poly

theorem normalize_image_exact (q : Query) : Sat (normalize (image q)).1 ↔ Pinned q :=
  (core_sat (initial_width (image q))).trans ((initial_sat (image q)).trans (image_pinned q))

def Live (s : State) : Prop :=
  (∃ request : Query,s = (normalize request).1) ∧ s.2 ≠ [] ∧ s.1.Satisfiable

def LiveProblem : Set State := {s | Live s ∧ Sat s}

theorem normalize_image_live {q : Query} (apart : q.2.1 ≠ q.2.2) :
    Live (normalize (image q)).1 :=
  ⟨⟨image q,rfl⟩,normalized_nonempty apart,normalized_board_sat apart⟩

private def noQuery : Query := ([(0,1,1)],0,1)

private theorem noQuery_false : ¬ Pinned noQuery := by
  rintro ⟨a,model,hi,lo⟩
  have row := model (0,1,1) (by simp [noQuery])
  change a 0 = true at hi
  change a 1 = false at lo
  change a 0 = a 1 ∨ a 0 = a 1 at row
  simp [hi,lo] at row

def distinctInput (q : Query) : Query := if q.2.1 == q.2.2 then noQuery else q

theorem distinctInput_apart (q : Query) : (distinctInput q).2.1 ≠ (distinctInput q).2.2 := by
  by_cases same : q.2.1 = q.2.2
  · simp [distinctInput,same,noQuery]
  · simp [distinctInput,same]

theorem distinctInput_exact (q : Query) : Pinned (distinctInput q) ↔ Pinned q := by
  by_cases same : q.2.1 = q.2.2
  · have impossible : ¬ Pinned q := by
      rintro ⟨a,_,hi,lo⟩
      rw [same] at hi
      exact Bool.noConfusion (hi.symm.trans lo)
    simp [distinctInput,same,noQuery_false,impossible]
  · simp [distinctInput,same]

private theorem distinctInput_poly : ComputableInPolyTime distinctInput Q Q := by
  let pins := snd encForm E
  exact (beq pins.fst' pins.snd').ite (const noQuery) id'

def reductionOutput (q : Query) : State := (normalize (image (distinctInput q))).1

theorem reductionOutput_live (q : Query) : Live (reductionOutput q) :=
  normalize_image_live (distinctInput_apart q)

theorem reductionOutput_exact (q : Query) : Sat (reductionOutput q) ↔ Pinned q :=
  (normalize_image_exact (distinctInput q)).trans (distinctInput_exact q)

theorem reductionOutput_poly : ComputableInPolyTime reductionOutput Q S :=
  normalize_image_poly.comp distinctInput_poly

theorem live_reduction : PolyTimeReducible Q S PinnedProblem LiveProblem :=
  ⟨reductionOutput,reductionOutput_poly,fun q => by
    change Pinned q ↔ Live (reductionOutput q) ∧ Sat (reductionOutput q)
    rw [and_iff_right (reductionOutput_live q),reductionOutput_exact]⟩

theorem live_npHard : NPHard S LiveProblem := pinned_npHard.trans live_reduction

theorem P_eq_NP_of_live_solver (decideLive : State → Bool)
    (native : ComputableInPolyTime decideLive S B)
    (correct : ∀ s,Live s → (decideLive s = true ↔ Sat s))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_pinned_solver (decideLive ∘ reductionOutput) (native.comp reductionOutput_poly)
    (fun q => (correct _ (reductionOutput_live q)).trans (reductionOutput_exact q)) enc

theorem fallback_on_image {q : Query} (apart : q.2.1 ≠ q.2.2) (cap : Nat) :
    Projected.solve cap (image q) = RelPivot.solve cap (image q) := by
  rcases h : (normalize (image q)).1.2 with _ | ⟨r,rs⟩
  · exact (normalized_nonempty apart h).elim
  · simp [Projected.solve,h]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.Reachable
