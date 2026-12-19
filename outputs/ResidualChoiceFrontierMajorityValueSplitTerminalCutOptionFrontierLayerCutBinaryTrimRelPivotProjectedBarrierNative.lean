import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedBarrier

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

open SignedSharing (Form encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1700000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Q := encQuery
private abbrev S := encPair encCNF encForm
private abbrev V := encList N
private abbrev W := encList B

private theorem mentionTerminals_poly : ComputableInPolyTime mentionTerminals Q Q := by
  let pins := snd encForm E
  let hi := pins.fst'
  let lo := pins.snd'
  let first := hi.prod (hi.prod hi)
  let second := lo.prod (lo.prod lo)
  let extra := cons' first (cons' second (const (encOut := encForm) ([] : Form)))
  exact (listAppend' (fst encForm E) extra).prod pins

theorem padded_poly : ComputableInPolyTime padded Q Q :=
  Pivot.pad_poly.comp mentionTerminals_poly

theorem mixedPins_poly : ComputableInPolyTime mixedPins Q S := by
  let pins := snd encForm E
  let names := cons' pins.fst' (cons' pins.snd' (const (encOut := V) []))
  let units := Separator.PatternGuard.units_poly.comp (names.prod (const (encOut := W) [true,false]))
  exact units.prod (fst encForm E)

theorem hardState_poly : ComputableInPolyTime hardState Q S := by
  let pins := snd encForm E
  exact ((beq pins.fst' pins.snd').ite (const (encOut := S) ([[]],[])) (mixedPins_poly.comp padded_poly))
    |>.of_enc_eq (fun q => by by_cases same : q.2.1 = q.2.2 <;> simp [hardState,same])

theorem hardState_seed_sat {q : Query} (apart : q.2.1 ≠ q.2.2) : (hardState q).1.Satisfiable := by
  rw [hardState,ite_eq_right apart]
  have fixedApart : (padded q).2.2 ≠ (padded q).2.1 := by
    change Pivot.tag q.2.2 0 ≠ Pivot.tag q.2.1 0
    intro same
    exact apart (by unfold Pivot.tag at same; omega)
  refine ⟨fun v => v == (padded q).2.1,mixedPins_eval.mpr ⟨by simp,by simp [fixedApart]⟩⟩

theorem hardState_row_count {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (hardState q).2.length = 22*(q.1.length+2) := by
  rw [hardState,ite_eq_right apart]
  change (Pivot.padRows (mentionTerminals q).1).length = _
  simp [Pivot.padRows_count,mentionTerminals]

def TerminalProblem : Set State := {s | Width s ∧ pick (start s) = none ∧ Sat s}

theorem terminal_reduction : PolyTimeReducible Q S PinnedProblem TerminalProblem :=
  ⟨hardState,hardState_poly,fun q => by
    change Pinned q ↔ Width (hardState q) ∧ pick (start (hardState q)) = none ∧ Sat (hardState q)
    simp [hardState_width,hardState_stops,hardState_exact]⟩

theorem terminal_npHard : NPHard S TerminalProblem :=
  pinned_npHard.trans terminal_reduction

theorem P_eq_NP_of_terminal_solver (ask : State → Bool) (native : ComputableInPolyTime ask S B)
    (correct : ∀ s,Width s → pick (start s) = none → (ask s = true ↔ Sat s))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_pinned_solver (ask ∘ hardState) (native.comp hardState_poly)
    (fun q => (correct (hardState q) (hardState_width q) (hardState_stops q)).trans (hardState_exact q)) enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected
