import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsConnected
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutReduction

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedSharing (Form Triple encForm encTriple)

set_option maxHeartbeats 1250000

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev T := encTriple
private abbrev F := encForm
private abbrev Q := encQuery

theorem shifted_poly : ComputableInPolyTime shifted N N := binary_add' id' (const 4)

private theorem shifted_row_poly : ComputableInPolyTime (Pivot.rename shifted) T T := by
  let r := snd N E
  exact (shifted_poly.comp (fst N E)).prod ((shifted_poly.comp r.fst').prod (shifted_poly.comp r.snd'))

private theorem wire_poly : ComputableInPolyTime wire Q F := by
  let p := snd F E
  have a := shifted_poly.comp p.fst'
  have b := shifted_poly.comp p.snd'
  let z := const (encIn := Q) (encOut := N) 0
  let two := const (encIn := Q) (encOut := N) 2
  let three := const (encIn := Q) (encOut := N) 3
  have x₁ := two.prod (a.prod z)
  have x₂ := a.prod (two.prod z)
  have y₁ := three.prod (b.prod z)
  have y₂ := b.prod (three.prod z)
  exact cons' x₁ (cons' x₂ (cons' y₁ (cons' y₂ (const ([] : Form)))))

private theorem joinNames_poly : ComputableInPolyTime joinNames Q (encList N) :=
  cons' (snd F E).fst' (cons' (snd F E).snd' (Pivot.names_poly.comp (fst F E)))

private theorem tether_poly : ComputableInPolyTime tether N T :=
  (const 1).prod ((const 0).prod shifted_poly)

theorem joined_poly : ComputableInPolyTime joined Q Q := by
  have start := (map shifted_row_poly).comp (fst F E)
  have leaves := (map tether_poly).comp joinNames_poly
  exact (listAppend' (listAppend' start wire_poly) leaves).prod (const (2,3))

def OnePartPinned : Set Query :=
  {q | parts q.1 q.2 = [interiorNames q.1 q.2] ∧ body q.1 (interiorNames q.1 q.2) = q.1 ∧ Pinned q}

theorem joined_reduction : PolyTimeReducible Q Q PinnedProblem OnePartPinned :=
  ⟨joined,joined_poly,fun q => by simp [PinnedProblem,OnePartPinned,joined_single_part,joined_full_body,joined_pinned]⟩

theorem onePart_npHard : NPHard Q OnePartPinned := pinned_npHard.trans joined_reduction

theorem P_eq_NP_of_onePart_solver (solve : Query → Bool) (native : ComputableInPolyTime solve Q encBool)
    (spec : ∀ q,parts q.1 q.2 = [interiorNames q.1 q.2] → body q.1 (interiorNames q.1 q.2) = q.1 →
      (solve q = true ↔ Pinned q))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_pinned_solver (solve ∘ joined) (native.comp joined_poly)
    (fun q => (spec (joined q) (joined_single_part q) (joined_full_body q)).trans (joined_pinned q)) enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports
