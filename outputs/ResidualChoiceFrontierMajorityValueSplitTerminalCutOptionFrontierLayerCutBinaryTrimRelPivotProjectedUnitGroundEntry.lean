import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedUnitGroundNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.UnitGround

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encState := encPair encCNF SignedSharing.encForm

def prepare (q : Query) : State := normalize (Projected.normalize q).1

def finish (limit : Nat) (s : State) : State :=
  MixedRegion.core limit (RegionPeel.core limit s)

def run (limit : Nat) (q : Query) : State := finish limit (prepare q)

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  (MixedRegion.answer (run limit q)).orElse (fun _ => MixedRegion.solve limit cap q)

attribute [local irreducible] normalize Projected.normalize RegionPeel.core MixedRegion.core MixedRegion.answer

theorem prepare_width (q : Query) : Width (prepare q) := by
  have width : Width (Projected.normalize q).1 := by
    rw [Projected.normalize]
    exact Projected.core_width (initial_width q)
  exact normalize_width width

theorem prepare_exact (q : Query) : Sat (prepare q) ↔ Pinned q := by
  have width := initial_width q
  have norm : Width (Projected.normalize q).1 := by
    rw [Projected.normalize]
    exact Projected.core_width width
  have old : Sat (Projected.normalize q).1 ↔ Pinned q := by
    rw [Projected.normalize]
    exact (Projected.core_sat width).trans (initial_sat q)
  exact (normalize_sat norm).trans old

theorem finish_width (limit : Nat) {s : State} (width : Width s) : Width (finish limit s) := by
  have inner : Width (RegionPeel.core limit s) := by
    unfold Width
    rw [RegionPeel.core_frame]
    exact width
  exact MixedRegion.core_width limit inner

theorem finish_exact (limit : Nat) {s : State} (width : Width s) : Sat (finish limit s) ↔ Sat s := by
  have inner : Width (RegionPeel.core limit s) := by
    unfold Width
    rw [RegionPeel.core_frame]
    exact width
  exact (MixedRegion.core_sat limit inner).trans (RegionPeel.core_sat limit s)

theorem run_width (limit : Nat) (q : Query) : Width (run limit q) :=
  finish_width limit (prepare_width q)

theorem run_exact (limit : Nat) (q : Query) : Sat (run limit q) ↔ Pinned q :=
  (finish_exact limit (prepare_width q)).trans (prepare_exact q)

theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool} (out : solve limit cap q = some b) :
    b = true ↔ Pinned q := by
  cases prior : MixedRegion.answer (run limit q) with
  | none => exact MixedRegion.solve_sound (by simpa [solve,prior] using out)
  | some val =>
    have same : val = b := by simpa [solve,prior] using out
    subst b
    exact (MixedRegion.answer_sound (run_width limit q) prior).trans (run_exact limit q)

theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool}
    (old : MixedRegion.solve limit cap q = some b) : solve limit cap q = some b := by
  cases prior : MixedRegion.answer (run limit q) with
  | none => simpa [solve,prior] using old
  | some val =>
    have new := (MixedRegion.answer_sound (run_width limit q) prior).trans (run_exact limit q)
    have same := Bool.eq_iff_iff.mpr (new.trans (MixedRegion.solve_sound old).symm)
    simp [solve,prior,same]

theorem prepare_poly : ComputableInPolyTime prepare encQuery encState :=
  normalize_poly.comp Projected.normalize_poly.fst'

theorem finish_poly (limit : Nat) : ComputableInPolyTime (finish limit) encState encState :=
  (MixedRegion.core_poly limit).comp (RegionPeel.core_poly limit)

theorem run_poly (limit : Nat) : ComputableInPolyTime (run limit) encQuery encState :=
  (finish_poly limit).comp prepare_poly

theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) encQuery (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : Query) b => some b)
    (MixedRegion.answer_poly.comp (run_poly limit)) (MixedRegion.solve_poly limit cap)
    ((optionSome encBool).comp (snd encQuery encBool))).of_enc_eq (fun q => by
      cases h : MixedRegion.answer (run limit q) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.UnitGround
