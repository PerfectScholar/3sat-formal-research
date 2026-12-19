import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedUnitGroundEntry
import ResidualBinaryBasis

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.BoardBasis

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1200000

abbrev encState := UnitGround.encState

def compact (s : State) : State := (BinaryBasis.reduce s.1,s.2)

theorem compact_exact {s : State} (width : Width s) (a : Nat → Bool) :
    Model (compact s) a ↔ Model s a := by
  unfold Model compact
  rw [BinaryBasis.reduce_eval _ width a]

theorem compact_sat {s : State} (width : Width s) : Sat (compact s) ↔ Sat s :=
  exists_congr (compact_exact width)

theorem compact_width {s : State} (width : Width s) : Width (compact s) :=
  fun c used => width c ((BinaryBasis.reduce_sublist s.1).subset used)

theorem compact_rows (s : State) : (compact s).2 = s.2 := rfl

theorem compact_geometry (s : State) :
    (MixedRegion.geometry (compact s)).Sublist (MixedRegion.geometry s) := by
  unfold MixedRegion.geometry compact
  exact ((BinaryBasis.reduce_sublist s.1).flatMap MixedRegion.edges).append_left s.2

theorem compact_poly : ComputableInPolyTime compact encState encState :=
  (BinaryBasis.reduce_poly.comp (fst encCNF SignedSharing.encForm)).prod (snd encCNF SignedSharing.encForm)

def run (limit : Nat) (q : Query) : State := UnitGround.finish limit (compact (UnitGround.prepare q))

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  (MixedRegion.answer (run limit q)).orElse (fun _ => UnitGround.solve limit cap q)

attribute [local irreducible] compact UnitGround.finish MixedRegion.answer

theorem run_width (limit : Nat) (q : Query) : Width (run limit q) :=
  UnitGround.finish_width limit (compact_width (UnitGround.prepare_width q))

theorem run_exact (limit : Nat) (q : Query) : Sat (run limit q) ↔ Pinned q :=
  (UnitGround.finish_exact limit (compact_width (UnitGround.prepare_width q))).trans
    ((compact_sat (UnitGround.prepare_width q)).trans (UnitGround.prepare_exact q))

theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool}
    (out : solve limit cap q = some b) : b = true ↔ Pinned q := by
  cases prior : MixedRegion.answer (run limit q) with
  | none => exact UnitGround.solve_sound (by simpa [solve,prior] using out)
  | some val =>
    have same : val = b := by simpa [solve,prior] using out
    subst b
    exact (MixedRegion.answer_sound (run_width limit q) prior).trans (run_exact limit q)

theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool}
    (old : UnitGround.solve limit cap q = some b) : solve limit cap q = some b := by
  cases prior : MixedRegion.answer (run limit q) with
  | none => simpa [solve,prior] using old
  | some val =>
    have exactness := (MixedRegion.answer_sound (run_width limit q) prior).trans (run_exact limit q)
    have same := Bool.eq_iff_iff.mpr (exactness.trans (UnitGround.solve_sound old).symm)
    simp [solve,prior,same]

theorem run_poly (limit : Nat) : ComputableInPolyTime (run limit) encQuery encState :=
  (UnitGround.finish_poly limit).comp (compact_poly.comp UnitGround.prepare_poly)

theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) encQuery (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : Query) b => some b)
    (MixedRegion.answer_poly.comp (run_poly limit)) (UnitGround.solve_poly limit cap)
    ((optionSome encBool).comp (snd encQuery encBool))).of_enc_eq (fun q => by
      cases h : MixedRegion.answer (run limit q) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.BoardBasis
