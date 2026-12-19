import ResidualChainResourceTicketPivotProjectionNative
import ResidualChainResourceTicketParityGuardControls

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.PivotProjection.Controls

open Cslib.Logic.PL Cslib.Complexity
open LiveDemand

private abbrev source := Split.Controls.source

private theorem shape (b : Bool) : (source b).IsExactThreeDistinct := by
  apply (EUThreeSAT.syntaxCheck_iff _).mp
  cases b <;> decide +kernel

private theorem small (b : Bool) : (source b).distinctVars.length ≤ 3 := by
  cases b <;> decide +kernel

attribute [local irreducible] inspect in
private theorem observed {cap : Nat} {f : CNF Nat} {b : Bool}
    (got : (inspect cap f).isSome = true) (meaning : b = true ↔ f.Satisfiable) : inspect cap f = some b := by
  cases h : inspect cap f with
  | none => simp [h] at got
  | some a =>
    have same : a = b := Bool.eq_iff_iff.mpr ((inspect_exact h).trans meaning.symm)
    simp [same]

theorem both_recovered {cap : Nat} (enough : 3 ≤ cap) :
    inspect cap (Barrier.raw cap (source false)) = some false ∧
    inspect cap (Barrier.raw cap (source true)) = some true ∧
    inspect cap (ParityGuards.rawGuarded cap (source false)) = some false ∧
    inspect cap (ParityGuards.rawGuarded cap (source true)) = some true := by
  obtain ⟨plainNo,plainYes⟩ := Barrier.Controls.opposite_padded_answers cap
  obtain ⟨_,_,guardNo,guardYes⟩ := ParityGuards.Controls.guards_hide_opposite_answers cap
  refine ⟨observed (padded_small (shape false) ((small false).trans enough)) (by simp [plainNo]),
    observed (padded_small (shape true) ((small true).trans enough)) (by simp [plainYes]),
    observed (guarded_small (shape false) ((small false).trans enough)) (by simp [guardNo]),
    observed (guarded_small (shape true) ((small true).trans enough)) (by simp [guardYes])⟩

private def sameSupport (b : Bool) : CNF Nat := [[(0,true),(1,true)],[(0,false),(1,b)]]

theorem flipped_pair (b : Bool) : SilentPivot.safe (sameSupport b) 0 = !b := by
  cases b <;> decide +kernel

theorem flipped_pair_blocks_extension :
    ¬ ∃ b : Bool,(sameSupport true).eval (LocalWitnessRepair.overwrite (fun _ => false) 0 b) = true := by
  rintro ⟨b,h⟩
  cases b <;> contradiction

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.PivotProjection.Controls
