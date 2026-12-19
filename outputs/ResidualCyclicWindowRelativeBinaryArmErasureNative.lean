import ResidualCyclicWindowRelativeBinaryArmErasure
import ResidualCyclicWindowRelativeBinaryArmImageNative
import ResidualCyclicWindowRelativeBinarySharedMaskNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 12500
set_option maxHeartbeats 2100000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev O := encOption B

theorem targetNames_poly : ComputableInPolyTime targetNames U Ns := by
  let inc := binary_add' (unary_to_binary.comp (fst U U)) (unary_to_binary.comp (snd U U))
  unfold targetNames
  exact mapWithInput (f := fun k v => k+v) range inc

theorem targetRows_poly : ComputableInPolyTime targetRows U G := by
  let names := cons' (id' (encIn := N)) (const (encOut := Ns) [])
  let make := encAffineEquation_mk_polyTime N names (const (encOut := B) true)
  unfold targetRows
  exact (map make).comp targetNames_poly

attribute [local irreducible] targetRows targetNames AffineRows.project Implication.implies in
theorem saturation_poly : ComputableInPolyTime (fun p : Nat × XORSAT.System => saturation p.1 p.2)
    (encPair U G) B := by
  let k := fst U G
  let g := snd U G
  let hidden := targetNames_poly.comp k
  let withPins := listAppend' g (targetRows_poly.comp k)
  let base := AffineRows.project_poly.comp (g.prod hidden)
  let cut := AffineRows.project_poly.comp (withPins.prod hidden)
  unfold saturation
  exact Implication.implies_poly.comp (base.prod cut)

attribute [local irreducible] board saturation XORSAT.solve in
theorem attempt_poly : ComputableInPolyTime attempt S O := by
  let f := snd G F
  let g := fst G F
  let k := (length_list BatchBinary.encRow).comp f
  let hasShape := f.decide_eq' (board_poly.comp k)
  let checked := saturation_poly.comp (k.prod g)
  let fast := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp g)
  unfold attempt
  simpa only [decide_eq_true_eq,Function.comp_apply] using (hasShape.ite (checked.ite' fast (const none)) (const none))

theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly attempt_poly (SharedMask.solveMixed_poly cap)

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool}
    (old : SharedMask.solveMixed cap s = some b) : solveMixed cap s = some b := by
  unfold solveMixed
  cases h : attempt s with
  | none => exact old
  | some c =>
    have same := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (SharedMask.solveMixed_exact old).symm)
    exact congrArg some same

def imageMask (f : CNF Nat) (bits : Fin (slots (source f)) → Bool) : List Nat :=
  let base := (image f).2
  mask (fixed (GuardImplicationTable.build base) base (Control.assignmentPins bits))

/-- The very same hard image has all distinct ordinary masks from #1952. -/
theorem image_mask_count (f : CNF Nat) :
    Nat.card (Set.range (imageMask f)) = 2^(slots (source f)) := by
  have eq : imageMask f = @Control.armMask (slots (source f)) := by
    funext bits
    unfold imageMask image encode
    simp only [board_eq_arms]
    rfl
  rw [eq,Control.armMask_card]

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (out : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solveMixed_exact out).trans (image_exact f)

theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (solveMixed_poly cap).comp image_poly

theorem P_eq_NP_of_total_entry (cap : Nat) (total : ∀ f,(tryCNF cap f).isSome = true)
    {I : Type} (enc : I ↪ List Bool) : Cslib.Complexity.P enc = NP enc := by
  apply P_eq_NP_of_arm_image_solver (fun s => (solveMixed cap s).getD false)
    (optionGetDWithInput (solveMixed_poly cap) (const false))
  intro f
  have yes := total f
  unfold tryCNF at yes
  cases h : solveMixed cap (image f) with
  | none => simp [h] at yes
  | some b => simpa [h] using solveMixed_exact h

#print axioms saturation_poly
#print axioms solveMixed_poly
#print axioms solveMixed_retains
#print axioms image_mask_count
#print axioms tryCNF_exact
#print axioms tryCNF_poly
#print axioms P_eq_NP_of_total_entry

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage
