import ResidualChoiceCapacityTransversal
import ResidualSemanticSupportChoiceMatchingNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

namespace CanonicalResidual.ChoiceCapacity

open Turing.MultiTapeTM ComputableInPolyTime

variable {A C : Type} [DecidableEq C]

abbrev encTargets (ea : A ↪ List Bool) : Targets A ↪ List Bool := encList (encPair encUnary ea)
abbrev encRepairInput (ea : A ↪ List Bool) : Targets A × List A ↪ List Bool :=
  encPair (encTargets ea) (encList ea)

private theorem step_poly {ea : A ↪ List Bool} {ec : C ↪ List Bool} {color : A → C}
    (colorPoly : ComputableInPolyTime color ea ec) :
    ComputableInPolyTime (fun p : Targets A × List A => step color p.1 p.2) (encRepairInput ea) (encList ea) := by
  let et := encTargets ea
  let ex := encList ea
  let ef := encPair encUnary ea
  let er := encRepairInput ea
  let xs := snd et ex
  let arg := fst er ef
  let entry := snd er ef
  have colors := (ComputableInPolyTime.map colorPoly).comp arg.snd'
  have colored := colorPoly.comp entry.snd'
  have scan := findWithInput (test := fun (p : Targets A × List A) e => missing color p.2 e)
    (fst et ex) (bool_not.comp (contains colors colored))
  have update := listSetWithInput ea arg.snd' entry.fst' entry.snd'
  have result := scan.optionElimWithInput (body := fun p e => p.2.set e.1 e.2) xs update
  exact result.of_enc_eq (fun p => by unfold step; cases p.1.find? (missing color p.2) <;> rfl)

private theorem set_growth (ea : A ↪ List Bool) (xs : List A) (i : Nat) (a : A) :
    (encList ea (xs.set i a)).length ≤ (encList ea xs).length + (2 * (ea a).length + 1) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.set_cons_zero,encList_cons,List.length_append,length_frame]; omega
    | succ i =>
      simp only [List.set_cons_succ,encList_cons,List.length_append,length_frame]
      have := ih i
      omega

private theorem step_growth (ea : A ↪ List Bool) (color : A → C) (p : Targets A × List A) (xs : List A) :
    (encList ea (step color p.1 xs)).length ≤ (encList ea xs).length + (2 * (encRepairInput ea p).length + 1) := by
  unfold step
  split
  · omega
  · rename_i e eq
    have inside := List.mem_of_find?_eq_some eq
    have fromInput := length_le_encList_of_mem (encPair encUnary ea) inside
    have growth := set_growth ea xs e.1 e.2
    simp only [encRepairInput,encTargets,length_encPair] at fromInput ⊢
    omega

/-- Charges scanning, all color comparisons, list replacement, and every iteration. -/
theorem repair_poly {ea : A ↪ List Bool} {ec : C ↪ List Bool} {color : A → C}
    (colorPoly : ComputableInPolyTime color ea ec) :
    ComputableInPolyTime (fun p : Targets A × List A => repair color p.1 p.2)
      (encRepairInput ea) (encList ea) := by
  let et := encTargets ea
  let ex := encList ea
  let er := encRepairInput ea
  have count := (length_list (encPair encUnary ea)).comp (fst et ex)
  have stepper := (step_poly colorPoly).comp ((fst er ex).fst'.prod (snd er ex))
  have inputSize : PolyBounded (fun p => (er p).length) (fun p => (er p).length) := .self
  have growth := ((PolyBounded.const 2).mul inputSize).add (.const 1)
  exact iterateWithInput_of_bounded_growth count (snd et ex) stepper ⟨growth,step_growth ea color⟩

namespace Transversal

open ConflictTransversal

private abbrev encColor := encSum encNat encVertex
abbrev encOptionLabel : OptionLabel ↪ List Bool := encPair encVertex encColor

theorem repair_option_poly :
    ComputableInPolyTime (fun p : Targets OptionLabel × List OptionLabel => repair Prod.snd p.1 p.2)
      (encRepairInput encOptionLabel) (encList encOptionLabel) :=
  repair_poly (snd encVertex encColor)

end Transversal

end CanonicalResidual.ChoiceCapacity
