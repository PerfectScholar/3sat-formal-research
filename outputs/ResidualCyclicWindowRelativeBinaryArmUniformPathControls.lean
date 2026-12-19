import ResidualCyclicWindowRelativeBinaryArmUniformPathWitness

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 2300000
set_option maxRecDepth 13000

theorem encoded_width (f : CNF Nat) : ∀ e ∈ (image f).1,e.vars.length ≤ 3 := by
  intro e he
  change e ∈ rows (ArmImage.source f) at he
  unfold rows at he
  dsimp only at he
  rcases List.mem_append.mp he with low | rest
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp low
    simp [pin]
  · rcases List.mem_cons.mp rest with rfl | rest
    · simp [pin]
    rcases List.mem_cons.mp rest with rfl | rest
    · simp [differ]
    rcases List.mem_cons.mp rest with rfl | rest
    · simp [wire]
    obtain ⟨⟨r,i⟩,_,contains⟩ := List.mem_flatMap.mp rest
    obtain ⟨j,_,hits⟩ := List.mem_flatMap.mp contains
    rcases List.mem_pair.mp hits with rfl | rfl
    · unfold guardLink
      split <;> simp [pin]
    · simp [wire]

theorem encoded_arm_count (f : CNF Nat) : (image f).2.length = 4*(ArmImage.source f).length+3 := by
  simp [image,encode,board,size,pad,slot,start]
  omega

def fixture (align : Bool) : CNF Nat := [[(42,true)],[(42,align)]]

theorem aligned_nonuniform : image (fixture true) ∈ Nonuniform := by
  change ¬ Uniform (image (fixture true))
  rw [image_uniform_exact]
  exact fun no => no ⟨by decide +kernel,⟨fun _ => true,by decide +kernel⟩⟩

theorem opposed_uniform : Uniform (image (fixture false)) := by
  apply (image_uniform_exact _).mpr
  rintro ⟨_,a,holds⟩
  cases h : a 42 <;> simp [fixture,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at holds

theorem both_images_sat (align : Bool) : Satisfiable (image (fixture align)) := by
  apply (decideImageSat_exact _).mp
  cases align <;> decide +kernel

theorem aligned_image_has_failed_fibre_and_model :
    Satisfiable (image (fixture true)) ∧ image (fixture true) ∈ Nonuniform :=
  ⟨both_images_sat true,aligned_nonuniform⟩

#eval ([true,false] : List Bool).map fun align =>
  let f := fixture align
  let s := image f
  let direct := ArmImage.source f
  let z (i : Nat) := i == direct.length+1
  let proofNames (value : Bool) := (names s).filter (paint direct z (baseline direct (fun _ => value)))
  (align,s.2.length,decideImageSat f,certificate (s,proofNames false),certificate (s,proofNames true))

#eval let tautology : CNF Nat := [[(42,true),(42,false)]]
  (decideImageSat tautology,decideImageSat ([] : CNF Nat))

#print axioms encoded_width
#print axioms encoded_arm_count
#print axioms aligned_nonuniform
#print axioms opposed_uniform
#print axioms both_images_sat
#print axioms aligned_image_has_failed_fibre_and_model

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath.Controls
