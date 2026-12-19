import ResidualDenseSwitchExact

namespace CanonicalResidual.DenseSwitchRecovery

open Cslib.Logic.PL
open DenseRecovery (View)

private def x : Nat := 2^80
private def y : Nat := 2^96
private def z : Nat := 2^112

private def source : CNF Nat := [[(x,true),(y,false),(z,true)]]
private def rename (v : Nat) : Nat := 97*v+123
private def renamed : CNF Nat := ((DenseCore.complete source).relabel rename).reverse.map List.reverse

private def mask (v : Nat) : Bool := v%3 != 1
private def changed : CNF Nat := PolarityChange.formula mask renamed
private def hubOnly : CNF Nat := PolarityChange.formula (fun v => v == rename 0) renamed

private def ambiguous : CNF Nat :=
  (List.range' 1 6).flatMap fun u =>
    ((List.range' 1 6).filter (fun v => decide (u < v))).map fun v =>
      let bit := decide (u < 4)
      [(0,bit),(u,bit),(v,bit)]

private theorem rename_injective : Function.Injective rename := by
  intro u v hit
  unfold rename at hit
  omega

private theorem image : Switched changed source rename mask := by
  unfold Switched changed
  rw [PolarityChange.formula_inverse]
  constructor
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact ⟨s,List.mem_reverse.mp hs,fun _ => List.mem_reverse⟩
  · intro s hs
    exact ⟨s.reverse,List.mem_map_of_mem (List.mem_reverse.mpr hs),fun _ => List.mem_reverse⟩

private theorem roots : DenseCore.HasTwoRoots source := ⟨x,by decide,y,by decide,by decide⟩

example : ∃ out : CNF Nat, run changed = some out ∧
    View out (source.relabel (rename ∘ DenseCore.originalName)) :=
  run_image rename_injective image roots

#guard (changed.distinctVars.length,changed.length) = (19,184)
#guard !triangle changed (rename 0) true && triangle changed (rename 0) false
#guard DenseRecovery.recover hubOnly = none
#guard run changed = some ((source.relabel (rename ∘ DenseCore.originalName)).map List.reverse)
#guard SupportBlindReduction.nativeShapeCheck ambiguous
#guard ambiguous.distinctVars.filter (DenseRecovery.hubTest ambiguous) = [0]
#guard triangle ambiguous 0 true && triangle ambiguous 0 false

end CanonicalResidual.DenseSwitchRecovery
