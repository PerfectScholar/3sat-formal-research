import ResidualDenseRecoveryExact

namespace CanonicalResidual.DenseRecovery

open Cslib.Logic.PL

private def x : Nat := 2^80
private def y : Nat := 2^96
private def z : Nat := 2^112

private def source : CNF Nat := [[(x,true),(y,false),(z,true)]]
private def rename (v : Nat) : Nat := 97*v+123

private def shuffled : CNF Nat :=
  ((DenseCore.complete source).relabel rename).reverse.map List.reverse

private theorem rename_injective : Function.Injective rename := by
  intro u v same
  unfold rename at same
  omega

private theorem image : Image shuffled source rename := by
  constructor
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact ⟨s,List.mem_reverse.mp hs,fun _ => List.mem_reverse⟩
  · intro s hs
    exact ⟨s.reverse,List.mem_map_of_mem (List.mem_reverse.mpr hs),fun _ => List.mem_reverse⟩

private theorem roots : DenseCore.HasTwoRoots source := ⟨x,by decide,y,by decide,by decide⟩

example : ∃ out : CNF Nat, recover shuffled = some out ∧
    View out (source.relabel (rename ∘ DenseCore.originalName)) :=
  recover_image rename_injective image roots

#guard (shuffled.distinctVars.length,shuffled.length) = (19,184)
#guard recover shuffled =
  some ((source.relabel (rename ∘ DenseCore.originalName)).map List.reverse)
#guard recoverAt [[(1,true)],[(2,true),(3,true)]] 1 = some [[(2,true),(3,true)]]
#guard recoverAt [[(1,false)],[(2,true),(3,true)]] 1 = none

end CanonicalResidual.DenseRecovery
