import ResidualDenseCoreNative
import ResidualDenseCoreAutarky

namespace CanonicalResidual.DenseCore

open Cslib.Logic.PL

private def x : Nat := 2^80
private def y : Nat := 2^96
private def z : Nat := 2^112

private def source : CNF Nat := [[(x,true),(y,false),(z,true)]]
private def dense : CNF Nat := complete source

private theorem sourceShape : DistinctSupports.DistinctThree source :=
  (SupportBlindReduction.nativeShapeCheck_iff source).mp (by decide)

private theorem sourceRoots : HasTwoRoots source :=
  ⟨x,by decide,y,by decide,by decide⟩

#guard (dense.distinctVars.length,dense.length) = (19,184)
#guard SupportBlindReduction.nativeShapeCheck dense
#guard dense.eval (extend (fun _ => false))
#guard !(dense.eval (extend (fun v => decide (v = y))))
#guard UniformAutarky.step dense true = dense
#guard UniformAutarky.step dense false = dense

example : BinaryInterfaceSaturation.fixed dense := complete_fixed sourceShape sourceRoots

example {a : Nat → Bool} {names : Finset Nat}
    (safe : AutarkyWidth.Autarky dense names a) (hub : 0 ∈ names) : 4 ≤ names.card := by
  have count : source.distinctVars.length = 3 := by decide
  simpa only [count] using hub_autarky_support (f := source) safe hub

example {a : Nat → Bool} {names : Finset Nat}
    (safe : AutarkyWidth.Autarky dense names a) (hub : 0 ∉ names)
    (used : ∃ v ∈ dense.vars, v ∈ names) : 13 ≤ names.card := by
  have count : source.distinctVars.length = 3 := by decide
  simpa only [count] using support_without_hub (f := source) safe hub used

end CanonicalResidual.DenseCore
