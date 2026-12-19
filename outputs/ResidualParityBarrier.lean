import ResidualParityDiscoveryNative
import ResidualDenseCoreNative

/-! The new propagation step alone still has a native NP-hard fixed-point class. -/
namespace CanonicalResidual.ParityReach

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

theorem dense_fixed {f : CNF Nat} (shape : DistinctSupports.DistinctThree f) (roots : DenseCore.HasTwoRoots f) :
    discover (DenseCore.complete f) = none := by
  apply no_binary_barrier
  · intro r hr
    have len := ((DenseCore.complete_distinct shape).1 r hr).1
    omega
  · intro a ha
    obtain ⟨q,hq,lit⟩ := List.mem_flatten.mp ha
    have active : a.1 ∈ (DenseCore.complete f).vars := CNF.mem_vars.mpr ⟨q,hq,a.2,lit⟩
    obtain ⟨r,hr,op,all⟩ := DenseCore.complete_monochromatic roots a.1 active (!a.2)
    refine ⟨r,hr,op,fun used => ?_⟩
    obtain ⟨v,b⟩ := a
    have wrong := all (v,b) used
    cases b <;> contradiction

abbrev FixedInput := {f : DenseCore.DenseInput // discover f.1 = none}

def encFixed : FixedInput ↪ List Bool := (Function.Embedding.subtype _).trans DenseCore.encDense

def reduceFixed (f : CNF Nat) : FixedInput :=
  ⟨DenseCore.reduce f,dense_fixed (SupportBlindReduction.reduceThreeSAT_shape f) (DenseCore.normalized_roots f)⟩

theorem reduceFixed_poly : ComputableInPolyTime reduceFixed encCNF encFixed :=
  DenseCore.reduce_poly.of_enc_eq (fun _ => rfl)

theorem P_eq_NP_of_fixed_solver (ask : FixedInput → Bool)
    (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀ f, ask f = true ↔ f.1.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduceFixed) (native.comp reduceFixed_poly)
    (fun f => (correct (reduceFixed f)).trans (DenseCore.reduce_correct f)) enc

end CanonicalResidual.ParityReach

#print axioms CanonicalResidual.ParityReach.dense_fixed
#print axioms CanonicalResidual.ParityReach.P_eq_NP_of_fixed_solver
