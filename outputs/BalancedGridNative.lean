import BalancedGridBarrier
import GridEliminationNative
import PvsNPNativeBridge

/-! Native fixed-point hardness for the joint width and matching policies. -/
namespace CanonicalResidual.GridBarrier

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open ComputableInPolyTime DistinctSupports

def nativeBalancedGrid (x : Nat) : CNF Nat := orientedGrid true x ++ orientedGrid false x

private theorem encode_balancedGrid_zero : encode (nativeBalancedGrid 0) = balancedRows := by decide

theorem encode_balancedGrid (x : Nat) :
    encode (nativeBalancedGrid x) = gridOf balancedShape x := by
  have relabel : nativeBalancedGrid x = (nativeBalancedGrid 0).relabel (shift x) := rfl
  rw [relabel, encode_rename, encode_balancedGrid_zero]
  rfl

theorem nativeBalancedGrid_width (x : Nat) :
    ∀ c ∈ nativeBalancedGrid x, c.length = 3 := by
  intro c present
  exact (List.mem_append.mp present).elim (orientedGrid_width true x c) (orientedGrid_width false x c)

theorem nativeBalancedGrid_poly : ComputableInPolyTime nativeBalancedGrid encNat encCNF :=
  listAppend' (orientedGrid_poly true) (orientedGrid_poly false)

abbrev nativeBalancedPad := nativePadWith nativeBalancedGrid

theorem nativeBalancedPad_poly : ComputableInPolyTime nativeBalancedPad encCNF encCNF :=
  nativePadWith_poly nativeBalancedGrid_poly

def JointFixed (f : CNF Nat) : Prop :=
  (∀ c ∈ f, c.length ≤ 3) ∧ pickEliminate (encode f) = none ∧
    (∀ assigned ⊆ vars (encode f), assigned.Nonempty → ¬ ∃ select, Matches (encode f) assigned select)

def JointFixedSAT : Set (CNF Nat) := {f | JointFixed f ∧ f.Satisfiable}

def jointImage (f : CNF Nat) : CNF Nat := nativeBalancedPad (SupportBlindReduction.reduceThreeSAT f)

theorem jointImage_poly : ComputableInPolyTime jointImage encCNF encCNF :=
  nativeBalancedPad_poly.comp SupportBlindReduction.reduceThreeSAT_poly

theorem jointImage_fixed (f : CNF Nat) : JointFixed (jointImage f) := by
  let g := SupportBlindReduction.reduceThreeSAT f
  have source := SupportBlindReduction.reduceThreeSAT_shape f
  have encodes := nativePadWith_encode nativeBalancedGrid balancedShape encode_balancedGrid g source
  change JointFixed (nativeBalancedPad g)
  refine ⟨fun c hc => (nativePadWith_width nativeBalancedGrid nativeBalancedGrid_width g source c hc).le, ?_, ?_⟩
  · rw [encodes]
    exact balanced_grid_fixed _ (fun row present => (encoded_source_width g source row present).ge)
  · rw [encodes]
    exact balanced_grid_no_matching _

theorem jointImage_sat (f : CNF Nat) : (jointImage f).Satisfiable ↔ f ∈ ThreeSAT := by
  let g := SupportBlindReduction.reduceThreeSAT f
  have source := SupportBlindReduction.reduceThreeSAT_shape f
  change (nativeBalancedPad g).Satisfiable ↔ _
  rw [← sat_encode, nativePadWith_encode nativeBalancedGrid balancedShape encode_balancedGrid g source,
    balanced_grid_sat, sat_encode, SupportBlindReduction.reduceThreeSAT_correct]
  exact ⟨fun model => ⟨source, model⟩, And.right⟩

theorem jointFixedSAT_reduction : PolyTimeReducible encCNF encCNF ThreeSAT JointFixedSAT :=
  ⟨jointImage, jointImage_poly, fun f =>
    ⟨fun yes => ⟨jointImage_fixed f, (jointImage_sat f).mpr yes⟩,
      fun result => (jointImage_sat f).mp result.2⟩⟩

theorem jointFixedSAT_npHard : NPHard encCNF JointFixedSAT :=
  ThreeSAT_npHard.trans jointFixedSAT_reduction

theorem P_eq_NP_if_joint_fixed_solver (solver : CNF Nat → Bool)
    (native : ComputableInPolyTime solver encCNF encBool)
    (correct : ∀ f, JointFixed f → (solver f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ jointImage) (native.comp jointImage_poly)
    (fun f => (correct (jointImage f) (jointImage_fixed f)).trans (jointImage_sat f)) enc

end CanonicalResidual.GridBarrier

#print axioms CanonicalResidual.GridBarrier.nativeBalancedPad_poly
#print axioms CanonicalResidual.GridBarrier.jointFixedSAT_npHard
#print axioms CanonicalResidual.GridBarrier.P_eq_NP_if_joint_fixed_solver
