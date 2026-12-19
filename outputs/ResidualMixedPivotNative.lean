import ResidualMixedPivot
import ResidualJointPivotNative
import ResidualWidthFreePivotNative

/-! Both kinds of steps share a single native binary storage invariant. -/
namespace CanonicalResidual.MixedPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encEnds := encPair encNat encNat
private abbrev encRow := BatchBinary.encRow
private abbrev encInput := PairProjection.encInput

theorem pairTest_poly : ComputableInPolyTime pairTest encInput encBool := by
  let ends := snd encCNF encEnds
  exact bool_and' (bool_not.comp (beq ends.fst' ends.snd')) JointPivot.eligible_poly

theorem pickPair_poly : ComputableInPolyTime pickPair encCNF (encOption encEnds) :=
  findWithInput (test := fun f b => pairTest (f,b))
    (TwoTerminal.endpointPairs_poly.comp (CNF.computableInPolyTime_distinctVars encNat)) pairTest_poly

theorem pairStep_poly : ComputableInPolyTime pairStep encCNF encCNF :=
  optionElimWithInput (body := fun f b => JointPivot.output (f,b)) pickPair_poly id' JointPivot.output_poly

theorem step_poly : ComputableInPolyTime step encCNF encCNF :=
  (optionIsSome WidthFreePivot.pick_poly).ite WidthFreePivot.reduce_poly pairStep_poly

theorem iterate_encoding (f : CNF Nat) (n : Nat) :
    (encCNF (step^[n] f)).length ≤ f.length * (encCNF f).length := by
  have trace : let g := step^[n] f; g.length ≤ f.length ∧ ∀ r ∈ g, r.Subperm f.flatten := by
    induction n with
    | zero => exact ⟨le_rfl,fun _ hr => (WidthFreePivot.row_in_flatten hr).subperm⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(step_rows _).trans ih.1,step_row_subperm ih.2⟩
  exact WidthFreePivot.encoding_bound trace.1 trace.2

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF := by
  have rounds := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  exact iterate rounds id' step_poly (PolyBounded.self.mul PolyBounded.self)
    (fun f n _ => (iterate_encoding f n).trans (Nat.mul_le_mul_right (encCNF f).length
      (length_le_length_encList encRow f)))

end CanonicalResidual.MixedPivot

namespace CanonicalResidual.TwoTerminal.SignedExtension

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def prepareMixed : CNF Nat → CNF Nat := MixedPivot.prepare ∘ (SinglePairPivot.prepare ∘ reveal)

theorem prepareMixed_removes_splits (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3)
    (noEmpty : [] ∉ reveal f) (i : Nat) : sourceName (splitName i) ∉ (prepareMixed f).vars := by
  simp only [prepareMixed,Function.comp_apply]
  intro found
  exact prepare_reveal_removes_splits f wide noEmpty i
    (MixedPivot.prepare_vars (SinglePairPivot.prepare (reveal f)) found)

theorem prepareMixed_sat (f : CNF Nat) : (prepareMixed f).Satisfiable ↔ f.Satisfiable := by
  simp only [prepareMixed,Function.comp_apply]
  exact (MixedPivot.prepare_sat (SinglePairPivot.prepare (reveal f))).trans (prepare_reveal_sat f)

theorem prepareMixed_poly : ComputableInPolyTime prepareMixed encCNF encCNF :=
  ComputableInPolyTime.comp (f := MixedPivot.prepare) (g := SinglePairPivot.prepare ∘ reveal)
    MixedPivot.prepare_poly prepare_reveal_poly

end CanonicalResidual.TwoTerminal.SignedExtension

#print axioms CanonicalResidual.MixedPivot.iterate_encoding
#print axioms CanonicalResidual.MixedPivot.prepare_poly
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.prepareMixed_poly
