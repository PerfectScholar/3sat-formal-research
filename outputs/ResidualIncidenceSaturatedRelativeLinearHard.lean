import ResidualIncidenceSaturatedRelativeLinearFixed
import ResidualDenseLinearPaddingNative
import ResidualScopeGuardStarLinearNative

namespace CanonicalResidual.IncidenceSaturated.Relative.Rounds.LinearFixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

set_option maxHeartbeats 1050000
set_option maxRecDepth 11000

attribute [local irreducible] ComputableInPolyTime

def hardInput (f : CNF Nat) : CNF Nat :=
  DenseLinearPadding.pad (LinearEncoding.reduce (toEUThreeSAT (toPositiveOneInExactThreeSATThree f)))

theorem hard_input_shape (f : CNF Nat) :
    HornPair.LinearThree (hardInput f) ∧ PureSweep.BothSigns (hardInput f) ∧ hardInput f ≠ [] := by
  let old := LinearEncoding.reduce (toEUThreeSAT (toPositiveOneInExactThreeSATThree f))
  have shape := LinearEncoding.reduce_linear (toEUThreeSAT (toPositiveOneInExactThreeSATThree f))
  refine ⟨DenseLinearPadding.pad_linear shape.1,DenseLinearPadding.pad_both_signs old,?_⟩
  intro empty
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil old shape.2
  have present : r.relabel DenseLinearPadding.home ∈ hardInput f :=
    List.mem_append_left _ (List.mem_map_of_mem (f := Clause.relabel DenseLinearPadding.home) hr)
  simp [empty] at present

theorem hard_input_dense (f : CNF Nat) : CNFPinHall.Dense (hardInput f) :=
  DenseLinearPadding.pad_dense _

theorem hard_input_sat (f : CNF Nat) : (hardInput f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [hardInput,DenseLinearPadding.pad_sat,LinearEncoding.reduce_preserves,
    mem_EUThreeSAT_toEUThreeSAT_iff,mem_PositiveOneInExactThreeSAT_toPositiveOneInExactThreeSATThree_iff]

attribute [local irreducible] DenseLinearPadding.pad LinearEncoding.reduce toEUThreeSAT
  toPositiveOneInExactThreeSATThree in
theorem hard_input_poly : ComputableInPolyTime hardInput encCNF encCNF := by
  unfold hardInput
  have normalized : ComputableInPolyTime (fun f : CNF Nat =>
      toEUThreeSAT (toPositiveOneInExactThreeSATThree f)) encCNF encCNF :=
    computableInPolyTime_toEUThreeSAT.comp computableInPolyTime_toPositiveOneInExactThreeSATThree
  have encoded : ComputableInPolyTime (fun f : CNF Nat =>
      LinearEncoding.reduce (toEUThreeSAT (toPositiveOneInExactThreeSATThree f))) encCNF encCNF :=
    LinearEncoding.reduce_poly.comp normalized
  exact DenseLinearPadding.pad_poly.comp encoded

theorem hard_input_pass (f : CNF Nat) :
    sourceSweep (hardInput f) = (hardInput f).relabel (·+4) :=
  source_sweep_linear_balanced (hard_input_shape f).1 (hard_input_shape f).2.1

theorem hard_input_terminal_declines (f : CNF Nat) : finishBinary (hardInput f) = none :=
  finish_binary_declines_linear_balanced (hard_input_shape f).1 (hard_input_shape f).2.1 (hard_input_shape f).2.2

def hardImage (f : CNF Nat) : CNF Nat := sourceSweep (hardInput f)

theorem hard_image_sat (f : CNF Nat) : (hardImage f).Satisfiable ↔ f ∈ ThreeSAT := by
  have width : ∀ r ∈ hardInput f,r.length ≤ 3 := fun r hr => ((hard_input_shape f).1.1 r hr).1.le
  have normalized : hardInput f ∈ ThreeSAT ↔ (hardInput f).Satisfiable := and_iff_right width
  exact (source_sweep_sat (hardInput f)).trans (normalized.trans (hard_input_sat f))

attribute [local irreducible] sourceSweep hardInput in
theorem hard_image_poly : ComputableInPolyTime hardImage encCNF encCNF := by
  unfold hardImage
  exact ComputableInPolyTime.comp (f := sourceSweep) (g := hardInput) source_sweep_poly hard_input_poly

theorem hard_image_shape (f : CNF Nat) :
    HornPair.LinearThree (hardImage f) ∧ PureSweep.BothSigns (hardImage f) ∧ reduce (hardImage f) = none := by
  have shape := hard_input_shape f
  have linear : HornPair.LinearThree ((hardInput f).relabel (·+4)) :=
    LinearEncoding.relabel_linear shape.1 (fun _ _ h => Nat.add_right_cancel h)
  refine ⟨?_,?_,source_sweep_fixed _⟩
  · rw [hardImage,hard_input_pass]
    exact linear
  · rw [hardImage,hard_input_pass]
    exact balanced_relabel shape.2.1 (·+4)

def FixedImageSAT : Set (CNF Nat) := {g | g ∈ Set.range hardImage ∧ g.Satisfiable}

theorem fixed_image_npHard : NPHard encCNF FixedImageSAT :=
  ThreeSAT_npHard.trans ⟨hardImage,hard_image_poly,fun f =>
    ⟨fun sat => ⟨⟨f,rfl⟩,(hard_image_sat f).mpr sat⟩,fun yes => (hard_image_sat f).mp yes.2⟩⟩

def TerminalMissSAT : Set (CNF Nat) := {f | finishBinary f = none ∧ f ∈ ThreeSAT}

theorem terminal_miss_npHard : NPHard encCNF TerminalMissSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨hardInput,hard_input_poly,fun f => ?_⟩
  have width : ∀ r ∈ hardInput f,r.length ≤ 3 := fun r hr => ((hard_input_shape f).1.1 r hr).1.le
  have correct : hardInput f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
    (and_iff_right width).trans (hard_input_sat f)
  exact ⟨fun sat => ⟨hard_input_terminal_declines f,correct.mpr sat⟩,fun sat => correct.mp sat.2⟩

attribute [local irreducible] hardImage in
theorem P_eq_NP_of_fixed_image_solver (solve : CNF Nat → Bool)
    (bound : ComputableInPolyTime solve encCNF encBool)
    (correct : ∀ f, solve (hardImage f) = true ↔ (hardImage f).Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => solve (hardImage f))
    (bound.comp hard_image_poly) _ enc
  intro f
  exact (correct f).trans (hard_image_sat f)

private def unitContrast (positive : Bool) : CNF Nat := [[(0,true)],[(0,positive)]]

theorem hard_images_both_outcomes :
    (hardImage (unitContrast true)).Satisfiable ∧ ¬ (hardImage (unitContrast false)).Satisfiable := by
  rw [hard_image_sat,hard_image_sat]
  constructor
  · change (∀ r ∈ unitContrast true,r.length ≤ 3) ∧ (unitContrast true).Satisfiable
    refine ⟨?_,⟨fun _ => true,by decide⟩⟩
    intro r hr
    have eq : r = [(0,true)] := by simpa [unitContrast] using hr
    rw [eq]
    decide
  · rintro ⟨_,a,yes⟩
    change (unitContrast false).eval a = true at yes
    have up := (CNF.eval_eq_true_iff ..).mp yes [(0,true)] (by simp [unitContrast])
    have down := (CNF.eval_eq_true_iff ..).mp yes [(0,false)] (by simp [unitContrast])
    have one : a 0 = true := by simpa [Clause.eval_cons,Literal.eval] using up
    have zero : a 0 = false := by simpa [Clause.eval_cons,Literal.eval] using down
    rw [one] at zero
    contradiction

theorem hard_terminal_misses_both :
    finishBinary (hardInput (unitContrast true)) = none ∧
    finishBinary (hardInput (unitContrast false)) = none :=
  ⟨hard_input_terminal_declines _,hard_input_terminal_declines _⟩

end CanonicalResidual.IncidenceSaturated.Relative.Rounds.LinearFixed
