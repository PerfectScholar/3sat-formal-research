import ResidualPinnedBalancedPaddingMarked
import ResidualPinnedBalancedPaddingNative
import ResidualBinaryJoinedDeniedStarsGatedControls

namespace CanonicalResidual.PinnedBalancedPadding.Controls

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FourLiteralCollapse
open BinaryOneHotShortening (base)

set_option maxRecDepth 19500
set_option maxHeartbeats 3200000

theorem compare_templates_at_true_root :
    PureSweep.occurs (DenseLinearPadding.table.restrict 0 true) (8,true) = true ∧
    PureSweep.occurs (DenseLinearPadding.table.restrict 0 true) (8,false) = false ∧
    PureSweep.BothSigns (block (some true)) :=
  ⟨by decide +kernel,by decide +kernel,block_both _⟩

theorem private_pins_can_expose_a_pure_literal :
    let q := BalancedTable.table.restrictList [(1,false),(3,true)]
    PureSweep.occurs q (6,true) = true ∧ PureSweep.occurs q (6,false) = false ∧
    PureSweep.sweep q ≠ q :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

private abbrev contrast := BinaryJoinedDeniedStars.GatedImage.Controls.contrast

private theorem good_source : contrast true ∈ ThreeSAT := by
  refine ⟨?_,fun _ => true,by decide +kernel⟩
  intro r hr
  obtain rfl : r = [(0,true)] := by simpa [contrast,BinaryJoinedDeniedStars.GatedImage.Controls.contrast] using hr
  decide

private theorem bad_source : contrast false ∉ ThreeSAT := by
  rintro ⟨_,a,model⟩
  have up := (CNF.eval_eq_true_iff ..).mp model [(0,true)] (by decide)
  have down := (CNF.eval_eq_true_iff ..).mp model [(0,false)] (by decide)
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval] at up down
  exact Bool.false_ne_true (down.symm.trans up)

theorem matched_prepared_cofactors :
    (Marked.prepared (contrast true)).Satisfiable ∧ ¬ (Marked.prepared (contrast false)).Satisfiable ∧
    PureSweep.prepare (Marked.prepared (contrast true)) = Marked.prepared (contrast true) ∧
    PureSweep.prepare (Marked.prepared (contrast false)) = Marked.prepared (contrast false) ∧
    TwoSAT.solve (base (Marked.prepared (contrast true))) = true ∧
    TwoSAT.solve (base (Marked.prepared (contrast false))) = true := by
  exact ⟨(Marked.prepared_exact _).mpr good_source,fun h => bad_source ((Marked.prepared_exact _).mp h),
    (Marked.all_probe_phases_fixed _).2,(Marked.all_probe_phases_fixed _).2,
    Marked.prepared_binary_sat _,Marked.prepared_binary_sat _⟩

theorem recover_empty_and_reject_required_private :
    recover (restrict [[(0,true)]] [(0,true)]) = some [] ∧
    recover [[(1,true)],[(1,false)]] = none := by
  exact ⟨recover_restrict ..,by decide +kernel⟩

theorem recover_prepared (f : Rows) :
    recover (Marked.prepared f) = some (Marked.Source.afterUnit f) :=
  recover_restrict (Marked.Source.image f) Marked.afterMarker

theorem P_eq_NP_of_balanced_marked_test (test : Rows → Bool)
    (fast : ComputableInPolyTime test encCNF encBool)
    (exactHead : ∀ f, HornPair.LinearThree f → PureSweep.BothSigns f → f.Satisfiable → Marked.marker ∈ f →
      (test f = true ↔ Marked.entails f (BinaryHeadBundles.clause Marked.head)))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  have imagePoly : ComputableInPolyTime Marked.image encCNF encCNF :=
    (TemplatePadding.pad_poly Balanced.template).comp Marked.Source.image_poly
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => !test (Marked.image f))
    (bool_not.comp (fast.comp imagePoly)) _ enc
  intro f
  obtain ⟨linear,both,sat,mark⟩ := Marked.image_properties f
  have answer := (exactHead _ linear both sat mark).trans (Marked.image_head_exact f)
  by_cases yes : f ∈ ThreeSAT
  · have off := Bool.eq_false_of_not_eq_true (fun h => answer.mp h yes)
    simp [yes,off]
  · simp [answer.mpr yes,yes]

#print axioms compare_templates_at_true_root
#print axioms private_pins_can_expose_a_pure_literal
#print axioms matched_prepared_cofactors
#print axioms recover_empty_and_reject_required_private
#print axioms recover_prepared
#print axioms P_eq_NP_of_balanced_marked_test

end CanonicalResidual.PinnedBalancedPadding.Controls
