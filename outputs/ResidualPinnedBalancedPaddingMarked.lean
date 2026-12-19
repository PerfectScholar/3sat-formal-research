import ResidualPinnedBalancedPaddingProject
import ResidualBinaryJoinedDeniedStarsGatedNative

namespace CanonicalResidual.PinnedBalancedPadding.Marked

open Cslib.Logic.PL Cslib.Complexity
open FourLiteralCollapse
open DenseLinearPadding (home)
open BinaryOneHotShortening (base)
open BinaryJoinedDeniedStars (gather refuses)

namespace Source
export BinaryJoinedDeniedStars.GatedImage
  (image marker head image_linear image_sat image_head_iff image_poly ImpliesHead image_rows_le
   payload payload_linear deniedForm denied_form afterUnit after_unit_sat_iff after_unit_no_more_units after_unit_binary_sat)
end Source

set_option maxRecDepth 19500
set_option maxHeartbeats 2200000

def image (f : Rows) : Rows := pad (Source.image f)

def head : BinaryHeadBundles.Head := ((home 0,true),(home 1,true))

def marker : Row := Source.marker.relabel home

def entails (f : Rows) (h : Row) : Prop :=
  ∀ a : Nat → Bool,f.eval a = true → h.eval a = true

def denies : Row := [(0,false),(1,false)]

def afterMarker : Row := [(0,false),(1,false),(2,true)]

def denied (f : Rows) : Rows := restrict (Source.image f) denies

def prepared (f : Rows) : Rows := restrict (Source.image f) afterMarker

theorem padded_entails_iff (f : Rows) (h : Row) :
    entails (pad f) (h.relabel home) ↔ entails f h := by
  constructor
  · intro answer a good
    obtain ⟨b,same,yes⟩ := (TemplatePadding.pad_pointwise Balanced.template f a).mpr good
    have exposed := answer b yes
    rwa [Clause.eval_relabel,same] at exposed
  · intro answer b good
    have model := (TemplatePadding.pad_pointwise Balanced.template f (b ∘ home)).mp ⟨b,rfl,good⟩
    rw [Clause.eval_relabel]
    exact answer (b ∘ home) model

theorem image_head_exact (f : Rows) :
    entails (image f) (BinaryHeadBundles.clause head) ↔ f ∉ ThreeSAT := by
  have renamed : BinaryHeadBundles.clause head = (BinaryHeadBundles.clause Source.head).relabel home := rfl
  rw [renamed,image,padded_entails_iff]
  exact Source.image_head_iff f

theorem image_properties (f : Rows) :
    HornPair.LinearThree (image f) ∧ PureSweep.BothSigns (image f) ∧ (image f).Satisfiable ∧ marker ∈ image f := by
  refine ⟨TemplatePadding.pad_linear Balanced.template (Source.image_linear f),
    restricted_both (Source.image f) [],(TemplatePadding.pad_sat Balanced.template _).mpr (Source.image_sat f),?_⟩
  exact List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self)

theorem image_fixed (f : Rows) : PureSweep.prepare (image f) = image f ∧
    BinaryJoinedDeniedStars.sweep (image f) = image f := by
  have h := image_properties f
  exact ⟨PureSweep.prepare_of_both h.2.1,BinaryJoinedDeniedStars.linear_sweep_fixed h.1⟩

theorem all_probe_phases_fixed (f : Rows) :
    PureSweep.prepare (denied f) = denied f ∧ PureSweep.prepare (prepared f) = prepared f :=
  ⟨prepare_fixed _ _,prepare_fixed _ _⟩

private theorem source_after_marker (f : Rows) :
    (Source.image f).restrictList afterMarker = Source.afterUnit f := rfl

theorem denied_unique_unit (f : Rows) :
    [(home 2,true)] ∈ denied f ∧ ∀ r ∈ denied f,r.length ≤ 1 → r = [(home 2,true)] := by
  have source : (Source.image f).restrictList denies = Source.deniedForm f := rfl
  rw [denied,restrict_view,source,Source.denied_form]
  constructor
  · exact List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self)
  · intro r hr small
    rcases List.mem_append.mp hr with main | extra
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp main
      rcases List.mem_cons.mp hq with rfl | old
      · rfl
      · have length := ((Source.payload_linear f).1 q old).1
        simp only [Clause.relabel,List.length_map] at small
        omega
    · obtain ⟨v,_,there⟩ := List.mem_flatMap.mp extra
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp there
      have length := (block_row_shape _ hq).1
      simp only [Clause.relabel,List.length_map] at small
      omega

theorem apply_denied_unit (f : Rows) : (denied f).restrict (home 2) true = prepared f := rfl

theorem prepared_exact (f : Rows) : (prepared f).Satisfiable ↔ f ∈ ThreeSAT :=
  (restricted_sat (Source.image f) afterMarker).trans (Source.after_unit_sat_iff f)

theorem prepared_no_unit (f : Rows) : ∀ r ∈ prepared f, 2 ≤ r.length := by
  apply min_width_transfer
  rw [source_after_marker]
  exact Source.after_unit_no_more_units f

theorem prepared_binary_sat (f : Rows) : TwoSAT.solve (base (prepared f)) = true :=
  (short_solve (Source.image f) afterMarker).trans (Source.after_unit_binary_sat f)

theorem denied_binary_sat (f : Rows) : TwoSAT.solve (base (denied f)) = true := by
  rw [denied,short_solve]
  exact LinearTwoPinMinimum.BinaryFrame.check_at_most_two (Source.image_linear f)
    (pins := denies) (by decide)

theorem image_marked_binary_declines (f : Rows) : refuses (gather (image f)) head = false := by
  exact BinaryJoinedDeniedStars.linear_refuses_false (image_properties f).1 (by decide)

#print axioms padded_entails_iff
#print axioms image_head_exact
#print axioms image_properties
#print axioms image_fixed
#print axioms all_probe_phases_fixed
#print axioms denied_unique_unit
#print axioms apply_denied_unit
#print axioms prepared_exact
#print axioms prepared_no_unit
#print axioms prepared_binary_sat
#print axioms denied_binary_sat
#print axioms image_marked_binary_declines

end CanonicalResidual.PinnedBalancedPadding.Marked
