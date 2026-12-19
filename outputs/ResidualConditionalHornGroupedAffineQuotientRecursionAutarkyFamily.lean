import ResidualConditionalHornGroupedAffineQuotientRecursionAutarkyControls
import ResidualTwoNameComponentQuotientCoverage

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.AutarkyPreprocess.Family

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Controls (preprocess_balanced)
open PurePreprocess.BalancedHub (balanced balanced_width balanced_models twin)
open ResidualMass (allTrue cube link linked wire)
open SemanticSupport.SignedSaturation (wideRows)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
  (parts parts_cover tagRows)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 35000
set_option maxHeartbeats 9500000

private theorem wide_balanced (names : List Nat) : wideRows (balanced names) = names.flatMap cube := by
  have keep : wideRows (names.flatMap cube) = names.flatMap cube :=
    List.filter_eq_self.mpr (by
      intro r hr
      obtain ⟨_,_,used⟩ := List.mem_flatMap.mp hr
      rw [(ResidualMass.cube_shape used).1]
      decide)
  have dropLinks : wideRows (names.map link) = [] := List.filter_eq_nil_iff.mpr (by
    intro r hr h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
    simp [link] at h)
  have dropTwin : wideRows twin = [] := rfl
  unfold balanced linked wideRows at *
  rw [List.filter_append,List.filter_append,keep,dropLinks,dropTwin,List.append_nil,List.append_nil]

private theorem reduce_nodup {names : List Nat} (away : 0 ∉ names) (nd : names.Nodup) :
    (reduce (balanced names)).Nodup := by
  have keep : wideRows (reduce (balanced names)) = reduce (balanced names) :=
    List.filter_eq_self.mpr (by
      intro r hr
      obtain ⟨_,_,used⟩ := List.mem_flatMap.mp (preprocess_balanced away hr)
      rw [(ResidualMass.cube_shape used).1]
      decide)
  have remains : (wideRows (reduce (balanced names))).Sublist (wideRows (balanced names)) :=
    (preprocessor.sublist (balanced names)).filter _
  rw [keep,wide_balanced] at remains
  exact remains.nodup (ResidualMass.cubes_nodup nd)

private def gateNames (j : Nat) : List Nat := List.ofFn (wire j)

private theorem gateNames_disjoint {i j v : Nat} (hi : v ∈ gateNames i) (hj : v ∈ gateNames j) :
    i = j := by
  obtain ⟨p,hp⟩ := List.mem_ofFn.mp hi
  obtain ⟨q,hq⟩ := List.mem_ofFn.mp hj
  exact (ResidualMass.wire_inj (hp.trans hq.symm)).1

theorem reduced_part_in_gate {names : List Nat} (away : 0 ∉ names) {g : Rows}
    (part : g ∈ parts (reduce (balanced names))) : ∃ j, g ⊆ cube j := by
  let f := reduce (balanced names)
  change g ∈ parts f at part
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp part
  have row_scope (r : GuardComponents.Row) (seen : r ∈ tagRows f) :
      ∃ j, r.2.map Prod.fst ⊆ gateNames j := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp seen
    obtain ⟨j,_,gc⟩ := List.mem_flatMap.mp (preprocess_balanced away hq)
    refine ⟨j,?_⟩
    intro v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    obtain ⟨s,eq⟩ := ResidualMass.cube_name gc hl
    exact List.mem_ofFn.mpr ⟨s,eq.symm⟩
  obtain ⟨j,onGate⟩ := TwoNameComponentQuotient.component_refines gateNames
    (fun {i k v} => @gateNames_disjoint i k v) row_scope b hb
  refine ⟨j,?_⟩
  intro r hr
  obtain ⟨pair,hp,rfl⟩ := List.mem_map.mp hr
  have tagged := (GuardComponents.components_cover (tagRows f)).mem_iff.mp
    (List.mem_flatten.mpr ⟨b,hb,hp⟩)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp tagged
  obtain ⟨k,_,gc⟩ := List.mem_flatMap.mp (preprocess_balanced away hq)
  obtain ⟨bit,uses⟩ := ResidualMass.cube_gateway gc
  have here : wire k 0 ∈ GuardComponents.outsideNames b :=
    List.mem_flatMap.mpr ⟨(q,q),hp,List.mem_map_of_mem (f := Prod.fst) uses⟩
  have same := gateNames_disjoint (onGate here) (List.mem_ofFn.mpr ⟨0,rfl⟩ : wire k 0 ∈ gateNames k)
  exact same ▸ gc

theorem reduced_part_rank {names : List Nat} (away : 0 ∉ names) (nd : names.Nodup) {g : Rows}
    (part : g ∈ parts (reduce (balanced names))) : rank g ≤ 4 := by
  obtain ⟨j,within⟩ := reduced_part_in_gate away part
  have flat := ((parts_cover (reduce (balanced names))).nodup_iff).mpr (reduce_nodup away nd)
  have distinct := (List.sublist_flatten_of_mem part).nodup flat
  have small : g.length ≤ (cube j).length := distinct.length_le_of_subset within
  exact (List.filter_sublist : (wideRows g).Sublist g).length_le.trans small

theorem balanced_fixed_depth {names : List Nat} (away : 0 ∉ names) (nd : names.Nodup) :
    run 4 (balanced names) = some true := by
  have hit := preprocessor.run_total_by_parts (n := 4) (balanced_width names) (fun _ part =>
    reduced_part_rank away nd part)
  cases answer : run 4 (balanced names) with
  | none =>
    change (run 4 (balanced names)).isSome = true at hit
    simp [answer] at hit
  | some b =>
    have sourceModel : (balanced names).Satisfiable := by
      cases names with
      | nil => exact ⟨allTrue,by decide +kernel⟩
      | cons j js => exact ⟨allTrue,(balanced_models away (List.mem_cons_self (a := j))).allTrue⟩
    rw [(preprocessor.run_exact answer).mpr ⟨balanced_width names,sourceModel⟩]

theorem balanced_entry_poly :
    ComputableInPolyTime (run 4) encCNF (encOption encBool) := run_poly 4

#print axioms reduced_part_in_gate
#print axioms reduced_part_rank
#print axioms balanced_fixed_depth
#print axioms balanced_entry_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.AutarkyPreprocess.Family
