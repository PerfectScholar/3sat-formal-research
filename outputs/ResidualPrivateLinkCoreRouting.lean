import ResidualPrivateLinkCore

/-! Follow the actual solver's fallback chain on the buffered linear core. -/
namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1500000
set_option maxRecDepth 22500

private abbrev Layout := ChainMatching.Layout.layout

theorem buffered_proposed_empty {f : CNF Nat} (buffer : Buffered f) :
    OrientedLinkBatch.proposed f = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro v used
  cases h : OrientedLinkBatch.offer f v with
  | none => rfl
  | some j =>
    obtain ⟨name,ready⟩ := OrientedLinkBatch.offer_exact.mp h
    have many := buffer v used true
    change 2 ≤ (OrientedLinkBatch.side f v true).length at many
    rw [← name,ready.1] at many
    simp at many

theorem buffered_batch_self {f : CNF Nat} (buffer : Buffered f) : OrientedLinkBatch.reduce f = f := by
  simp [OrientedLinkBatch.reduce,OrientedLinkBatch.applyJobs,OrientedLinkBatch.selected,
    buffered_proposed_empty buffer,OrientedLinkBatch.outside,List.filter_eq_self]

theorem buffered_match_self {f : CNF Nat} (buffer : Buffered f) : OrientedLinkBatch.Matching.reduceMatched f = f := by
  simp [OrientedLinkBatch.Matching.reduceMatched,OrientedLinkBatch.Matching.jobs,
    OrientedLinkBatch.applyJobs,OrientedLinkBatch.selected,buffered_proposed_empty buffer,
    OrientedLinkBatch.outside,List.filter_eq_self]

theorem buffered_component_self {f : CNF Nat} (buffer : Buffered f) : Projection.reduce f = f :=
  reduce_fixed (buffered_links_empty buffer)

private theorem clean_self {f : CNF Nat} (linear : HornPair.LinearThree f) :
    ChainMatching.Layout.clean f = f := by
  have none : ChainMatching.Layout.units f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l present
    have size := (linear.1 [l] (ChainMatching.Layout.units_exact.mp present)).1
    simp at size
  rw [ChainMatching.Layout.clean,none]
  exact List.filter_eq_self.mpr fun r _ => by simp [ChainMatching.Layout.keep]

theorem companion_nonempty {f : CNF Nat} (h : Ready f) (present : f ≠ []) :
    CompanionCollapse.collapse f ≠ [] := by
  rw [collapse_is_normal h]
  simpa [FourLiteralCollapse.normal] using present

private theorem layout_nonempty {f : CNF Nat} (present : f ≠ []) : Layout f ≠ [] := by
  simpa [Layout,ChainMatching.Layout.layout] using present

theorem ternary_binary_false {f : CNF Nat} (linear : HornPair.LinearThree f) (present : f ≠ []) :
    OrientedLinkBatch.Reduction.binary f = false := by
  apply Bool.eq_false_of_not_eq_true
  intro accepted
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil f present
  have narrow := of_decide_eq_true (List.all_eq_true.mp accepted r used)
  have width := (linear.1 r used).1
  omega

theorem ternary_chain_false {f : CNF Nat} (linear : HornPair.LinearThree f) : ChainMatching.reject f = false := by
  have start : ChainMatching.roots f = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro r used
    cases h : ChainMatching.readUnit true r with
    | none => rfl
    | some v =>
      have width := (linear.1 r used).1
      rw [(ChainMatching.readUnit_exact ..).mp h] at width
      simp at width
  have nothing : ChainMatching.demands f = [] := by simp [ChainMatching.demands,start]
  have matchEmpty : SemanticSupport.ChoiceMatching.decideMatch (ChainMatching.allocation []) = true := by decide +kernel
  simp [ChainMatching.reject,nothing,matchEmpty]

private def surface (f : CNF Nat) : CNF Nat :=
  CompanionCollapse.collapse (CompanionCollapse.collapse (CompanionCollapse.collapse f))

theorem oriented_prepare_surface {f : CNF Nat} (h : Ready f) :
    OrientedLinkBatch.Reduction.prepare f = surface f := by
  unfold OrientedLinkBatch.Reduction.prepare surface
  rw [buffered_batch_self (collapse_ready h).buffered]

theorem matching_prepare_surface {f : CNF Nat} (h : Ready f) :
    OrientedLinkBatch.Matching.prepare f = Layout (surface f) := by
  unfold OrientedLinkBatch.Matching.prepare surface
  rw [buffered_match_self (collapse_ready h).buffered,
    clean_self (collapse_ready (collapse_ready (collapse_ready h))).linear]

theorem layout_prepare_surface {f : CNF Nat} (h : Ready f) :
    ChainMatching.Layout.prepare f = Layout (surface f) := by
  have ready : Ready (surface f) := collapse_ready (collapse_ready (collapse_ready h))
  rw [ChainMatching.Layout.prepare,oriented_prepare_surface h,clean_self ready.linear]

theorem component_prepare_collapse {f : CNF Nat} (h : Ready f) :
    Projection.prepare f = CompanionCollapse.collapse f := by
  rw [Projection.prepare,buffered_component_self (collapse_ready h).buffered]

/-- Every decision on this class comes from the existing affine and binary consequence fallback. -/
theorem run_reaches_affine {f : CNF Nat} (h : Ready f) (present : f ≠ []) :
    Saturation.run f = PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback.run f := by
  have cH := collapse_ready h
  have cPresent := companion_nonempty h present
  have cGate := ternary_binary_false cH.linear cPresent
  have sH : Ready (surface f) := collapse_ready (collapse_ready cH)
  have sPresent : surface f ≠ [] := companion_nonempty (collapse_ready cH) (companion_nonempty cH cPresent)
  have sGate := ternary_binary_false sH.linear sPresent
  have lH := layout_ready sH
  have lGate := ternary_binary_false lH.linear (layout_nonempty sPresent)
  have noMatch := ternary_chain_false lH.linear
  have satPrepare : Saturation.prepare f = CompanionCollapse.collapse f := by
    rw [Saturation.prepare,close_is_self cH.buffered]
  simp only [Saturation.run,satPrepare,cGate,Bool.false_eq_true,ite_false,Projection.run,
    component_prepare_collapse h,OrientedLinkBatch.Matching.run,matching_prepare_surface h,
    noMatch,lGate,ChainMatching.Layout.run,layout_prepare_surface h,
    OrientedLinkBatch.Reduction.run,oriented_prepare_surface h,sGate]

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core
