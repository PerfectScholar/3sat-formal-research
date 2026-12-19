import ResidualConditionalHornGroupedAffineQuotientRecursion
import ResidualIncidenceTernaryDescentNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open SemanticSupport.SignedSaturation (rowBudget canonical_rows dedup_names)
open ParityReach (Edge)
open PinSummary.ClauseHull.Formula (unitPins)
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 4500000

private theorem arrangement_subset {r s : Row} (used : s ∈ arrangements r) : s ⊆ r := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩
  · simp [arrangements] at used
  · simp [arrangements] at used
  · simp [arrangements] at used
  · simp only [arrangements,item,List.length_cons,List.length_nil,zero_add,beq_self_eq_true,
      ite_true,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals intro l seen
              simp only [List.mem_cons,List.not_mem_nil,or_false] at seen ⊢
              tauto
  · simp [arrangements] at used

private theorem layout_name {f : Rows} {q : Row} {l : Lit}
    (offered : q ∈ layouts f) (used : l ∈ q) : l.1 ∈ f.vars := by
  obtain ⟨r,listed,perm⟩ := List.mem_flatMap.mp offered
  exact CNF.mem_vars.mpr ⟨r,listed,l.2,arrangement_subset perm used⟩

private theorem chosen_name {f : Rows} {h : Row} {l : Lit}
    (offered : h ∈ heads (layouts f)) (used : l ∈ h) : l.1 ∈ f.vars := by
  obtain ⟨r,source,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp offered)
  exact layout_name source ((List.take_sublist _ _).subset used)

private theorem third_in {r : Row} (three : r.length = 3) : item r 2 ∈ r := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩ <;> simp [List.length_cons] at three
  simp [item]

private theorem pin_name {f : Rows} {h : Row} {l : Lit}
    (offered : h ∈ heads (layouts f)) (fixed : l ∈ pins (layouts f) h) : l.1 ∈ f.vars := by
  rcases List.mem_append.mp (List.mem_dedup.mp fixed) with fromHead | fromTail
  · obtain ⟨k,used,rfl⟩ := List.mem_map.mp fromHead
    exact chosen_name (l := k) offered used
  · obtain ⟨q,listed,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp fromTail)
    have fromSource := (List.mem_filter.mp listed).1
    exact layout_name fromSource (third_in (layouts_width fromSource))

theorem branch_names {f : Rows} {h : Row} (chosen : h ∈ selected f) :
    (branchRows f h).vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,inBoard,sign,seen⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp inBoard with conditional | seed
  · rcases List.mem_append.mp conditional with fixed | restricted
    · obtain ⟨l,inPins,rfl⟩ := List.mem_map.mp fixed
      have same : (v,sign) = l := List.mem_singleton.mp seen
      subst l
      exact pin_name (selected_offered chosen) inPins
    · have remains := CNF.mem_vars.mpr ⟨r,restricted,sign,seen⟩
      exact List.mem_toFinset.mp (Finset.mem_sdiff.mp (CNF.vars_restrictList_subset f _
        (List.mem_toFinset.mpr remains))).1
  · exact CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp seed).1,sign,seen⟩

private theorem rewrite_names (f : Rows) (tags : List Edge) : (rewrite f tags).vars ⊆ f.vars := by
  let ps := ComponentCutAffineQuotient.pins tags
  let sub := f.restrictList ps
  let links := ComponentCutAffineQuotient.links tags
  let q := HornPair.quotientWith sub links
  intro v used
  change v ∈ (CNF.vars (HornPair.clean q).dedup) at used
  have original := HornPair.quotientWith_names sub links
    (HornPair.clean_names q (dedup_names _ used))
  exact List.mem_toFinset.mp (Finset.mem_sdiff.mp (CNF.vars_restrictList_subset f ps
    (List.mem_toFinset.mpr original))).1

attribute [local irreducible] branchRows rewrite work evidence in
private theorem child_as_rewrite (f : Rows) (h : Row) :
    rewritten f h = rewrite (branchRows f h)
      (evidence (work (AffineCertificate.extract f) (branchRows f h)) (branchRows f h)).2 := by
  unfold rewritten summary
  rfl

attribute [local irreducible] branchRows rewrite work evidence in
theorem child_names {f : Rows} {h : Row} (chosen : h ∈ selected f) : (rewritten f h).vars ⊆ f.vars := by
  rw [child_as_rewrite]
  intro v used
  exact branch_names chosen (rewrite_names (branchRows f h) _ used)

attribute [local irreducible] branchRows work evidence in
theorem child_unique (f : Rows) (h : Row) : (rewritten f h).Nodup := by
  rw [child_as_rewrite]
  unfold rewrite SemanticSupport.BinaryQuotient.contract
  exact List.nodup_dedup _

theorem child_count {f : Rows} (width : WidthThree f) : (selected f).length ≤ rank f := by
  have same : (f.filter fun r => r.length == 3) = SemanticSupport.SignedSaturation.wideRows f := by
    apply List.filter_congr
    intro r hr
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq]
    exact ⟨fun h => decide_eq_true (by omega),fun h => Nat.le_antisymm (width r hr) (of_decide_eq_true h)⟩
  exact (selected_count f).trans_eq (congrArg List.length same)

inductive Reachable (root : Rows) : Rows → Prop
  | start : Reachable root root
  | branch {f h} : Reachable root f → h ∈ selected f → Reachable root (rewritten f h)

theorem reachable_shape {root f : Rows} (width : WidthThree root) (path : Reachable root f) :
    WidthThree f ∧ f.vars ⊆ root.vars ∧ rank f ≤ rank root ∧ (f = root ∨ f.Nodup) := by
  induction path with
  | start => exact ⟨width,fun _ h => h,le_rfl,.inl rfl⟩
  | branch prev chosen ih =>
    exact ⟨child_width ih.1 _,fun _ h => ih.2.1 (child_names chosen h),
      (child_rank_lt ih.1 chosen).le.trans ih.2.2.1,.inr (child_unique _ _)⟩

theorem reachable_rows {root f : Rows} (width : WidthThree root) (path : Reachable root f) :
    f.length ≤ max root.length (rowBudget root) := by
  obtain ⟨_,names,few,same | unique⟩ := reachable_shape width path
  · subst f
    exact Nat.le_max_left _ _
  · exact (canonical_rows names few unique).trans (Nat.le_max_right _ _)

theorem reachable_bits {root f : Rows} (width : WidthThree root) (path : Reachable root f) :
    (encCNF f).length ≤ WidthDescent.stateBits root := by
  obtain ⟨shape,support,_,normal⟩ := reachable_shape width path
  apply WidthDescent.state_bound (root := root) (state := f) (k := 0)
  exact ⟨support,normal.imp id (fun unique => ⟨(narrow_exact f).mpr shape,unique⟩)⟩

theorem reachable_bit_budget_poly :
    PolyBounded (fun f : Rows => (encCNF f).length) WidthDescent.stateBits := by
  let size (f : Rows) := (encCNF f).length
  have n : PolyBounded size size := .self
  have base : PolyBounded size (fun f => 2*size f+1) := ((PolyBounded.const 2).mul n).add (.const 1)
  have cells := (base.mul base).mul base
  have row := ((PolyBounded.const 2).mul ((PolyBounded.const 3).mul base)).add (.const 1)
  exact n.add (cells.mul row)

#print axioms branch_names
#print axioms child_names
#print axioms child_count
#print axioms reachable_shape
#print axioms reachable_rows
#print axioms reachable_bits
#print axioms reachable_bit_budget_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion
