import ResidualClosedComponentSqueezeEntry
import ResidualSignedChoiceHallCoverageAnchorBinaryTriangleHardness

/-! Compare a closed component and a component that can be opened only by fixing a port. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents

open Cslib.Logic.PL Cslib.Complexity
open TriangleBarrier (balancedAnchor anchor_shape anchor_both anchor_model balanced_triangle_covering_stalled)
open CanonicalResidual.ClosedComponentSqueeze
  (trim trim_sat trim_origin trim_removes_closed small components normalize_sat normalize_origin)
open SemanticSupport.ForcedFlood.Detach (learned_name_absent squeeze squeeze_origin squeeze_sat)
open OccurrenceComponentCount (image normalize)

set_option maxHeartbeats 1650000

private theorem no_empty_row {f : CNF Nat} (sat : f.Satisfiable) : [] ∉ f := by
  rintro used
  obtain ⟨a,model⟩ := sat
  have good := (CNF.eval_eq_true_iff ..).mp model [] used
  simp [Clause.eval_nil] at good

private theorem trim_bounded_sat {f : CNF Nat} {cap : Nat} (fit : f.distinctVars.length ≤ cap)
    (sat : f.Satisfiable) : trim cap f = [] := by
  have closed (r : Clause Nat) (picked : r ∈ TwoTerminal.localRows f f.distinctVars)
      (l : Literal Nat) (used : l ∈ r) : l.1 ∈ f.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(TwoTerminal.mem_local.mp picked).1,l.2,used⟩)
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  obtain ⟨l,hit⟩ := List.exists_mem_of_ne_nil _ (fun empty => no_empty_row ((trim_sat cap f).mpr sat) (empty ▸ used))
  have old := (trim_origin used (List.ne_nil_of_mem hit)).1
  exact trim_removes_closed fit closed _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,old,l.2,hit⟩))
    (CNF.mem_vars.mpr ⟨r,used,l.2,hit⟩)

private theorem squeeze_empty (cap : Nat) : squeeze cap [] = [] := by
  have good : (squeeze cap []).Satisfiable := (squeeze_sat _ _).mpr ⟨fun _ => false,rfl⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  have nonempty : r ≠ [] := fun same => no_empty_row good (same ▸ used)
  obtain ⟨s,inList,_⟩ := squeeze_origin used nonempty
  exact List.not_mem_nil inList

private theorem normalized_bounded_sat {f : CNF Nat} {cap : Nat} (fit : f.distinctVars.length ≤ cap)
    (sat : f.Satisfiable) : CanonicalResidual.ClosedComponentSqueeze.normalize cap f = [] := by
  rw [CanonicalResidual.ClosedComponentSqueeze.normalize,trim_bounded_sat fit sat,squeeze_empty]
  exact trim_bounded_sat (show 0 ≤ cap from Nat.zero_le cap) ⟨fun _ => false,rfl⟩

private theorem core_bounded_sat {f : CNF Nat} {cap : Nat} (fit : f.distinctVars.length ≤ cap)
    (sat : f.Satisfiable) : decideCore cap f = some true := by
  cases prior : BatchSaturation.decideCore f with
  | none =>
    rw [decideCore,retry,prior,normalized_bounded_sat fit sat]
    rfl
  | some b =>
    have isTrue := (BatchSaturation.decide_core_exact prior).mpr sat
    exact decide_core_retains cap (isTrue ▸ prior)

private theorem quotient_literal_count {f : CNF Nat} (shape : HornPair.LinearThree f) :
    (rawQuotient (normalize f)).numVars ≤ f.numVars := by
  classical
  let src := normalize f
  let q := rawQuotient src
  have three : ∀ r ∈ src,r.length = 3 :=
    OccurrenceComponentCount.normalize_three (fun r used => (shape.1 r used).1.le)
  have named : q.distinctVars.toFinset.image (parent src) ⊆ f.distinctVars.toFinset := by
    intro v read
    obtain ⟨w,inQ,rfl⟩ := Finset.mem_image.mp read
    obtain ⟨r,hr,pol,hit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (List.mem_toFinset.mp inQ))
    obtain ⟨s,hs,paired⟩ := source_of_quotient_row three hr
    have source : s ∈ f := (linear_source_recovers shape) ▸ hs
    exact List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨s,source,pol,quotient_literal_survives paired hit⟩))
  have separate : Set.InjOn (parent src) ↑q.distinctVars.toFinset := by
    intro x hx y hy eq
    exact quotient_parent_injective three (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hx))
      (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hy)) eq
  have count := Finset.card_le_card named
  rw [Finset.card_image_of_injOn separate,List.toFinset_card_of_nodup (CNF.nodup_distinctVars q),
    List.toFinset_card_of_nodup (CNF.nodup_distinctVars f),CNF.length_distinctVars,CNF.length_distinctVars] at count
  exact count

private theorem raw_prepared_balanced {f : CNF Nat} (shape : HornPair.LinearThree f)
    (both : PureSweep.BothSigns f) :
    SharedPhases.refineRows (table (image f)) = rawQuotient (normalize f) := by
  let src := normalize f
  let q := rawQuotient src
  have three : ∀ r ∈ src,r.length = 3 :=
    OccurrenceComponentCount.normalize_three (fun r used => (shape.1 r used).1.le)
  have inherited : PureSweep.BothSigns (sourceCore src) := (linear_source_recovers shape).symm ▸ both
  change narrow (PureSweep.prepare q) = q
  rw [PureSweep.prepare_of_both (quotient_both three inherited)]
  exact narrow_fixed_if_ternary (fun r used =>
    ⟨(linear_quotient_shape shape r used).1.ge,(linear_quotient_shape shape r used).2⟩)

theorem anchor_covering_comparison :
    BatchSaturation.run (image balancedAnchor) = none ∧ run 9 (image balancedAnchor) = some true := by
  have shape := anchor_shape.1
  constructor
  · exact balanced_triangle_covering_stalled shape (by decide) (fun _ h => h) anchor_both anchor_shape.2
  · have three : ∀ r ∈ normalize balancedAnchor,r.length = 3 :=
      OccurrenceComponentCount.normalize_three (fun r used => (shape.1.1 r used).1.le)
    have checked : gate (image balancedAnchor) (table (image balancedAnchor)) = true := raw_gate three
    have source : balancedAnchor.Satisfiable := ⟨_,anchor_model⟩
    have sat := (SharedPhases.refined_exact checked).mpr ((OccurrenceComponentCount.image_exact _).mpr source)
    rw [run,PureCleanup.resume,attempt,ite_eq_left checked]
    have size : (SharedPhases.refineRows (table (image balancedAnchor))).distinctVars.length ≤ 9 := by
      rw [raw_prepared_balanced shape.1 anchor_both,CNF.length_distinctVars]
      exact (quotient_literal_count shape.1).trans (by decide)
    rw [core_bounded_sat size sat]
    rfl

private def onePort : CNF Nat :=
  [[(0,false),(1,true)],[(0,false),(1,false)],[(0,true),(2,true),(3,true)]]

set_option maxRecDepth 4000 in
theorem connected_port_comparison :
    trim 1 onePort = onePort ∧
      [(0,false)] ∈ SemanticSupport.ForcedFlood.Detach.learned 1 onePort ∧
      finish (CanonicalResidual.ClosedComponentSqueeze.normalize 1 onePort) = some true := by
  have unchanged : trim 1 onePort = onePort := by
    have noSmall : small 1 onePort = [] := by decide
    simp [trim,CanonicalResidual.ClosedComponentSqueeze.trimWith,CanonicalResidual.ClosedComponentSqueeze.rejects,
      noSmall,TwoTerminal.outsideRows,TwoTerminal.touches]
  have known : [(0,false)] ∈ SemanticSupport.ForcedFlood.Detach.learned 1 onePort := by decide
  refine ⟨unchanged,known,?_⟩
  let g := CanonicalResidual.ClosedComponentSqueeze.normalize 1 onePort
  have gSat : g.Satisfiable := (normalize_sat 1 onePort).mpr ⟨fun x => x != 0,by decide⟩
  have absent : 0 ∉ g.vars := by
    intro live
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp live
    have still := (trim_origin hr (List.ne_nil_of_mem hl)).1
    rw [unchanged] at still
    exact learned_name_absent (CNF.mem_vars.mpr ⟨_,known,false,List.mem_cons_self⟩)
      (CNF.mem_vars.mpr ⟨r,still,bit,hl⟩)
  have width : g.all (fun r => decide (r.length ≤ 2)) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    apply decide_eq_true
    by_contra! bad
    have nonempty : r ≠ [] := fun empty => by simp [empty] at bad
    obtain ⟨s,hs,sub⟩ := normalize_origin hr nonempty
    have maxLen : s.length ≤ 3 := by
      simp only [onePort,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide
    have asWide : r.length = s.length := by have h := sub.length_le; omega
    have same := sub.eq_of_length asWide
    have member : (0 : Nat) ∈ g.vars := by
      simp only [onePort,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact CNF.mem_vars.mpr ⟨_,same ▸ hr,false,List.mem_cons_self⟩
      · exact CNF.mem_vars.mpr ⟨_,same ▸ hr,false,List.mem_cons_self⟩
      · exact CNF.mem_vars.mpr ⟨_,same ▸ hr,true,List.mem_cons_self⟩
    exact absent member
  have result : decidePrepared g = some true := by
    rw [decidePrepared,ite_eq_left width]
    exact congrArg some ((TwoSAT.solve_eq_true_iff _).mpr
      ⟨fun r used => of_decide_eq_true (List.all_eq_true.mp width r used),gSat⟩)
  have before : DoublePhases.stabilize g = g := by
    have noWide : wideRows g = [] := List.filter_eq_nil_iff.mpr fun r used => by
      have small := of_decide_eq_true (List.all_eq_true.mp width r used)
      simp [Nat.not_lt_of_ge small]
    change (DoublePhases.advance^[(wideRows g).length] (g,false)).1 = g
    rw [noWide]
    rfl
  rw [finish,ite_eq_right (fun h => no_empty_row gSat ((Probe.emptyRow_iff _).mp h)),
    BatchSaturation.decideCore,BatchSaturation.decideAfter,before,result]
  rfl

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents
