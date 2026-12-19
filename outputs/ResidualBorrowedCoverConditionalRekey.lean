import ResidualBorrowedCoverJointSupportNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (aliases lookup)

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000

def conditioned (table : Rows) (live : List Job) (a b : Job) : List Job :=
  pin (trimmed table live a b) (a.2,b.2)

theorem conditioned_subset (table : Rows) (live : List Job) (a b : Job) :
    conditioned table live a b ⊆ live :=
  fun _ h => (trimmed_iff.mp (List.mem_filter.mp h).1).1

theorem conditioned_scope {left : List Clause'} {table : Rows} {live : List Job}
    (scope : InScope left live) (a b : Job) : InScope left (conditioned table live a b) :=
  fun j hj => scope j (conditioned_subset table live a b hj)

theorem conditioned_swap (table : Rows) (live : List Job) (a b : Job) :
    conditioned table live a b = conditioned table live b a := by
  have same : trimmed table live a b = trimmed table live b a := by
    unfold trimmed
    exact List.filter_congr (fun _ _ => Bool.and_comm ..)
  unfold conditioned pin
  rw [same]
  exact List.filter_congr (fun _ _ => Bool.and_comm ..)

theorem safe_full_survives {left : List Clause'} {table : Rows} {live xs : List Job}
    (full : Full left live xs) (safe : Safe table xs) {a b : Job}
    (ha : a ∈ xs) (hb : b ∈ xs) : Full left (conditioned table live a b) xs := by
  refine ⟨?_,full.leftUnique,full.rightUnique,full.count⟩
  intro j hj
  have away (x : Job) (hx : x ∈ xs) : disagrees table x j = false := by
    apply Bool.eq_false_of_not_eq_true
    intro denies
    have pair := Bool.and_eq_true_iff.mp denies
    exact Bool.false_ne_true ((safe x hx j hj (bne_iff_ne.mp (Bool.and_eq_true_iff.mp pair.1).1)).symm.trans pair.2)
  have fixed (x : Job) (hx : x ∈ xs) : honors x.2 j = true := by
    by_cases eq : leftKey j = leftKey x
    · have same := List.inj_on_of_nodup_map full.leftUnique hj hx eq
      subst x
      simp [honors,rightKey]
    · exact Bool.or_eq_true_iff.mpr (Or.inl (bne_iff_ne.mpr eq))
  exact List.mem_filter.mpr ⟨trimmed_iff.mpr ⟨full.available hj,away a ha,away b hb⟩,
    Bool.and_eq_true_iff.mpr ⟨fixed a ha,fixed b hb⟩⟩

def refutes (table : Rows) (count : Nat) (live : List Job) (a b : Job) : Bool :=
  let branch := conditioned table live a b
  if reaches count branch then
    match runJoint ((table,count),branch) with
    | some none => true
    | _ => false
  else true

theorem refutes_swap (table : Rows) (count : Nat) (live : List Job) (a b : Job) :
    refutes table count live a b = refutes table count live b a := by
  unfold refutes
  rw [conditioned_swap table live a b]

theorem refutes_if_no_joint_support {table : Rows} {count : Nat} {live : List Job} {a b : Job}
    (failed : jointlySupports table count live a b = false) :
    refutes table count live a b = true := by
  change reaches count (conditioned table live a b) = false at failed
  simp [refutes,failed]

theorem refutes_if_branch_unsat {table : Rows} {count : Nat} {live : List Job} {a b : Job}
    (answer : runJoint ((table,count),conditioned table live a b) = some none) :
    refutes table count live a b = true := by
  unfold refutes
  dsimp only []
  split <;> simp [answer]

theorem safe_pair_not_refuted {left : List Clause'} {table : Rows} {live xs : List Job}
    (unique : left.Nodup) (scope : InScope left live) (full : Full left live xs)
    (safe : Safe table xs) {a b : Job} (ha : a ∈ xs) (hb : b ∈ xs) :
    refutes table left.length live a b = false := by
  have branchFull := safe_full_survives full safe ha hb
  have subScope := conditioned_scope (table := table) scope a b
  have matching := (reaches_exact subScope).mpr ⟨xs,branchFull⟩
  unfold refutes
  simp only [matching,ite_true]
  cases answer : runJoint ((table,left.length),conditioned table live a b) with
  | none => rfl
  | some v =>
    cases v with
    | none => exact (joint_unsat unique subScope answer ⟨xs,branchFull,safe⟩).elim
    | some v => rfl

def passConditional (q : Request) (labels : Edges) (d : Detail) : Bool :=
  if d.1.2 || lookup labels d.1.1.1 != lookup labels d.1.1.2 then true
  else refutes q.1.1 q.1.2 q.2 d.2.1 d.2.2

def acceptsConditional (q : Request) (labels : Edges) (ds : List Detail) : Bool :=
  ds.all (passConditional q labels)

theorem contains_joint_gate {q : Request} {labels : Edges} {ds : List Detail}
    (old : accepts q labels ds = true) : acceptsConditional q labels ds = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have previous := List.all_eq_true.mp old d hd
  unfold passDetail at previous
  unfold passConditional
  split
  next quick => rfl
  next slow =>
    rw [ite_eq_right slow, Bool.not_eq_true'] at previous
    exact refutes_if_no_joint_support previous

theorem separate_unrefuted_pair {table : Rows} {count : Nat} {live : List Job} {a b : Indexed}
    (gate : acceptsConditional ((table,count),live) (classes ((table,count),live))
      (details ((table,count),live)) = true)
    (ha : a ∈ live.zipIdx) (hb : b ∈ live.zipIdx) (distinct : a ≠ b)
    (known : kind table count live a.1 b.1 = some false)
    (notRefuted : refutes table count live a.1 b.1 = false) :
    lookup (classes ((table,count),live)) a.2 ≠ lookup (classes ((table,count),live)) b.2 := by
  intro eq
  rcases lt_trichotomy a.2 b.2 with order | indexEq | reverse
  · have passed := List.all_eq_true.mp gate _ (detail_from_pair ha hb order known)
    simp [passConditional,eq,notRefuted] at passed
  · exact distinct (List.inj_on_of_nodup_map (index_unique live) ha hb indexEq)
  · have passed := List.all_eq_true.mp gate _ (detail_from_pair hb ha reverse
      ((kind_swap table count live a.1 b.1).symm.trans known))
    have backwards := (refutes_swap table count live a.1 b.1).symm.trans notRefuted
    simp [passConditional,eq.symm,backwards] at passed

#print axioms safe_full_survives
#print axioms refutes_if_no_joint_support
#print axioms refutes_if_branch_unsat
#print axioms safe_pair_not_refuted
#print axioms contains_joint_gate
#print axioms separate_unrefuted_pair

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional
