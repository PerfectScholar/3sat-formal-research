import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisPeerMatrixForcedTaggedDeletionEntry
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceOneOmission

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.PeerMatrix.Forced.Tagged.Deletion.Entry.AutomaticOmission

open Cslib.Logic.PL
open Dominance
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

set_option maxRecDepth 18000
set_option maxHeartbeats 800000

private def phase (n : Nat) : Cached.Position :=
  Cached.prepare (lockedOracle distinctIndex n n) (lockedDemands n n)

private theorem phase_valid {n : Nat} {q : Plan} (used : q ∈ Cached.plans (phase n)) :
    Valid (preparedLocked distinctIndex n n) q :=
  Entry.validSeed (Entry.thinFrame distinctIndex n n) (positive 3) used

private theorem phase_original {n : Nat} {q : Plan} (used : q ∈ Cached.plans (phase n)) :
    q ∈ Borrowed.plans (preparedLocked distinctIndex n n) :=
  (Synthesis.source_preparation (Entry.thinFrame distinctIndex n n) (positive 3) (lockedDemands n n)).2 ▸ used

private theorem auxiliary_kept {b : Nat} (h6 : b ≠ 6) (h7 : b ≠ 7) :
    remaining (blocker b) (positive b) = [positive 6,positive 7] := by
  simp [remaining,blocker,positive,Ne.symm h6,Ne.symm h7]

private theorem read_auxiliary {n b : Nat} (h6 : b ≠ 6) (h7 : b ≠ 7) (u : Lit) :
    Borrowed.read (preparedLocked distinctIndex n n) (blocker b) (positive b) u = some (positive 6) := by
  have localGood : Cached.stable (lockedOracle distinctIndex n n) (lockedRows n n)
      (blocker b) (positive b) (u,positive 6) = true := by
    unfold Cached.stable
    refine Bool.and_eq_true_iff.mpr ⟨Entry.paddingWorks distinctIndex n n 6,List.all_eq_true.mpr ?_⟩
    intro r hr
    apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨v,rfl⟩ := Entry.allRowLiteralsPositive hr hz
    simp [Entry.paddingWorks distinctIndex n n v]
  unfold Borrowed.read
  rw [auxiliary_kept h6 h7,rowsLocked]
  change List.find? (fun y => Borrowed.stable
    (GuardImplicationTable.build (pinned (lockedBase distinctIndex n n) (positive 3)))
    (lockedRows n n) (blocker b) (positive b) (u,y)) [positive 6,positive 7] = _
  rw [List.find?_cons_of_pos]
  rw [stableLocked]
  exact localGood

private def auxiliaryWitnessPlan (b : Nat) (w : Clause Nat) : Plan :=
  ((blocker b,positive b),((w.getD 0 (0,false),positive 6),(w.getD 1 (0,false),positive 6)))

private theorem auxiliary_witness_read {n b : Nat} (h6 : b ≠ 6) (h7 : b ≠ 7)
    {w : Clause Nat} (two : w.length = 2) :
    Borrowed.readWitness (preparedLocked distinctIndex n n) (blocker b) (positive b) w =
      some (auxiliaryWitnessPlan b w) := by
  simp [Borrowed.readWitness,two,read_auxiliary h6 h7,auxiliaryWitnessPlan]

theorem proposed_auxiliary_outputs {n b : Nat} (positiveN : 0 < n) {q : Plan}
    (used : q ∈ Cached.plans (phase n)) (row : target q = blocker b) (h6 : b ≠ 6) (h7 : b ≠ 7) :
    ∀ a ∈ [q.2.1,q.2.2], a.2 = positive 6 := by
  let p := preparedLocked distinctIndex n n
  let trial := p.2.2.findSome? (Borrowed.readWitness p (blocker b) (positive b))
  have candidate : witness (leftPlan 0) ∈ p.2.2 :=
    (left_locked_valid distinctIndex (n := n) positiveN).witness_selected
  have existsPlan : ∃ u, trial = some u := by
    cases run : trial with
    | none =>
      have fail := List.findSome?_eq_none_iff.mp run _ candidate
      have yes := auxiliary_witness_read (n := n) h6 h7 (w := witness (leftPlan 0)) (by rfl)
      rw [yes] at fail
      contradiction
    | some u => exact ⟨u,rfl⟩
  obtain ⟨u,found⟩ := existsPlan
  obtain ⟨s,hs,proposed⟩ := List.mem_filterMap.mp (phase_original used)
  have same := (Borrowed.propose_valid hs proposed).1
  rw [← same,row] at proposed
  have forAux : Borrowed.propose p (blocker b) = some u := by
    unfold Borrowed.propose
    change List.findSome? _ (positive b :: [positive 6,positive 7]) = some u
    rw [List.findSome?_cons]
    have width : (remaining (blocker b) (positive b)).length ≤ 2 := by simp [auxiliary_kept h6 h7]
    rw [ite_eq_left width]
    have fired : p.2.2.findSome? (Borrowed.readWitness p (blocker b) (positive b)) = some u := found
    rw [fired]
  have samePlan : u = q := Option.some.inj (forAux.symm.trans proposed)
  subst q
  obtain ⟨w,_,ok⟩ := List.exists_of_findSome?_eq_some found
  have two : w.length = 2 := by
    by_contra no
    simp [Borrowed.readWitness,no] at ok
  rw [auxiliary_witness_read h6 h7 two] at ok
  obtain rfl := Option.some.inj ok
  intro a ha
  rcases List.mem_pair.mp ha with rfl | rfl <;> rfl

private theorem stays_in_peer {n j : Nat} (atPeer : j < n) {q : Plan}
    (valid : Valid (preparedLocked distinctIndex n n) q) (row : target q = rightTarget j)
    {a : Move} (used : a ∈ [q.2.1,q.2.2]) :
    a.2 = positive (peerBadOutput j) ∨ a.2 = positive (rightGood j) := by
  have kept := (valid.outputs a used).1
  rw [row,peer_deletion_forced atPeer row valid] at kept
  have shape : remaining (rightTarget j) (positive (peerDrop j)) = _ := keptRight j
  rw [shape] at kept
  exact List.mem_pair.mp kept

private theorem peer_pair_works {n i j x y : Nat} (hi : i < n) (hj : j < n)
    (hx : x = peerBadOutput i ∨ x = rightGood i) (hy : y = peerBadOutput j ∨ y = rightGood j) :
    pinCompatible (lockedOracle distinctIndex n n) (positive x) (positive y) = true := by
  apply (compatible_positive (extended distinctIndex n n) x y).mpr
  intro e used ⟨a,b⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a b
  simp only [peerBadOutput,rightGood] at hx hy
  rcases List.mem_append.mp used with old | locks
  · rcases List.mem_append.mp old with prior | tags
    · rcases List.mem_append.mp prior with original | initial
      · rcases frame_edges original with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨u,k,rfl⟩ | ⟨u,k,rfl⟩ <;>
          simp only [leftHost,rightHost,peerBadOutput] at a b <;> omega
      · rcases extraShape initial with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
    · obtain ⟨k,_,h,_⟩ := taggedShape tags
      unfold tag at h
      omega
  · obtain ⟨k,_,h,_⟩ := lockShape locks
    unfold lockName cutoff at h
    omega

private theorem seed_rows {n : Nat} {q : Plan} (used : q ∈ Cached.plans (phase n)) :
    target q ∈ lockedRows n n := by
  have valid := (phase_valid used).selected
  rw [rowsLocked] at valid
  exact valid

private theorem outputs_are_positive {n : Nat} {q : Plan} (used : q ∈ Cached.plans (phase n))
    {a : Move} (ha : a ∈ [q.2.1,q.2.2]) : ∃ v, a.2 = positive v :=
  Entry.allRowLiteralsPositive (seed_rows used) (List.mem_filter.mp ((phase_valid used).outputs a ha).1).1

theorem actual_seeds_work_without_center {n : Nat} (positiveN : 0 < n) :
    OneOmission.ready (lockedOracle distinctIndex n n)
      (OneOmission.survivors (Cached.plans (phase n)) leftTarget) = true := by
  apply (OneOmission.ready_exact ..).mpr
  intro q hq r hr
  obtain ⟨seedsQ,cannotQ⟩ := List.mem_filter.mp hq
  obtain ⟨seedsR,cannotR⟩ := List.mem_filter.mp hr
  have qKind := (Entry.rowShape (seed_rows seedsQ)).resolve_left (by simpa using cannotQ)
  have rKind := (Entry.rowShape (seed_rows seedsR)).resolve_left (by simpa using cannotR)
  apply (Reachable.together_exact ..).mpr
  apply Or.inr
  intro a ha b hb _
  rcases qKind with ⟨i,hi,sameQ⟩ | ⟨k,sameQ,q6,q7⟩
  · rcases rKind with ⟨j,hj,sameR⟩ | ⟨l,sameR,r6,r7⟩
    · have xo := stays_in_peer hi (phase_valid seedsQ) sameQ ha
      have yo := stays_in_peer hj (phase_valid seedsR) sameR hb
      rcases xo with e | e <;> rcases yo with f | f <;> rw [e,f]
      · exact peer_pair_works hi hj (Or.inl rfl) (Or.inl rfl)
      · exact peer_pair_works hi hj (Or.inl rfl) (Or.inr rfl)
      · exact peer_pair_works hi hj (Or.inr rfl) (Or.inl rfl)
      · exact peer_pair_works hi hj (Or.inr rfl) (Or.inr rfl)
    · obtain ⟨v,name⟩ := outputs_are_positive seedsQ ha
      rw [name,proposed_auxiliary_outputs positiveN seedsR sameR r6 r7 b hb]
      exact Entry.paddingWorksRight distinctIndex n n v
  · obtain ⟨v,name⟩ := outputs_are_positive seedsR hb
    rw [name,proposed_auxiliary_outputs positiveN seedsQ sameQ q6 q7 a ha]
    exact Entry.paddingWorks distinctIndex n n v

theorem upgraded_projection_recovers {n : Nat} (positiveN : 0 < n) :
    ∃ extra, OneOmission.projectRows (lockedOracle distinctIndex n n) (lockedDemands n n) = some extra := by
  have available : leftTarget ∈ (Cached.plans (phase n)).map target := by
    unfold phase
    rw [Entry.actual_proposal_targets distinctIndex positiveN]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  obtain ⟨qs,found⟩ := (OneOmission.select_exact ..).mpr
    (Or.inr ⟨leftTarget,available,actual_seeds_work_without_center positiveN⟩)
  refine ⟨clauses qs,?_⟩
  rw [OneOmission.projectRows,Entry.dominance_entry_is_undecided positiveN,Option.orElse_none]
  change (OneOmission.select (lockedOracle distinctIndex n n) (Cached.plans (phase n))).map clauses = _
  rw [found]
  rfl

theorem entry_strictly_expands_projection {n : Nat} (positiveN : 0 < n) :
    Dominance.projectRows (lockedOracle distinctIndex n n) (lockedDemands n n) = none ∧
    ∃ extra, OneOmission.projectRows (lockedOracle distinctIndex n n) (lockedDemands n n) = some extra :=
  ⟨Entry.dominance_entry_is_undecided positiveN,upgraded_projection_recovers positiveN⟩

#print axioms proposed_auxiliary_outputs
#print axioms actual_seeds_work_without_center
#print axioms upgraded_projection_recovers
#print axioms entry_strictly_expands_projection

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.PeerMatrix.Forced.Tagged.Deletion.Entry.AutomaticOmission
