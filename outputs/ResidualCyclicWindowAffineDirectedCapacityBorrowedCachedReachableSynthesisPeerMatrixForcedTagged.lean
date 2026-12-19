import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisPeerMatrixForced

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.PeerMatrix.Forced.Tagged

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open Shared (compatible)

set_option maxRecDepth 18000
set_option maxHeartbeats 650000

def tag (j : Nat) : Nat := 8*j+15

def tagEdges (n : Nat) : List Edge :=
  (List.range n).flatMap fun j => [(peerBadOutput j,tag j),(rightHost j,tag j)]

def allEdges (allow : Nat → Nat → Bool) (m n : Nat) : List Edge :=
  extendedEdges allow m n ++ tagEdges n

def taggedBase (allow : Nat → Nat → Bool) (m n : Nat) : CNF Nat :=
  (allEdges allow m n).map negativeRow

def taggedOracle (allow : Nat → Nat → Bool) (m n : Nat) : PinOracle :=
  (GuardImplicationTable.build (taggedBase allow m n),positive 3)

def taggedRows (n : Nat) : CNF Nat := longRows n ++ (List.range n).map (fun j => blocker (tag j))

def taggedDemands (m n : Nat) : CNF Nat := taggedRows n ++ witnessRows m n

def preparedTagged (allow : Nat → Nat → Bool) (m n : Nat) : Borrowed.Position :=
  Borrowed.prepare (pinned (taggedBase allow m n) (positive 3)) (taggedDemands m n)

private def untagged (v : Nat) : Prop := ∀ j, v ≠ tag j

private theorem small_untagged {v : Nat} (small : v ≤ 7) : untagged v := by
  intro j eq
  simp only [tag] at eq
  omega

private theorem leftHostUntagged (i : Nat) : untagged (leftHost i) := by
  intro j eq
  simp only [leftHost,tag] at eq
  omega

private theorem leftOtherUntagged (i : Nat) : untagged (leftOther i) := by
  intro j eq
  simp only [leftOther,tag] at eq
  omega

private theorem rightHostUntagged (i : Nat) : untagged (rightHost i) := by
  intro j eq
  simp only [rightHost,tag] at eq
  omega

private theorem rightOtherUntagged (i : Nat) : untagged (rightOther i) := by
  intro j eq
  simp only [rightOther,tag] at eq
  omega

private theorem peerDropUntagged (i : Nat) : untagged (peerDrop i) := by
  intro j eq
  simp only [peerDrop,tag] at eq
  omega

private theorem peerBadUntagged (i : Nat) : untagged (peerBadOutput i) := by
  intro j eq
  simp only [peerBadOutput,tag] at eq
  omega

private theorem rightGoodUntagged (i : Nat) : untagged (rightGood i) := by
  intro j eq
  simp only [rightGood,tag] at eq
  omega

theorem earlierShape {allow : Nat → Nat → Bool} {m n : Nat} {e : Edge}
    (used : e ∈ extendedEdges allow m n) :
    untagged e.1 ∧ untagged e.2 ∧ e.1 ≠ 3 ∧ e.2 ≠ 3 ∧ e.1 ≠ e.2 := by
  rcases List.mem_append.mp used with old | block
  · have ⟨l,r,ne⟩ := frameShape old
    have ne3 (v : Nat) (p : ordinary v) : v ≠ 3 := by
      unfold ordinary at p
      omega
    refine ⟨?_,?_,ne3 _ l,ne3 _ r,ne⟩
    · rcases frame_edges old with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩
      · exact small_untagged (v := 1) (by decide)
      · exact rightHostUntagged j
      · exact leftHostUntagged i
      · exact leftHostUntagged i
    · rcases frame_edges old with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩
      · exact peerBadUntagged j
      · exact small_untagged (v := 1) (by decide)
      · exact peerBadUntagged j
      · exact rightHostUntagged j
  · rcases extraShape block with ⟨hx,hr⟩ | ⟨hx,hr⟩
    · have shape := leftShape hx
      refine ⟨?_,hr ▸ small_untagged (by decide : (4 : Nat) ≤ 7),?_,by omega,?_⟩
      · rcases shape with eq | ⟨k,_,eq⟩
        · exact eq ▸ small_untagged (by decide : (2 : Nat) ≤ 7)
        · exact eq ▸ leftOtherUntagged k
      · rcases shape with eq | ⟨k,_,eq⟩
        · omega
        · unfold leftOther at eq
          omega
      · rcases shape with eq | ⟨k,_,eq⟩
        · omega
        · unfold leftOther at eq
          omega
    · obtain ⟨k,_,shape⟩ := rightShape hx
      refine ⟨?_,hr ▸ small_untagged (by decide : (5 : Nat) ≤ 7),?_,by omega,?_⟩
      · rcases shape with eq | eq
        · exact eq ▸ rightGoodUntagged k
        · exact eq ▸ rightOtherUntagged k
      · simp only [rightGood,rightOther] at shape
        omega
      · simp only [rightGood,rightOther] at shape
        omega

theorem taggedShape {n : Nat} {e : Edge} (used : e ∈ tagEdges n) :
    ∃ j < n, e.2 = tag j ∧ (e.1 = peerBadOutput j ∨ e.1 = rightHost j) := by
  obtain ⟨j,hj,which⟩ := List.mem_flatMap.mp used
  rcases List.mem_pair.mp which with rfl | rfl
  · exact ⟨j,List.mem_range.mp hj,rfl,Or.inl rfl⟩
  · exact ⟨j,List.mem_range.mp hj,rfl,Or.inr rfl⟩

private theorem oldEdgeRules (allow : Nat → Nat → Bool) (m n : Nat) {names : List Nat}
    (fresh : ∀ j, tag j ∉ names) :
    (∀ e ∈ allEdges allow m n, ¬ (e.1 ∈ names ∧ e.2 ∈ names)) ↔
      ∀ e ∈ extendedEdges allow m n, ¬ (e.1 ∈ names ∧ e.2 ∈ names) := by
  constructor
  · intro ok e he
    exact ok e (List.mem_append_left _ he)
  · intro ok e he on
    rcases List.mem_append.mp he with old | add
    · exact ok e old on
    · obtain ⟨j,_,eq,_⟩ := taggedShape add
      exact fresh j (eq ▸ on.2)

private theorem pairKept (allow : Nat → Nat → Bool) (m n : Nat) {x y : Nat}
    (hx : untagged x) (hy : untagged y) :
    pinCompatible (taggedOracle allow m n) (positive x) (positive y) =
      pinCompatible (oracle allow m n) (positive x) (positive y) := by
  apply Bool.eq_iff_iff.mpr
  change pinCompatible (GuardImplicationTable.build ((allEdges allow m n).map negativeRow),positive 3)
      (positive x) (positive y) = true ↔
    pinCompatible (GuardImplicationTable.build ((extendedEdges allow m n).map negativeRow),positive 3)
      (positive x) (positive y) = true
  rw [compatible_positive,compatible_positive]
  apply oldEdgeRules
  intro j used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with pin | first | second
  · exact small_untagged (by decide : (3 : Nat) ≤ 7) j pin.symm
  · exact hx j first.symm
  · exact hy j second.symm

private theorem guardsKept (allow : Nat → Nat → Bool) (m n : Nat) {vs : List Nat}
    (fresh : ∀ v ∈ vs, untagged v) :
    Shared.check (taggedOracle allow m n).1 (vs.map positive) =
      Shared.check (oracle allow m n).1 (vs.map positive) := by
  apply Bool.eq_iff_iff.mpr
  change Shared.check (GuardImplicationTable.build ((allEdges allow m n).map negativeRow))
      (vs.map positive) = true ↔
    Shared.check (GuardImplicationTable.build ((extendedEdges allow m n).map negativeRow))
      (vs.map positive) = true
  rw [mutex_feasible,mutex_feasible]
  exact oldEdgeRules allow m n (fun j yes => fresh _ yes j rfl)

private theorem allPairsSelf (allow : Nat → Nat → Bool) (m n x : Nat) :
    pinCompatible (taggedOracle allow m n) (positive x) (positive x) = true := by
  apply (compatible_positive (allEdges allow m n) x x).mpr
  intro e used ⟨h,g⟩
  have edge : e.1 ≠ 3 ∧ e.2 ≠ 3 ∧ e.1 ≠ e.2 := by
    rcases List.mem_append.mp used with old | new
    · exact (earlierShape old).2.2
    · obtain ⟨j,_,hj,hx⟩ := taggedShape new
      simp only [tag,rightHost,peerBadOutput] at hj hx
      omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h g
  omega

private theorem tag_pair_iff (allow : Nat → Nat → Bool) (m n : Nat) {x j : Nat}
    (hx : untagged x) (scope : j < n) :
    pinCompatible (taggedOracle allow m n) (positive x) (positive (tag j)) = true ↔
      x ≠ peerBadOutput j ∧ x ≠ rightHost j := by
  change pinCompatible (GuardImplicationTable.build ((allEdges allow m n).map negativeRow),positive 3)
    (positive x) (positive (tag j)) = true ↔ _
  rw [compatible_positive]
  constructor
  · intro ok
    constructor <;> intro eq <;> subst x
    · exact ok (peerBadOutput j,tag j) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr scope,by simp⟩))
        ⟨by simp,by simp⟩
    · exact ok (rightHost j,tag j) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr scope,by simp⟩))
        ⟨by simp,by simp⟩
  · intro ⟨avoidOutput,avoidHost⟩ e used ⟨first,second⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at first second
    rcases List.mem_append.mp used with old | new
    · obtain ⟨a,b,c,d,ne⟩ := earlierShape old
      rcases first with f | f | f
      · exact c f
      · rcases second with g | g | g
        · exact d g
        · exact ne (f.trans g.symm)
        · exact b j g
      · exact a j f
    · obtain ⟨k,_,eq,side⟩ := taggedShape new
      have same : k = j := by
        rcases second with g | g | g
        · simp only [tag] at eq
          omega
        · exact (hx k (g.symm.trans eq)).elim
        · simp only [tag] at eq g
          omega
      subst k
      rcases first with f | f | f <;>
        simp only [rightHost,peerBadOutput,tag] at f side avoidOutput avoidHost <;> omega

private theorem trimTagged (allow : Nat → Nat → Bool) (m n : Nat) (vs : List Nat) :
    Cached.trim (taggedOracle allow m n) (vs.map positive) = vs.map positive := by
  apply List.filter_eq_self.mpr
  intro z used
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp used
  exact allPairsSelf allow m n x

theorem prepared_rows_exact (allow : Nat → Nat → Bool) (m n : Nat) :
    (Cached.prepare (taggedOracle allow m n) (taggedDemands m n)).2 =
      (taggedRows n,witnessRows m n) := by
  have noTrim : (taggedDemands m n).map (Cached.trim (taggedOracle allow m n)) =
      taggedDemands m n := by
    calc
      _ = (taggedDemands m n).map id := by
        apply List.map_congr_left
        intro r used
        rcases List.mem_append.mp used with long | short
        · rcases List.mem_append.mp long with prior | newer
          · rcases List.mem_append.mp prior with old | added
            · rcases List.mem_cons.mp old with rfl | other
              · exact trimTagged allow m n [0,1,2]
              · obtain ⟨j,_,rfl⟩ := List.mem_map.mp other
                exact trimTagged allow m n [peerDrop j,peerBadOutput j,rightGood j]
            · rcases List.mem_pair.mp added with rfl | rfl
              · exact trimTagged allow m n [4,6,7]
              · exact trimTagged allow m n [5,6,7]
          · obtain ⟨j,_,rfl⟩ := List.mem_map.mp newer
            exact trimTagged allow m n [tag j,6,7]
        · rcases List.mem_append.mp short with left | right
          · obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
            exact trimTagged allow m n [leftHost i,leftOther i]
          · obtain ⟨j,_,rfl⟩ := List.mem_map.mp right
            exact trimTagged allow m n [rightHost j,rightOther j]
      _ = _ := List.map_id _
  simp only [Cached.prepare,noTrim]
  simp [taggedDemands,taggedRows,longRows,targetRows,witnessRows,leftTarget,rightTarget,blocker,
    witness,leftPlan,rightPlan,List.filter_map,Function.comp_def]

private theorem thinTagged (allow : Nat → Nat → Bool) (m n : Nat) : Binary (taggedBase allow m n) := by
  intro r used
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
  exact le_rfl

theorem rowsTagged (allow : Nat → Nat → Bool) (m n : Nat) :
    (preparedTagged allow m n).2 = (taggedRows n,witnessRows m n) :=
  (Synthesis.source_preparation (thinTagged allow m n) (positive 3) (taggedDemands m n)).1.symm.trans
    (prepared_rows_exact allow m n)

theorem stableTagged (allow : Nat → Nat → Bool) (m n : Nat) (r : Clause Nat) (d : Lit) (a : Move) :
    Borrowed.stable (GuardImplicationTable.build (pinned (taggedBase allow m n) (positive 3)))
      (taggedRows n) r d a =
    Cached.stable (taggedOracle allow m n) (taggedRows n) r d a := by
  have eq x y : pinCompatible (taggedOracle allow m n) x y =
      compatible (GuardImplicationTable.build (pinned (taggedBase allow m n) (positive 3))) x y :=
    pin_compatible_exact (thinTagged allow m n) (positive 3) x y
  simp only [Cached.stable,Borrowed.stable,eq]

private theorem priorRowName {n : Nat} {r : Clause Nat} (used : r ∈ longRows n) {z : Lit} (inRow : z ∈ r) :
    ∃ x, z = positive x ∧ untagged x := by
  rcases List.mem_append.mp used with old | added
  · rcases List.mem_cons.mp old with rfl | other
    · obtain ⟨x,rfl,hx⟩ := in_positive_triple inRow
      exact ⟨x,rfl,small_untagged (by omega)⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp other
      obtain ⟨x,rfl,hx⟩ := in_positive_triple inRow
      rcases hx with rfl | rfl | rfl
      · exact ⟨_,rfl,peerDropUntagged j⟩
      · exact ⟨_,rfl,peerBadUntagged j⟩
      · exact ⟨_,rfl,rightGoodUntagged j⟩
  · rcases List.mem_pair.mp added with rfl | rfl <;>
      obtain ⟨x,rfl,hx⟩ := in_positive_triple inRow <;>
      exact ⟨x,rfl,small_untagged (by omega)⟩

private theorem stableExtends {allow : Nat → Nat → Bool} {m n : Nat} {r : Clause Nat} {d h x : Nat}
    (ud : untagged d) (uh : untagged h) (ux : untagged x) (ox : ordinary x)
    (baseline : Cached.stable (oracle allow m n) (longRows n) r (positive d) (positive h,positive x) = true)
    (onTag : ∀ j < n, (x = peerBadOutput j ∨ x = rightHost j) →
      h = peerBadOutput j ∨ h = rightHost j) :
    Cached.stable (taggedOracle allow m n) (taggedRows n) r (positive d) (positive h,positive x) = true := by
  unfold Cached.stable
  refine Bool.and_eq_true_iff.mpr ⟨allPairsSelf allow m n x,List.all_eq_true.mpr ?_⟩
  intro s used
  rcases List.mem_append.mp used with old | extra
  · have prior := List.all_eq_true.mp (Bool.and_eq_true_iff.mp baseline).2 s old
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp prior with same | rest
    · exact Or.inl same
    · apply Or.inr
      apply List.all_eq_true.mpr
      intro z hz
      obtain ⟨y,rfl,uy⟩ := priorRowName old hz
      rw [pairKept allow m n ud uy,pairKept allow m n uh uy,pairKept allow m n ux uy]
      exact List.all_eq_true.mp rest (positive y) hz
  · obtain ⟨j,scope,rfl⟩ := List.mem_map.mp extra
    have atPeer := List.mem_range.mp scope
    apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨y,rfl,hy⟩ := in_positive_triple hz
    rcases hy with rfl | rfl | rfl
    · by_cases host : pinCompatible (taggedOracle allow m n) (positive h) (positive (tag j)) = true
      · have clean := (tag_pair_iff allow m n uh atPeer).mp host
        have ok := (tag_pair_iff allow m n ux atPeer).mpr
          ⟨fun bad => (onTag j atPeer (Or.inl bad)).elim clean.1 clean.2,
            fun bad => (onTag j atPeer (Or.inr bad)).elim clean.1 clean.2⟩
        simp [ok]
      · have no := Bool.eq_false_iff.mpr host
        simp [no]
    · have fill := (guardedPair allow m n (b := 6) ox (by decide) (by decide)).mpr
        ⟨by intro eq; contradiction,by intro eq; contradiction⟩
      rw [pairKept allow m n ux (small_untagged (by decide : (6 : Nat) ≤ 7))]
      simp [fill]
    · have fill := (guardedPair allow m n (b := 7) ox (by decide) (by decide)).mpr
        ⟨by intro eq; contradiction,by intro eq; contradiction⟩
      rw [pairKept allow m n ux (small_untagged (by decide : (7 : Nat) ≤ 7))]
      simp [fill]

theorem leftStillStable {allow : Nat → Nat → Bool} {m n i : Nat} (inside : i < m) (other : Bool) :
    Cached.stable (taggedOracle allow m n) (taggedRows n) leftTarget (positive 0)
      (if other then (leftPlan i).2.2 else (leftPlan i).2.1) = true := by
  have d := small_untagged (by decide : (0 : Nat) ≤ 7)
  cases other
  · change Cached.stable _ _ leftTarget (positive 0) (positive (leftHost i),positive 1) = true
    apply stableExtends d (leftHostUntagged i) (small_untagged (by decide)) (Or.inl (by decide))
      (left_move_remains inside false)
    intro j _ eq
    simp only [peerBadOutput,rightHost] at eq
    omega
  · change Cached.stable _ _ leftTarget (positive 0) (positive (leftOther i),positive 2) = true
    apply stableExtends d (leftOtherUntagged i) (small_untagged (by decide)) (Or.inl (by decide))
      (left_move_remains inside true)
    intro j _ eq
    simp only [peerBadOutput,rightHost] at eq
    omega

theorem rightStillStable {allow : Nat → Nat → Bool} {m n j : Nat} (atPeer : j < n) (other : Bool) :
    Cached.stable (taggedOracle allow m n) (taggedRows n) (rightTarget j) (positive (peerDrop j))
      (if other then (rightPlan j).2.2 else (rightPlan j).2.1) = true := by
  cases other
  · change Cached.stable _ _ (rightTarget j) (positive (peerDrop j))
      (positive (rightHost j),positive (peerBadOutput j)) = true
    apply stableExtends (peerDropUntagged j) (rightHostUntagged j) (peerBadUntagged j)
      (Or.inr (by simp [peerBadOutput])) (right_move_remains atPeer false)
    intro k _ eq
    have same : j = k := by
      simp only [peerBadOutput,rightHost] at eq
      omega
    exact Or.inr (congrArg rightHost same)
  · change Cached.stable _ _ (rightTarget j) (positive (peerDrop j))
      (positive (rightOther j),positive (rightGood j)) = true
    apply stableExtends (peerDropUntagged j) (rightOtherUntagged j) (rightGoodUntagged j)
      (Or.inr (by simp [rightGood])) (right_move_remains atPeer true)
    intro k _ eq
    simp only [peerBadOutput,rightHost,rightGood] at eq
    omega

theorem left_tagged_valid (allow : Nat → Nat → Bool) {m n i : Nat} (inside : i < m) :
    Valid (preparedTagged allow m n) (leftPlan i) := by
  constructor
  · rw [rowsTagged]
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  · rw [rowsTagged]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr inside))
  · simp [remaining,target,dropped,leftPlan,leftTarget,positive]
  · intro move used
    rw [rowsTagged]
    change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (taggedBase allow m n) (positive 3))) _ _ _ _ = _
    rw [stableTagged]
    rcases List.mem_pair.mp used with rfl | rfl
    · exact ⟨by simp [remaining,target,dropped,leftPlan,leftTarget,positive],leftStillStable inside false⟩
    · exact ⟨by simp [remaining,target,dropped,leftPlan,leftTarget,positive],leftStillStable inside true⟩

theorem right_tagged_valid (allow : Nat → Nat → Bool) {m n j : Nat} (atPeer : j < n) :
    Valid (preparedTagged allow m n) (rightPlan j) := by
  have used := List.mem_range.mpr atPeer
  constructor
  · rw [rowsTagged]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem used)))
  · rw [rowsTagged]
    exact List.mem_append_right _ (List.mem_map_of_mem used)
  · rw [keptRight]
    rfl
  · intro move selected
    rw [rowsTagged,keptRight]
    change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (taggedBase allow m n) (positive 3))) _ _ _ _ = _
    rw [stableTagged]
    rcases List.mem_pair.mp selected with rfl | rfl
    · exact ⟨by simp [rightPlan],rightStillStable atPeer false⟩
    · exact ⟨by simp [rightPlan],rightStillStable atPeer true⟩


private theorem taggedOutputs {allow : Nat → Nat → Bool} {m n : Nat} {q : Plan} (good : Valid (preparedTagged allow m n) q) :
    q.2.1.2 ∈ remaining (target q) (dropped q) ∧
    Cached.stable (taggedOracle allow m n) (taggedRows n) (target q) (dropped q) q.2.1 = true := by
  obtain ⟨out,h⟩ := good.outputs q.2.1 (by simp)
  rw [rowsTagged] at h
  change Borrowed.stable (GuardImplicationTable.build (pinned (taggedBase allow m n) (positive 3))) _ _ _ _ = _ at h
  rw [stableTagged] at h
  exact ⟨out,h⟩

theorem stableTransfers {o : PinOracle} {rs : CNF Nat} {r s : Clause Nat} {d z : Lit} {a : Move}
    (stable : Cached.stable o rs r d a = true) (used : s ∈ rs) (different : s ≠ r) (probe : z ∈ s)
    (dropFit : pinCompatible o d z = true) (hostFit : pinCompatible o a.1 z = true) :
    pinCompatible o a.2 z = true := by
  have checks := List.all_eq_true.mp (Bool.and_eq_true_iff.mp stable).2 s used
  have transfers := (Bool.or_eq_true_iff.mp checks).resolve_left (fun e => different (beq_iff_eq.mp e))
  have once := List.all_eq_true.mp transfers z probe
  simpa only [dropFit,hostFit,Bool.not_true,Bool.false_or] using once

private theorem catalogWitness {allow : Nat → Nat → Bool} {m n : Nat} {q : Plan}
    (good : Valid (preparedTagged allow m n) q) :
    (∃ i < m, witness q = witness (leftPlan i)) ∨ (∃ j < n, witness q = witness (rightPlan j)) := by
  have seen := good.witness_selected
  rw [rowsTagged] at seen
  rcases List.mem_append.mp seen with left | right
  · obtain ⟨i,hi,eq⟩ := List.mem_map.mp left
    exact Or.inl ⟨i,List.mem_range.mp hi,eq.symm⟩
  · obtain ⟨j,hj,eq⟩ := List.mem_map.mp right
    exact Or.inr ⟨j,List.mem_range.mp hj,eq.symm⟩

private theorem firstFromLeft {q : Plan} {i : Nat} (eq : witness q = witness (leftPlan i)) :
    q.2.1.1 = positive (leftHost i) :=
  congrArg (fun r => r.headD (positive 0)) eq

private theorem firstFromRight {q : Plan} {j : Nat} (eq : witness q = witness (rightPlan j)) :
    q.2.1.1 = positive (rightHost j) :=
  congrArg (fun r => r.headD (positive 0)) eq

private theorem nonforbiddenHost {m n h : Nat} (shape : (∃ i, h = leftHost i) ∨ (∃ j, h = rightHost j)) :
    ordinary h ∧ untagged h ∧ h ∉ leftForbidden m ∧ h ∉ rightForbidden n := by
  have hl : h ∉ leftForbidden m := by
    intro hit
    have fromLeft := leftShape hit
    rcases shape with ⟨i,rfl⟩ | ⟨j,rfl⟩ <;>
      rcases fromLeft with eq | ⟨k,_,eq⟩ <;>
      simp only [leftHost,rightHost,leftOther] at eq <;> omega
  have hr : h ∉ rightForbidden n := by
    intro hit
    obtain ⟨k,_,fromRight⟩ := rightShape hit
    rcases shape with ⟨i,rfl⟩ | ⟨j,rfl⟩ <;>
      simp only [leftHost,rightHost,rightGood,rightOther] at fromRight <;> omega
  rcases shape with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · exact ⟨Or.inr (by simp [leftHost]),leftHostUntagged i,hl,hr⟩
  · exact ⟨Or.inr (by simp [rightHost]),rightHostUntagged j,hl,hr⟩

private theorem firstHostShape {allow : Nat → Nat → Bool} {m n : Nat} {q : Plan}
    (good : Valid (preparedTagged allow m n) q) :
    ∃ h, q.2.1.1 = positive h ∧ ordinary h ∧ untagged h ∧ h ∉ leftForbidden m ∧ h ∉ rightForbidden n := by
  rcases catalogWitness good with ⟨i,_,eq⟩ | ⟨j,_,eq⟩
  · exact ⟨leftHost i,firstFromLeft eq,nonforbiddenHost (Or.inl ⟨i,rfl⟩)⟩
  · exact ⟨rightHost j,firstFromRight eq,nonforbiddenHost (Or.inr ⟨j,rfl⟩)⟩

private theorem pairBlockFour {allow : Nat → Nat → Bool} {m n x : Nat} (ord : ordinary x) (clean : untagged x) :
    pinCompatible (taggedOracle allow m n) (positive x) (positive 4) = true ↔ x ∉ leftForbidden m := by
  rw [pairKept allow m n clean (small_untagged (by decide : (4 : Nat) ≤ 7))]
  exact (guardedPair allow m n ord (by decide) (by decide)).trans (by simp)

private theorem pairBlockFive {allow : Nat → Nat → Bool} {m n x : Nat} (ord : ordinary x) (clean : untagged x) :
    pinCompatible (taggedOracle allow m n) (positive x) (positive 5) = true ↔ x ∉ rightForbidden n := by
  rw [pairKept allow m n clean (small_untagged (by decide : (5 : Nat) ≤ 7))]
  exact (guardedPair allow m n ord (by decide) (by decide)).trans (by simp)

private theorem center_first_forced {allow : Nat → Nat → Bool} {m n : Nat} {q : Plan}
    (rq : target q = leftTarget) (dq : dropped q = positive 0)
    (good : Valid (preparedTagged allow m n) q) : q.2.1.2 = positive 1 := by
  obtain ⟨inRow,stable⟩ := taggedOutputs good
  rw [rq,dq] at inRow stable
  have choices : q.2.1.2 = positive 1 ∨ q.2.1.2 = positive 2 := by
    simpa [remaining,leftTarget,positive] using inRow
  rcases choices with yes | alternative
  · exact yes
  · obtain ⟨h,hq,ord,clean,notL,_⟩ := firstHostShape good
    have dropFits : pinCompatible (taggedOracle allow m n) (positive 0) (positive 4) = true := by
      apply (pairBlockFour (Or.inl (by decide)) (small_untagged (by decide : (0 : Nat) ≤ 7))).mpr
      intro bad
      rcases leftShape bad with eq | ⟨j,_,eq⟩
      · omega
      · unfold leftOther at eq
        omega
    have hostFits : pinCompatible (taggedOracle allow m n) q.2.1.1 (positive 4) = true := by
      rw [hq]
      exact (pairBlockFour ord clean).mpr notL
    have used : blocker 4 ∈ taggedRows n := List.mem_append_left _ (List.mem_append_right _ (by simp))
    have ok := stableTransfers stable used (by decide : blocker 4 ≠ leftTarget) (by simp [blocker]) dropFits hostFits
    rw [alternative] at ok
    exact ((pairBlockFour (Or.inl (by decide)) (small_untagged (by decide : (2 : Nat) ≤ 7))).mp ok
      List.mem_cons_self).elim

private theorem peer_first_forced {allow : Nat → Nat → Bool} {m n j : Nat} {q : Plan}
    (atPeer : j < n) (rq : target q = rightTarget j) (dq : dropped q = positive (peerDrop j))
    (good : Valid (preparedTagged allow m n) q) : q.2.1.2 = positive (peerBadOutput j) := by
  obtain ⟨inRow,stable⟩ := taggedOutputs good
  rw [rq,dq] at inRow stable
  have choices : q.2.1.2 = positive (peerBadOutput j) ∨ q.2.1.2 = positive (rightGood j) := by
    have kept : remaining (rightTarget j) (positive (peerDrop j)) = _ := keptRight j
    rw [kept] at inRow
    exact List.mem_pair.mp inRow
  rcases choices with yes | alternative
  · exact yes
  · obtain ⟨h,hq,ord,clean,_,notR⟩ := firstHostShape good
    have dropFits : pinCompatible (taggedOracle allow m n) (positive (peerDrop j)) (positive 5) = true := by
      apply (pairBlockFive (Or.inr (by simp [peerDrop])) (peerDropUntagged j)).mpr
      intro bad
      obtain ⟨k,_,eq⟩ := rightShape bad
      simp only [peerDrop,rightGood,rightOther] at eq
      omega
    have hostFits : pinCompatible (taggedOracle allow m n) q.2.1.1 (positive 5) = true := by
      rw [hq]
      exact (pairBlockFive ord clean).mpr notR
    have used : blocker 5 ∈ taggedRows n := List.mem_append_left _ (List.mem_append_right _ (by simp))
    have distinct : blocker 5 ≠ rightTarget j := by
      intro same
      have x : (5 : Nat) = peerDrop j := congrArg (fun r => (r.headD (positive 0)).1) same
      simp only [peerDrop] at x
      omega
    have ok := stableTransfers stable used distinct (by simp [blocker]) dropFits hostFits
    rw [alternative] at ok
    have no := (pairBlockFive (Or.inr (by simp [rightGood])) (rightGoodUntagged j)).mp ok
    exact (no (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr atPeer,by simp⟩)).elim

theorem peer_only_own_witness {allow : Nat → Nat → Bool} {m n j : Nat} {q : Plan}
    (atPeer : j < n) (rq : target q = rightTarget j) (dq : dropped q = positive (peerDrop j))
    (good : Valid (preparedTagged allow m n) q) :
    witness q = witness (rightPlan j) ∧ q.2.1.2 = positive (peerBadOutput j) := by
  have first := peer_first_forced atPeer rq dq good
  refine ⟨?_,first⟩
  have dropFit : pinCompatible (taggedOracle allow m n) (positive (peerDrop j)) (positive (tag j)) = true := by
    apply (tag_pair_iff allow m n (peerDropUntagged j) atPeer).mpr
    simp [peerDrop,peerBadOutput,rightHost]
  have clash (h : Nat) (clean : untagged h) (not1 : h ≠ peerBadOutput j) (not2 : h ≠ rightHost j)
      (hq : q.2.1.1 = positive h) : False := by
    have hostFit : pinCompatible (taggedOracle allow m n) q.2.1.1 (positive (tag j)) = true := by
      rw [hq]
      exact (tag_pair_iff allow m n clean atPeer).mpr ⟨not1,not2⟩
    have stable := (taggedOutputs good).2
    rw [rq,dq] at stable
    have used : blocker (tag j) ∈ taggedRows n :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr atPeer))
    have distinct : blocker (tag j) ≠ rightTarget j := by
      intro same
      have x : tag j = peerDrop j := congrArg (fun r => (r.headD (positive 0)).1) same
      simp [tag,peerDrop] at x
    have ok := stableTransfers stable used distinct (by simp [blocker]) dropFit hostFit
    rw [first] at ok
    exact ((tag_pair_iff allow m n (peerBadUntagged j) atPeer).mp ok).1 rfl
  rcases catalogWitness good with ⟨i,_,isLeft⟩ | ⟨k,_,isRight⟩
  · exact (clash (leftHost i) (leftHostUntagged i)
      (by simp only [leftHost,peerBadOutput]; omega)
      (by simp only [leftHost,rightHost]; omega) (firstFromLeft isLeft)).elim
  · by_cases same : k = j
    · exact same ▸ isRight
    · exact (clash (rightHost k) (rightHostUntagged k)
        (by simp only [rightHost,peerBadOutput]; omega)
        (by simp only [rightHost]; omega) (firstFromRight isRight)).elim

private theorem oldPairWithBad (allow : Nat → Nat → Bool) (m n k : Nat) {x : Nat}
    (which : x = 0 ∨ x = rightHost k) :
    pinCompatible (view allow m n) (positive x) (positive (peerBadOutput k)) = true := by
  apply (compatible_positive (edges allow m n) x (peerBadOutput k)).mpr
  intro e used ⟨a,b⟩
  rcases frame_edges used with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,peerBadOutput,leftHost,rightHost] at a b which <;> omega

private theorem taggedPairWithBad (allow : Nat → Nat → Bool) (m n k : Nat) {x : Nat}
    (which : x = 0 ∨ x = rightHost k) :
    pinCompatible (taggedOracle allow m n) (positive x) (positive (peerBadOutput k)) = true := by
  have ordinaryX : ordinary x := by
    rcases which with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (by simp [rightHost])
  have fresh : untagged x := by
    rcases which with rfl | rfl
    · exact small_untagged (by decide)
    · exact rightHostUntagged k
  rw [pairKept allow m n fresh (peerBadUntagged k),
    pairAgrees allow m n ordinaryX (Or.inr (by simp [peerBadOutput]))]
  exact oldPairWithBad allow m n k which

theorem center_only_center_witnesses {allow : Nat → Nat → Bool} {m n : Nat} {q : Plan}
    (rq : target q = leftTarget) (dq : dropped q = positive 0)
    (good : Valid (preparedTagged allow m n) q) :
    ∃ i < m, witness q = witness (leftPlan i) ∧ q.2.1.2 = positive 1 := by
  have first := center_first_forced rq dq good
  rcases catalogWitness good with ⟨i,hi,h⟩ | ⟨k,scope,h⟩
  · exact ⟨i,hi,h,first⟩
  · have stable := (taggedOutputs good).2
    rw [rq,dq] at stable
    have used : rightTarget k ∈ taggedRows n := List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr scope))))
    have distinct : rightTarget k ≠ leftTarget := by
      intro same
      have x : peerDrop k = (0 : Nat) := congrArg (fun r => (r.headD (positive 0)).1) same
      simp only [peerDrop] at x
      omega
    have fit : pinCompatible (taggedOracle allow m n) q.2.1.1 (positive (peerBadOutput k)) = true := by
      rw [firstFromRight h]
      exact taggedPairWithBad allow m n k (Or.inr rfl)
    have yes := stableTransfers stable used distinct (by simp [rightTarget])
      (taggedPairWithBad allow m n k (Or.inl rfl)) fit
    rw [first,pairKept allow m n (small_untagged (by decide : (1 : Nat) ≤ 7)) (peerBadUntagged k),
      first_outputs_clash allow scope] at yes
    contradiction


private def plainLit (l : Lit) : Prop := ∃ x, l = positive x ∧ untagged x

private def plainPlan (q : Plan) : Prop :=
  plainLit (dropped q) ∧ ∀ move ∈ [q.2.1,q.2.2], plainLit move.1 ∧ plainLit move.2

private theorem leftPlain (i : Nat) : plainPlan (leftPlan i) := by
  refine ⟨⟨0,rfl,small_untagged (by decide)⟩,?_⟩
  intro move used
  rcases List.mem_pair.mp used with rfl | rfl
  · exact ⟨⟨_,rfl,leftHostUntagged i⟩,⟨1,rfl,small_untagged (by decide)⟩⟩
  · exact ⟨⟨_,rfl,leftOtherUntagged i⟩,⟨2,rfl,small_untagged (by decide)⟩⟩

private theorem rightPlain (j : Nat) : plainPlan (rightPlan j) := by
  refine ⟨⟨_,rfl,peerDropUntagged j⟩,?_⟩
  intro move used
  rcases List.mem_pair.mp used with rfl | rfl
  · exact ⟨⟨_,rfl,rightHostUntagged j⟩,⟨_,rfl,peerBadUntagged j⟩⟩
  · exact ⟨⟨_,rfl,rightOtherUntagged j⟩,⟨_,rfl,rightGoodUntagged j⟩⟩

private theorem full_guard_kept (allow : Nat → Nat → Bool) (m n : Nat) {q r : Plan} {x y : Move}
    (qd : plainLit (dropped q)) (rd : plainLit (dropped r))
    (xh : plainLit x.1) (yh : plainLit y.1) :
    Shared.check (taggedOracle allow m n).1 (Reachable.antecedents (taggedOracle allow m n).2 q r x y) =
      Shared.check (oracle allow m n).1 (Reachable.antecedents (oracle allow m n).2 q r x y) := by
  obtain ⟨d,hd,ud⟩ := qd
  obtain ⟨e,he,ue⟩ := rd
  obtain ⟨u,hu,uu⟩ := xh
  obtain ⟨v,hv,uv⟩ := yh
  change Shared.check (taggedOracle allow m n).1 [positive 3,dropped q,dropped r,x.1,y.1] =
    Shared.check (oracle allow m n).1 [positive 3,dropped q,dropped r,x.1,y.1]
  rw [hd,he,hu,hv]
  apply guardsKept (vs := [3,d,e,u,v])
  intro a used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl
  · exact small_untagged (by decide)
  · exact ud
  · exact ue
  · exact uu
  · exact uv

private theorem outputsKept (allow : Nat → Nat → Bool) (m n : Nat) {x y : Lit}
    (xl : plainLit x) (yl : plainLit y) :
    pinCompatible (taggedOracle allow m n) x y = pinCompatible (oracle allow m n) x y := by
  obtain ⟨u,rfl,ou⟩ := xl
  obtain ⟨v,rfl,ov⟩ := yl
  exact pairKept allow m n ou ov

private theorem togetherKept (allow : Nat → Nat → Bool) (m n : Nat) {q r : Plan}
    (qPlain : plainPlan q) (rPlain : plainPlan r) :
    Reachable.together (taggedOracle allow m n) q r = Reachable.together (oracle allow m n) q r := by
  apply Bool.eq_iff_iff.mpr
  simp only [Reachable.together_exact]
  apply or_congr Iff.rfl
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro hx
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro hy
  rw [full_guard_kept allow m n qPlain.1 rPlain.1 (qPlain.2 x hx).1 (rPlain.2 y hy).1,
    outputsKept allow m n (qPlain.2 x hx).2 (rPlain.2 y hy).2]

theorem original_plans_still_compatible (allow : Nat → Nat → Bool) {m n i j : Nat}
    (inside : i < m) (atPeer : j < n) :
    Reachable.together (taggedOracle allow m n) (leftPlan i) (rightPlan j) = !(allow i j) := by
  rw [togetherKept allow m n (leftPlain i) (rightPlain j),original_outputs_table allow inside atPeer]

theorem tagged_peers_combine (allow : Nat → Nat → Bool) (m n j k : Nat) :
    Reachable.together (taggedOracle allow m n) (rightPlan j) (rightPlan k) = true := by
  rw [togetherKept allow m n (rightPlain j) (rightPlain k),peers_remain_compatible]

private theorem firstGuardExact (allow : Nat → Nat → Bool) {m n i j : Nat} (inside : i < m) (atPeer : j < n) :
    Shared.check (taggedOracle allow m n).1 ((probes i j).map positive) = allow i j := by
  have noTag : ∀ v ∈ probes i j, untagged v := by
    intro v used
    simp only [probes,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl
    · exact small_untagged (by decide)
    · exact small_untagged (by decide)
    · exact peerDropUntagged j
    · exact leftHostUntagged i
    · exact rightHostUntagged j
  rw [guardsKept allow m n noTag]
  have same : Shared.check (oracle allow m n).1 ((probes i j).map positive) =
      Shared.check (view allow m n).1 ((probes i j).map positive) := by
    apply Bool.eq_iff_iff.mpr
    change Shared.check (GuardImplicationTable.build ((extendedEdges allow m n).map negativeRow))
        ((probes i j).map positive) = true ↔
      Shared.check (GuardImplicationTable.build ((edges allow m n).map negativeRow))
        ((probes i j).map positive) = true
    rw [mutex_feasible,mutex_feasible]
    constructor
    · intro good e used
      exact good e (List.mem_append_left _ used)
    · intro good e used ⟨a,b⟩
      rcases List.mem_append.mp used with old | new
      · exact good e old ⟨a,b⟩
      · rcases extraShape new with ⟨_,h⟩ | ⟨_,h⟩ <;>
          simp only [probes,List.mem_cons,List.not_mem_nil,or_false,peerDrop,leftHost,rightHost] at b <;> omega
  exact same.trans (arbitrary_guard_matrix allow inside atPeer)

theorem arbitrary_witness_choices_cannot_bypass {allow : Nat → Nat → Bool} {m n i j : Nat} {q r : Plan}
    (inside : i < m) (atPeer : j < n)
    (qValid : Valid (preparedTagged allow m n) q) (rValid : Valid (preparedTagged allow m n) r)
    (qTarget : target q = leftTarget) (qDrop : dropped q = positive 0) (qWitness : witness q = witness (leftPlan i))
    (rTarget : target r = rightTarget j) (rDrop : dropped r = positive (peerDrop j))
    (safe : Reachable.together (taggedOracle allow m n) q r = true) : allow i j = false := by
  have qOut := center_first_forced qTarget qDrop qValid
  obtain ⟨rWitness,rOut⟩ := peer_only_own_witness atPeer rTarget rDrop rValid
  have notSame : q ≠ r := by
    intro same
    have equal := qDrop.symm.trans ((congrArg dropped same).trans rDrop)
    have x : (0 : Nat) = peerDrop j := congrArg Prod.fst equal
    simp only [peerDrop] at x
    omega
  have checks := (Reachable.together_exact ..).mp safe |>.resolve_left notSame
  apply Bool.eq_false_iff.mpr
  intro forbidden
  have canMeet : Shared.check (taggedOracle allow m n).1
      (Reachable.antecedents (taggedOracle allow m n).2 q r q.2.1 r.2.1) = true := by
    change Shared.check (taggedOracle allow m n).1 [positive 3,dropped q,dropped r,q.2.1.1,r.2.1.1] = true
    rw [qDrop,rDrop,firstFromLeft qWitness,firstFromRight rWitness]
    exact (firstGuardExact allow inside atPeer).trans forbidden
  have live := checks _ (by simp) _ (by simp) canMeet
  rw [qOut,rOut,pairKept allow m n (small_untagged (by decide : (1 : Nat) ≤ 7)) (peerBadUntagged j),
    first_outputs_clash allow atPeer] at live
  contradiction

/-- All witness rows in the actual prepared position may be selected. Only the
dropped literal for each target is fixed, and outputs are fully existential. -/
def commonWithAllWitnesses (n : Nat) (neighbors : List Nat) : Prop :=
  ∃ q : Plan, Valid (preparedTagged distinctIndex n n) q ∧
    target q = leftTarget ∧ dropped q = positive 0 ∧
    ∀ j ∈ neighbors, ∃ r : Plan, Valid (preparedTagged distinctIndex n n) r ∧
      target r = rightTarget j ∧ dropped r = positive (peerDrop j) ∧
      Reachable.together (taggedOracle distinctIndex n n) q r = true

theorem all_witnesses_fewer_peers {n : Nat} {neighbors : List Nat}
    (scope : neighbors ⊆ List.range n) (smaller : neighbors.length < n) :
    commonWithAllWitnesses n neighbors := by
  obtain ⟨i,inside,works⟩ := every_smaller_neighborhood scope smaller
  refine ⟨leftPlan i,left_tagged_valid distinctIndex inside,rfl,rfl,?_⟩
  intro j seen
  refine ⟨rightPlan j,right_tagged_valid distinctIndex (List.mem_range.mp (scope seen)),rfl,rfl,?_⟩
  exact (togetherKept distinctIndex n n (leftPlain i) (rightPlain j)).trans
    ((original_outputs_table distinctIndex inside (List.mem_range.mp (scope seen))).trans
      ((actual_compatibility_matrix distinctIndex inside (List.mem_range.mp (scope seen))).symm.trans (works j seen)))

theorem all_witnesses_full_neighborhood (n : Nat) :
    ¬ commonWithAllWitnesses n (List.range n) := by
  rintro ⟨q,qValid,qTarget,qDrop,works⟩
  obtain ⟨i,inside,qWitness,_⟩ := center_only_center_witnesses qTarget qDrop qValid
  obtain ⟨r,rValid,rTarget,rDrop,safe⟩ := works i (List.mem_range.mpr inside)
  have bad := arbitrary_witness_choices_cannot_bypass inside inside qValid rValid qTarget qDrop qWitness
    rTarget rDrop safe
  simp [distinctIndex] at bad

theorem all_witnesses_certificate_sharp {n : Nat} {neighbors : List Nat}
    (scope : neighbors ⊆ List.range n) (fails : ¬ commonWithAllWitnesses n neighbors) :
    n ≤ neighbors.length := by
  by_contra shorter
  exact fails (all_witnesses_fewer_peers scope (by omega))

theorem tagging_cost (allow : Nat → Nat → Bool) (m n : Nat) :
    (taggedBase allow m n).length = (base allow m n).length + 2*n ∧
    (taggedDemands m n).length = (demandsWithBlockers m n).length + n := by
  have tagLen (js : List Nat) :
      (js.flatMap fun j => [(peerBadOutput j,tag j),(rightHost j,tag j)]).length = 2 * js.length := by
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  constructor
  · simp [taggedBase,base,allEdges,tagEdges,tagLen]
  · simp only [taggedDemands,taggedRows,demandsWithBlockers,List.length_append,List.length_map,List.length_range]
    omega

theorem shared_witness_escape_is_blocked {allow : Nat → Nat → Bool} {m n j k : Nat}
    (atPeer : j < n) (different : k ≠ j) :
    ¬ Valid (preparedTagged allow m n) (withPeerWitness j k) := by
  intro good
  have identity := (peer_only_own_witness atPeer rfl rfl good).1
  have names : rightHost k = rightHost j := congrArg (fun r => (r.headD (positive 0)).1) identity
  simp only [rightHost] at names
  exact different (by omega)

def simpleModel (v : Nat) : Bool :=
  decide (v = 2 ∨ v = 3 ∨ v = 6 ∨
    (8 ≤ v ∧ (v % 8 = 1 ∨ v % 8 = 4 ∨ v % 8 = 6)))

private theorem negativeRowOnModel (e : Edge)
    (off : simpleModel e.1 = false ∨ simpleModel e.2 = false) :
    (negativeRow e).eval simpleModel = true := by
  apply (Clause.eval_eq_true_iff ..).mpr
  rcases off with h | h
  · exact ⟨(e.1,false),by simp [negativeRow],h⟩
  · exact ⟨(e.2,false),by simp [negativeRow],h⟩

theorem baseOnModel (allow : Nat → Nat → Bool) (m n : Nat) :
    (taggedBase allow m n).eval simpleModel = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  apply negativeRowOnModel
  rcases List.mem_append.mp he with old | added
  · rcases List.mem_append.mp old with initial | oldBlock
    · rcases frame_edges initial with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩
      · exact Or.inl (show simpleModel 1 = false from by decide)
      · exact Or.inr (show simpleModel 1 = false from by decide)
      · apply Or.inl
        change simpleModel (leftHost i) = false
        simp [simpleModel,leftHost]
      · apply Or.inl
        change simpleModel (leftHost i) = false
        simp [simpleModel,leftHost]
    · apply Or.inr
      rcases extraShape oldBlock with ⟨_,eq⟩ | ⟨_,eq⟩ <;> rw [eq] <;> decide
  · apply Or.inr
    obtain ⟨j,_,eq,_⟩ := taggedShape added
    rw [eq]
    simp [simpleModel,tag]

theorem demandsOnModel (m n : Nat) : (taggedDemands m n).eval simpleModel = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  apply (Clause.eval_eq_true_iff ..).mpr
  rcases List.mem_append.mp used with long | short
  · rcases List.mem_append.mp long with prior | tags
    · rcases List.mem_append.mp prior with old | blockers
      · rcases List.mem_cons.mp old with rfl | other
        · exact ⟨positive 2,by simp [leftTarget],by decide⟩
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp other
          refine ⟨positive (rightGood j),by simp [rightTarget],?_⟩
          change simpleModel (rightGood j) = true
          simp [simpleModel,rightGood]
      · rcases List.mem_pair.mp blockers with rfl | rfl <;> exact ⟨positive 6,by simp [blocker],by decide⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp tags
      exact ⟨positive 6,by simp [blocker],by decide⟩
  · rcases List.mem_append.mp short with left | right
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
      refine ⟨positive (leftOther i),by simp [witness,leftPlan],?_⟩
      change simpleModel (leftOther i) = true
      simp [simpleModel,leftOther]
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp right
      refine ⟨positive (rightOther j),by simp [witness,rightPlan],?_⟩
      change simpleModel (rightOther j) = true
      simp [simpleModel,rightOther]

theorem tagged_instances_satisfiable (allow : Nat → Nat → Bool) (m n : Nat) :
    (pinned (taggedBase allow m n) (positive 3) ++ taggedDemands m n).Satisfiable := by
  refine ⟨simpleModel,?_⟩
  rw [CNF.eval_append,pinned,CNF.eval_cons,baseOnModel,demandsOnModel]
  decide

#print axioms prepared_rows_exact
#print axioms left_tagged_valid
#print axioms right_tagged_valid
#print axioms peer_only_own_witness
#print axioms center_only_center_witnesses
#print axioms original_plans_still_compatible
#print axioms tagged_peers_combine
#print axioms arbitrary_witness_choices_cannot_bypass
#print axioms all_witnesses_fewer_peers
#print axioms all_witnesses_full_neighborhood
#print axioms all_witnesses_certificate_sharp
#print axioms tagging_cost
#print axioms shared_witness_escape_is_blocked
#print axioms tagged_instances_satisfiable

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.PeerMatrix.Forced.Tagged
