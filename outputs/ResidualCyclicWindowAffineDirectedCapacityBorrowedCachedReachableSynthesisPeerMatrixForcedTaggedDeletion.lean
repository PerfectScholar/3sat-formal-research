import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisPeerMatrixForcedTagged

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.PeerMatrix.Forced.Tagged.Deletion

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open Shared (compatible)

set_option maxRecDepth 18000
set_option maxHeartbeats 750000

structure Lock where
  pivot : Nat
  alternate : Nat
  other : Nat

def lock (k : Nat) : Lock :=
  if k < 2 then
    if k % 2 = 0 then ⟨0,1,2⟩ else ⟨0,2,1⟩
  else
    let j := k / 2 - 1
    if k % 2 = 0 then ⟨peerDrop j,peerBadOutput j,rightGood j⟩
    else ⟨peerDrop j,rightGood j,peerBadOutput j⟩

def cutoff (m n : Nat) : Nat := 8 * (m+n+3)

def lockName (m n k : Nat) : Nat := cutoff m n + k

def lockCount (n : Nat) : Nat := 2 + 2*n

def lockEdges (m n : Nat) : List Edge :=
  (List.range (lockCount n)).flatMap fun k =>
    [((lock k).pivot,lockName m n k),((lock k).other,lockName m n k)]

def extended (allow : Nat → Nat → Bool) (m n : Nat) : List Edge :=
  allEdges allow m n ++ lockEdges m n

def lockedBase (allow : Nat → Nat → Bool) (m n : Nat) : CNF Nat := (extended allow m n).map negativeRow

def lockedOracle (allow : Nat → Nat → Bool) (m n : Nat) : PinOracle :=
  (GuardImplicationTable.build (lockedBase allow m n),positive 3)

def lockedRows (m n : Nat) : CNF Nat :=
  taggedRows n ++ (List.range (lockCount n)).map (fun k => blocker (lockName m n k))

def lockedDemands (m n : Nat) : CNF Nat := lockedRows m n ++ witnessRows m n

def preparedLocked (allow : Nat → Nat → Bool) (m n : Nat) : Borrowed.Position :=
  Borrowed.prepare (pinned (lockedBase allow m n) (positive 3)) (lockedDemands m n)

private theorem onCenter1 : lock 0 = ⟨0,1,2⟩ := rfl
private theorem onCenter2 : lock 1 = ⟨0,2,1⟩ := rfl

private theorem onPeer1 (j : Nat) : lock (2+2*j) = ⟨peerDrop j,peerBadOutput j,rightGood j⟩ := by
  have mod : (2+2*j)%2 = 0 := by omega
  have past : ¬ 2+2*j < 2 := by omega
  simp [lock,past,mod]

private theorem onPeer2 (j : Nat) : lock (3+2*j) = ⟨peerDrop j,rightGood j,peerBadOutput j⟩ := by
  have h : (3+2*j)/2-1 = j := by omega
  have mod : (3+2*j)%2 = 1 := by omega
  have past : ¬ 3+2*j < 2 := by omega
  simp [lock,past,h,mod]

private theorem indexShape {n k : Nat} (used : k < lockCount n) :
    k = 0 ∨ k = 1 ∨ ∃ j < n, k = 2+2*j ∨ k = 3+2*j := by
  by_cases small : k < 2
  · omega
  · refine Or.inr (Or.inr ⟨k/2-1,?_,?_⟩)
    · unfold lockCount at used
      omega
    · omega

private theorem pivotBound {m n k : Nat} (used : k < lockCount n) :
    (lock k).pivot < cutoff m n ∧ (lock k).other < cutoff m n ∧
      (lock k).pivot ≠ 3 ∧ (lock k).other ≠ 3 := by
  rcases indexShape used with rfl | rfl | ⟨j,hj,which⟩
  · simp only [onCenter1,cutoff]
    omega
  · simp only [onCenter2,cutoff]
    omega
  · rcases which with rfl | rfl
    · simp only [onPeer1,peerDrop,rightGood,cutoff]
      omega
    · simp only [onPeer2,peerDrop,peerBadOutput,cutoff]
      omega

theorem lockShape {m n : Nat} {e : Edge} (used : e ∈ lockEdges m n) :
    ∃ k < lockCount n, e.2 = lockName m n k ∧ (e.1 = (lock k).pivot ∨ e.1 = (lock k).other) := by
  obtain ⟨k,scope,which⟩ := List.mem_flatMap.mp used
  rcases List.mem_pair.mp which with rfl | rfl
  · exact ⟨k,List.mem_range.mp scope,rfl,Or.inl rfl⟩
  · exact ⟨k,List.mem_range.mp scope,rfl,Or.inr rfl⟩

private theorem oldInitialBounds {allow : Nat → Nat → Bool} {m n : Nat} {e : Edge}
    (used : e ∈ edges allow m n) : e.1 < cutoff m n ∧ e.2 < cutoff m n := by
  obtain ⟨j,atPeer,whereAt⟩ := List.mem_flatMap.mp used
  have hj := List.mem_range.mp atPeer
  rcases List.mem_append.mp whereAt with old | cross
  · rcases List.mem_append.mp old with first | second
    · rcases List.mem_pair.mp first with rfl | rfl <;> simp only [peerBadOutput,rightHost,cutoff] <;> omega
    · obtain ⟨i,inside,rfl⟩ := List.mem_map.mp second
      have hi := List.mem_range.mp inside
      simp only [leftHost,peerBadOutput,cutoff]
      omega
  · obtain ⟨i,filtered,rfl⟩ := List.mem_map.mp cross
    have hi := List.mem_range.mp (List.mem_filter.mp filtered).1
    simp only [leftHost,rightHost,cutoff]
    omega

private theorem oldBounds {allow : Nat → Nat → Bool} {m n : Nat} {e : Edge}
    (used : e ∈ allEdges allow m n) : e.1 < cutoff m n ∧ e.2 < cutoff m n := by
  rcases List.mem_append.mp used with prior | tags
  · rcases List.mem_append.mp prior with initial | outputs
    · exact oldInitialBounds initial
    · rcases extraShape outputs with ⟨a,b⟩ | ⟨a,b⟩
      · have side := leftShape a
        simp only [cutoff]
        rcases side with eq | ⟨k,hk,eq⟩
        · omega
        · unfold leftOther at eq
          omega
      · obtain ⟨k,hk,eq⟩ := rightShape a
        simp only [rightOther,rightGood] at eq
        unfold cutoff
        omega
  · obtain ⟨j,hj,h,which⟩ := taggedShape tags
    simp only [peerBadOutput,rightHost] at which
    simp only [tag] at h
    unfold cutoff
    omega

theorem oldNonloop {allow : Nat → Nat → Bool} {m n : Nat} {e : Edge}
    (used : e ∈ allEdges allow m n) : e.1 ≠ 3 ∧ e.2 ≠ 3 ∧ e.1 ≠ e.2 := by
  rcases List.mem_append.mp used with prior | tags
  · exact (earlierShape prior).2.2
  · obtain ⟨j,_,h,which⟩ := taggedShape tags
    simp only [tag] at h
    simp only [rightHost,peerBadOutput] at which
    omega

private theorem safeSetKept (allow : Nat → Nat → Bool) (m n : Nat) {vs : List Nat}
    (old : ∀ v ∈ vs, v < cutoff m n) :
    (∀ e ∈ extended allow m n, ¬(e.1 ∈ vs ∧ e.2 ∈ vs)) ↔
      ∀ e ∈ allEdges allow m n, ¬(e.1 ∈ vs ∧ e.2 ∈ vs) := by
  constructor
  · intro good e he
    exact good e (List.mem_append_left _ he)
  · intro good e he both
    rcases List.mem_append.mp he with prior | fresh
    · exact good e prior both
    · obtain ⟨k,_,h,_⟩ := lockShape fresh
      have below := old _ both.2
      unfold lockName at h
      omega

private theorem pairKeptBelow (allow : Nat → Nat → Bool) (m n : Nat) {x y : Nat}
    (hx : x < cutoff m n) (hy : y < cutoff m n) :
    pinCompatible (lockedOracle allow m n) (positive x) (positive y) =
      pinCompatible (taggedOracle allow m n) (positive x) (positive y) := by
  apply Bool.eq_iff_iff.mpr
  change pinCompatible (GuardImplicationTable.build ((extended allow m n).map negativeRow),positive 3)
      (positive x) (positive y) = true ↔
    pinCompatible (GuardImplicationTable.build ((allEdges allow m n).map negativeRow),positive 3)
      (positive x) (positive y) = true
  rw [compatible_positive,compatible_positive]
  apply safeSetKept
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · unfold cutoff
    omega
  · exact hx
  · exact hy

private theorem guardKeptBelow (allow : Nat → Nat → Bool) (m n : Nat) {vs : List Nat}
    (old : ∀ v ∈ vs, v < cutoff m n) :
    Shared.check (lockedOracle allow m n).1 (vs.map positive) =
      Shared.check (taggedOracle allow m n).1 (vs.map positive) := by
  apply Bool.eq_iff_iff.mpr
  change Shared.check (GuardImplicationTable.build ((extended allow m n).map negativeRow))
      (vs.map positive) = true ↔
    Shared.check (GuardImplicationTable.build ((allEdges allow m n).map negativeRow))
      (vs.map positive) = true
  rw [mutex_feasible,mutex_feasible]
  exact safeSetKept allow m n old

private theorem pairLock (allow : Nat → Nat → Bool) (m n : Nat) {x k : Nat}
    (hx : x < cutoff m n) (atLock : k < lockCount n) :
    pinCompatible (lockedOracle allow m n) (positive x) (positive (lockName m n k)) = true ↔
      x ≠ (lock k).pivot ∧ x ≠ (lock k).other := by
  change pinCompatible (GuardImplicationTable.build ((extended allow m n).map negativeRow),positive 3)
    (positive x) (positive (lockName m n k)) = true ↔ _
  rw [compatible_positive]
  constructor
  · intro clear
    constructor <;> intro same <;> subst x
    · exact clear ((lock k).pivot,lockName m n k) (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨k,List.mem_range.mpr atLock,by simp⟩)) ⟨by simp,by simp⟩
    · exact clear ((lock k).other,lockName m n k) (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨k,List.mem_range.mpr atLock,by simp⟩)) ⟨by simp,by simp⟩
  · intro ⟨awayP,awayO⟩ e used ⟨first,second⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at first second
    rcases List.mem_append.mp used with old | fresh
    · have bounds := oldBounds old
      have nonloop := oldNonloop old
      unfold lockName at first second
      omega
    · obtain ⟨j,hj,eq,which⟩ := lockShape fresh
      have equal : j = k := by
        unfold lockName at eq second
        unfold cutoff at eq second hx
        omega
      subst j
      have bound := pivotBound (m := m) atLock
      have ex : e.1 = x := by
        unfold lockName at first
        omega
      exact which.elim (fun h => awayP (ex.symm.trans h)) (fun h => awayO (ex.symm.trans h))

private theorem liveSelf (allow : Nat → Nat → Bool) (m n x : Nat) :
    pinCompatible (lockedOracle allow m n) (positive x) (positive x) = true := by
  apply (compatible_positive (extended allow m n) x x).mpr
  intro e used ⟨first,second⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at first second
  rcases List.mem_append.mp used with old | fresh
  · have shape := oldNonloop old
    omega
  · obtain ⟨k,scope,eq,side⟩ := lockShape fresh
    have bound := pivotBound (m := m) scope
    unfold lockName cutoff at eq bound
    omega

private def rowBound (m n : Nat) (r : Clause Nat) : Prop :=
  ∀ z ∈ r, ∃ x, z = positive x ∧ x < cutoff m n

private theorem tripleBound {m n x y z : Nat} (hx : x < cutoff m n) (hy : y < cutoff m n) (hz : z < cutoff m n) :
    rowBound m n [positive x,positive y,positive z] := by
  intro t used
  obtain ⟨v,rfl,choice⟩ := in_positive_triple used
  exact ⟨v,rfl,by omega⟩

private theorem centerBound (m n : Nat) : rowBound m n leftTarget :=
  tripleBound (by unfold cutoff; omega) (by unfold cutoff; omega) (by unfold cutoff; omega)

private theorem peerBound {m n j : Nat} (hf : j < n) : rowBound m n (rightTarget j) :=
  tripleBound (by unfold peerDrop cutoff; omega) (by unfold peerBadOutput cutoff; omega)
    (by unfold rightGood cutoff; omega)

private theorem taggedRowBound {m n : Nat} {r : Clause Nat} (hr : r ∈ taggedRows n) : rowBound m n r := by
  rcases List.mem_append.mp hr with prior | tags
  · rcases List.mem_append.mp prior with old | blockers
    · rcases List.mem_cons.mp old with rfl | peer
      · exact centerBound m n
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp peer
        exact peerBound (List.mem_range.mp hj)
    · rcases List.mem_pair.mp blockers with rfl | rfl <;>
        exact tripleBound (by unfold cutoff; omega) (by unfold cutoff; omega) (by unfold cutoff; omega)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp tags
    have h := List.mem_range.mp hj
    exact tripleBound (by unfold tag cutoff; omega) (by unfold cutoff; omega) (by unfold cutoff; omega)

private theorem shortRowBound {m n : Nat} {r : Clause Nat} (hr : r ∈ witnessRows m n) : rowBound m n r := by
  intro z used
  rcases List.mem_append.mp hr with lhs | rhs
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp lhs
    have h := List.mem_range.mp hi
    rcases List.mem_pair.mp used with rfl | rfl
    · exact ⟨_,rfl,by unfold leftHost cutoff; omega⟩
    · exact ⟨_,rfl,by unfold leftOther cutoff; omega⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rhs
    have h := List.mem_range.mp hj
    rcases List.mem_pair.mp used with rfl | rfl
    · exact ⟨_,rfl,by unfold rightHost cutoff; omega⟩
    · exact ⟨_,rfl,by unfold rightOther cutoff; omega⟩

private theorem noTrim (allow : Nat → Nat → Bool) (m n : Nat) :
    (lockedDemands m n).map (Cached.trim (lockedOracle allow m n)) = lockedDemands m n := by
  calc
    _ = (lockedDemands m n).map id := by
      apply List.map_congr_left
      intro r used
      apply List.filter_eq_self.mpr
      intro l atRow
      have shape : ∃ x, l = positive x := by
        rcases List.mem_append.mp used with longs | shorts
        · rcases List.mem_append.mp longs with prior | locks
          · obtain ⟨x,eq,_⟩ := taggedRowBound (m := m) prior l atRow
            exact ⟨x,eq⟩
          · obtain ⟨k,_,rfl⟩ := List.mem_map.mp locks
            obtain ⟨x,eq,_⟩ := in_positive_triple atRow
            exact ⟨x,eq⟩
        · obtain ⟨x,eq,_⟩ := shortRowBound shorts l atRow
          exact ⟨x,eq⟩
      obtain ⟨x,rfl⟩ := shape
      exact liveSelf allow m n x
    _ = _ := List.map_id _

theorem locked_rows_exact (allow : Nat → Nat → Bool) (m n : Nat) :
    (Cached.prepare (lockedOracle allow m n) (lockedDemands m n)).2 =
      (lockedRows m n,witnessRows m n) := by
  simp only [Cached.prepare,noTrim]
  simp [lockedDemands,lockedRows,taggedRows,longRows,targetRows,blocker,witnessRows,
    leftTarget,rightTarget,witness,leftPlan,rightPlan,List.filter_map,Function.comp_def]

private theorem lockedThin (allow : Nat → Nat → Bool) (m n : Nat) : Binary (lockedBase allow m n) := by
  intro r used
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
  exact le_rfl

theorem rowsLocked (allow : Nat → Nat → Bool) (m n : Nat) :
    (preparedLocked allow m n).2 = (lockedRows m n,witnessRows m n) :=
  (Synthesis.source_preparation (lockedThin allow m n) (positive 3) (lockedDemands m n)).1.symm.trans
    (locked_rows_exact allow m n)

theorem stableLocked (allow : Nat → Nat → Bool) (m n : Nat) (r : Clause Nat) (d : Lit) (a : Move) :
    Borrowed.stable (GuardImplicationTable.build (pinned (lockedBase allow m n) (positive 3)))
      (lockedRows m n) r d a =
    Cached.stable (lockedOracle allow m n) (lockedRows m n) r d a := by
  have eq x y : pinCompatible (lockedOracle allow m n) x y =
      compatible (GuardImplicationTable.build (pinned (lockedBase allow m n) (positive 3))) x y :=
    pin_compatible_exact (lockedThin allow m n) (positive 3) x y
  simp only [Cached.stable,Borrowed.stable,eq]

private theorem delete_present {q : Plan} (len : (target q).length = 3)
    (short : (remaining (target q) (dropped q)).length ≤ 2) :
    dropped q ∈ target q := by
  by_contra miss
  have eq : remaining (target q) (dropped q) = target q := by
    apply List.filter_eq_self.mpr
    intro x hx
    have different : x ≠ dropped q := fun e => miss (e ▸ hx)
    simp [different]
  rw [eq,len] at short
  omega

private theorem output_details {allow : Nat → Nat → Bool} {m n : Nat} {q : Plan} {a : Move}
    (good : Valid (preparedLocked allow m n) q) (ha : a ∈ [q.2.1,q.2.2]) :
    a.2 ∈ remaining (target q) (dropped q) ∧
      Cached.stable (lockedOracle allow m n) (lockedRows m n) (target q) (dropped q) a = true := by
  obtain ⟨stays,stable⟩ := good.outputs a ha
  rw [rowsLocked] at stable
  change Borrowed.stable (GuardImplicationTable.build (pinned (lockedBase allow m n) (positive 3))) _ _ _ _ = _ at stable
  rw [stableLocked] at stable
  exact ⟨stays,stable⟩

private theorem witnessSelected {allow : Nat → Nat → Bool} {m n : Nat} {q : Plan}
    (good : Valid (preparedLocked allow m n) q) : witness q ∈ witnessRows m n := by
  have witnessHere := good.witness_selected
  rw [rowsLocked] at witnessHere
  exact witnessHere

private def litBound (m n : Nat) (l : Lit) : Prop := ∃ x, l = positive x ∧ x < cutoff m n

private def planBound (m n : Nat) (q : Plan) : Prop :=
  litBound m n (dropped q) ∧ ∀ a ∈ [q.2.1,q.2.2], litBound m n a.1 ∧ litBound m n a.2

private theorem scopedPlan {allow : Nat → Nat → Bool} {m n : Nat} {q : Plan}
    (good : Valid (preparedLocked allow m n) q) (scope : target q ∈ taggedRows n)
    (len : (target q).length = 3) : planBound m n q := by
  have names := taggedRowBound (m := m) scope
  have chosen := shortRowBound (witnessSelected good)
  refine ⟨names _ (delete_present len good.small),?_⟩
  intro a ha
  have output := (good.outputs a ha).1
  refine ⟨chosen _ ?_,names _ (List.mem_filter.mp output).1⟩
  rcases List.mem_pair.mp ha with rfl | rfl <;> simp [witness]

private theorem stableBack {allow : Nat → Nat → Bool} {m n : Nat} {r : Clause Nat} {d h x : Nat}
    (bd : d < cutoff m n) (bh : h < cutoff m n) (bx : x < cutoff m n)
    (stable : Cached.stable (lockedOracle allow m n) (lockedRows m n) r (positive d) (positive h,positive x) = true) :
    Cached.stable (taggedOracle allow m n) (taggedRows n) r (positive d) (positive h,positive x) = true := by
  unfold Cached.stable
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
  · rw [← pairKeptBelow allow m n bx bx]
    exact (Bool.and_eq_true_iff.mp stable).1
  · intro row atRow
    have checks := List.all_eq_true.mp (Bool.and_eq_true_iff.mp stable).2 row (List.mem_append_left _ atRow)
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp checks with same | rest
    · exact Or.inl same
    · apply Or.inr
      apply List.all_eq_true.mpr
      intro v hv
      obtain ⟨y,rfl,by'⟩ := taggedRowBound (m := m) atRow _ hv
      rw [← pairKeptBelow allow m n bd by',← pairKeptBelow allow m n bh by',← pairKeptBelow allow m n bx by']
      exact List.all_eq_true.mp rest _ hv

theorem valid_transfers_to_tagged {allow : Nat → Nat → Bool} {m n : Nat} {q : Plan}
    (good : Valid (preparedLocked allow m n) q) (scope : target q ∈ taggedRows n)
    (len : (target q).length = 3) : Valid (preparedTagged allow m n) q := by
  have bounded := scopedPlan good scope len
  constructor
  · rw [rowsTagged]
    exact scope
  · rw [rowsTagged]
    exact witnessSelected good
  · exact good.small
  · intro a ha
    obtain ⟨stays,stable⟩ := output_details good ha
    refine ⟨stays,?_⟩
    rw [rowsTagged]
    change Borrowed.stable (GuardImplicationTable.build (pinned (taggedBase allow m n) (positive 3))) _ _ _ _ = _
    rw [stableTagged]
    obtain ⟨d,hd,bd⟩ := bounded.1
    obtain ⟨⟨x,hx,bx⟩,⟨y,hy,by'⟩⟩ := bounded.2 a ha
    rcases a with ⟨first,second⟩
    change first = _ at hx
    change second = _ at hy
    subst first
    subst second
    rw [hd] at stable ⊢
    exact stableBack bd bx by' stable


theorem oldNoPadding {allow : Nat → Nat → Bool} {m n : Nat} {e : Edge} (used : e ∈ allEdges allow m n) :
    e.1 ≠ 6 ∧ e.1 ≠ 7 ∧ e.2 ≠ 6 ∧ e.2 ≠ 7 := by
  rcases List.mem_append.mp used with prior | tags
  · rcases List.mem_append.mp prior with original | extra
    · have h := frameShape original
      unfold ordinary at h
      omega
    · rcases extraShape extra with ⟨a,b⟩ | ⟨a,b⟩
      · rcases leftShape a with h | ⟨i,_,h⟩
        · omega
        · unfold leftOther at h
          omega
      · obtain ⟨j,_,h⟩ := rightShape a
        simp only [rightGood,rightOther] at h
        omega
  · obtain ⟨j,_,b,a⟩ := taggedShape tags
    simp only [tag,rightHost,peerBadOutput] at a b
    omega

private theorem paddingFits (allow : Nat → Nat → Bool) (m n : Nat) {x v : Nat}
    (hx : x < cutoff m n) (padding : v = 6 ∨ v = 7) :
    pinCompatible (lockedOracle allow m n) (positive x) (positive v) = true := by
  have small : v < cutoff m n := by unfold cutoff; omega
  rw [pairKeptBelow allow m n hx small]
  apply (compatible_positive (allEdges allow m n) x v).mpr
  intro e used ⟨p,q⟩
  have shape := oldNoPadding used
  have distinct := oldNonloop used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at p q
  omega

private theorem stableAhead {allow : Nat → Nat → Bool} {m n : Nat} {r : Clause Nat} {d h x : Nat}
    (bd : d < cutoff m n) (bh : h < cutoff m n) (bx : x < cutoff m n)
    (old : Cached.stable (taggedOracle allow m n) (taggedRows n) r (positive d) (positive h,positive x) = true)
    (cross : ∀ k < lockCount n, (d = (lock k).pivot ∨ d = (lock k).other) ∨
      (x ≠ (lock k).pivot ∧ x ≠ (lock k).other)) :
    Cached.stable (lockedOracle allow m n) (lockedRows m n) r (positive d) (positive h,positive x) = true := by
  unfold Cached.stable
  refine Bool.and_eq_true_iff.mpr ⟨liveSelf allow m n x,List.all_eq_true.mpr ?_⟩
  intro row used
  rcases List.mem_append.mp used with prior | locks
  · have priorOK := List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).2 row prior
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp priorOK with same | rest
    · exact Or.inl same
    · apply Or.inr
      apply List.all_eq_true.mpr
      intro z hz
      obtain ⟨y,rfl,by'⟩ := taggedRowBound (m := m) prior z hz
      rw [pairKeptBelow allow m n bd by',pairKeptBelow allow m n bh by',pairKeptBelow allow m n bx by']
      exact List.all_eq_true.mp rest _ hz
  · obtain ⟨k,scope,rfl⟩ := List.mem_map.mp locks
    have hk := List.mem_range.mp scope
    apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨v,rfl,choices⟩ := in_positive_triple hz
    rcases choices with rfl | rfl | rfl
    · rcases cross k hk with unreachable | clear
      · have off : pinCompatible (lockedOracle allow m n) (positive d) (positive (lockName m n k)) = false := by
          apply Bool.eq_false_iff.mpr
          intro yes
          have bad := (pairLock allow m n bd hk).mp yes
          exact unreachable.elim bad.1 bad.2
        simp [off]
      · have works := (pairLock allow m n bx hk).mpr clear
        simp [works]
    · have ok := paddingFits allow m n bx (v := 6) (Or.inl rfl)
      simp [ok]
    · have ok := paddingFits allow m n bx (v := 7) (Or.inr rfl)
      simp [ok]

private theorem center_cross {n x : Nat} (ox : x = 1 ∨ x = 2) {k : Nat} (hk : k < lockCount n) :
    ((0 : Nat) = (lock k).pivot ∨ 0 = (lock k).other) ∨ (x ≠ (lock k).pivot ∧ x ≠ (lock k).other) := by
  rcases indexShape hk with rfl | rfl | ⟨j,_,which⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · rcases which with rfl | rfl
    · simp only [onPeer1,peerDrop,rightGood]
      omega
    · simp only [onPeer2,peerDrop,peerBadOutput]
      omega

private theorem peer_cross {n j x k : Nat} (ox : x = peerBadOutput j ∨ x = rightGood j) (hk : k < lockCount n) :
    (peerDrop j = (lock k).pivot ∨ peerDrop j = (lock k).other) ∨
      (x ≠ (lock k).pivot ∧ x ≠ (lock k).other) := by
  rcases indexShape hk with rfl | rfl | ⟨p,_,which⟩
  · simp only [onCenter1,peerDrop,peerBadOutput,rightGood] at ox ⊢
    omega
  · simp only [onCenter2,peerDrop,peerBadOutput,rightGood] at ox ⊢
    omega
  · rcases which with rfl | rfl
    · simp only [onPeer1,peerDrop,peerBadOutput,rightGood] at ox ⊢
      omega
    · simp only [onPeer2,peerDrop,peerBadOutput,rightGood] at ox ⊢
      omega

private theorem centerStillStable {allow : Nat → Nat → Bool} {m n i : Nat} (inside : i < m) (other : Bool) :
    Cached.stable (lockedOracle allow m n) (lockedRows m n) leftTarget (positive 0)
      (if other then (leftPlan i).2.2 else (leftPlan i).2.1) = true := by
  have bound0 : 0 < cutoff m n := by unfold cutoff; omega
  cases other
  · change Cached.stable _ _ leftTarget (positive 0) (positive (leftHost i),positive 1) = true
    apply stableAhead bound0 (by unfold leftHost cutoff; omega) (by unfold cutoff; omega)
      (leftStillStable inside false)
    exact fun _ hk => center_cross (Or.inl rfl) hk
  · change Cached.stable _ _ leftTarget (positive 0) (positive (leftOther i),positive 2) = true
    apply stableAhead bound0 (by unfold leftOther cutoff; omega) (by unfold cutoff; omega)
      (leftStillStable inside true)
    exact fun _ hk => center_cross (Or.inr rfl) hk

private theorem peerStillStable {allow : Nat → Nat → Bool} {m n j : Nat} (atPeer : j < n) (other : Bool) :
    Cached.stable (lockedOracle allow m n) (lockedRows m n) (rightTarget j) (positive (peerDrop j))
      (if other then (rightPlan j).2.2 else (rightPlan j).2.1) = true := by
  have dropBound : peerDrop j < cutoff m n := by unfold peerDrop cutoff; omega
  cases other
  · change Cached.stable _ _ (rightTarget j) (positive (peerDrop j))
      (positive (rightHost j),positive (peerBadOutput j)) = true
    apply stableAhead dropBound (by unfold rightHost cutoff; omega) (by unfold peerBadOutput cutoff; omega)
      (rightStillStable atPeer false)
    exact fun _ hk => peer_cross (Or.inl rfl) hk
  · change Cached.stable _ _ (rightTarget j) (positive (peerDrop j))
      (positive (rightOther j),positive (rightGood j)) = true
    apply stableAhead dropBound (by unfold rightOther cutoff; omega) (by unfold rightGood cutoff; omega)
      (rightStillStable atPeer true)
    exact fun _ hk => peer_cross (Or.inr rfl) hk

theorem left_locked_valid (allow : Nat → Nat → Bool) {m n i : Nat} (inside : i < m) :
    Valid (preparedLocked allow m n) (leftPlan i) := by
  have old := left_tagged_valid allow (n := n) inside
  constructor
  · rw [rowsLocked]
    have atRow := old.selected
    rw [rowsTagged] at atRow
    exact List.mem_append_left _ atRow
  · rw [rowsLocked]
    have atRow := old.witness_selected
    rw [rowsTagged] at atRow
    exact atRow
  · exact old.small
  · intro a ha
    rw [rowsLocked]
    change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (lockedBase allow m n) (positive 3))) _ _ _ _ = _
    rw [stableLocked]
    refine ⟨(old.outputs a ha).1,?_⟩
    rcases List.mem_pair.mp ha with rfl | rfl
    · exact centerStillStable inside false
    · exact centerStillStable inside true

theorem right_locked_valid (allow : Nat → Nat → Bool) {m n j : Nat} (atPeer : j < n) :
    Valid (preparedLocked allow m n) (rightPlan j) := by
  have old := right_tagged_valid allow (m := m) atPeer
  constructor
  · rw [rowsLocked]
    have atRow := old.selected
    rw [rowsTagged] at atRow
    exact List.mem_append_left _ atRow
  · rw [rowsLocked]
    have atRow := old.witness_selected
    rw [rowsTagged] at atRow
    exact atRow
  · exact old.small
  · intro a ha
    rw [rowsLocked]
    change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (lockedBase allow m n) (positive 3))) _ _ _ _ = _
    rw [stableLocked]
    refine ⟨(old.outputs a ha).1,?_⟩
    rcases List.mem_pair.mp ha with rfl | rfl
    · exact peerStillStable atPeer false
    · exact peerStillStable atPeer true


private theorem firstCatalog {m n : Nat} {q : Plan} (w : witness q ∈ witnessRows m n) :
    ∃ h, q.2.1.1 = positive h ∧ h < cutoff m n ∧ ((∃ i, h = leftHost i) ∨ (∃ j, h = rightHost j)) := by
  rcases List.mem_append.mp w with left | right
  · obtain ⟨i,inside,eq⟩ := List.mem_map.mp left
    have name : q.2.1.1 = positive (leftHost i) := congrArg (fun r => r.headD (positive 0)) eq.symm
    have hi := List.mem_range.mp inside
    exact ⟨_,name,by unfold leftHost cutoff; omega,Or.inl ⟨i,rfl⟩⟩
  · obtain ⟨j,atPeer,eq⟩ := List.mem_map.mp right
    have name : q.2.1.1 = positive (rightHost j) := congrArg (fun r => r.headD (positive 0)) eq.symm
    have hj := List.mem_range.mp atPeer
    exact ⟨_,name,by unfold rightHost cutoff; omega,Or.inr ⟨j,rfl⟩⟩

private theorem host_untouched {n k h : Nat} (hk : k < lockCount n)
    (who : (∃ i, h = leftHost i) ∨ (∃ j, h = rightHost j)) :
    h ≠ (lock k).pivot ∧ h ≠ (lock k).other := by
  have shapes := indexShape hk
  rcases who with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases shapes with rfl | rfl | ⟨j,_,rfl | rfl⟩ <;>
    simp only [onCenter1,onCenter2,onPeer1,onPeer2,leftHost,rightHost,peerDrop,peerBadOutput,rightGood] <;>
    omega

private theorem alternate_untouched {m n k : Nat} (hk : k < lockCount n) :
    (lock k).alternate < cutoff m n ∧
      (lock k).alternate ≠ (lock k).pivot ∧ (lock k).alternate ≠ (lock k).other := by
  rcases indexShape hk with rfl | rfl | ⟨j,hj,rfl | rfl⟩ <;>
    simp only [onCenter1,onCenter2,onPeer1,onPeer2,cutoff,peerDrop,peerBadOutput,rightGood] <;>
    omega

private theorem refuse_alternate {allow : Nat → Nat → Bool} {m n k : Nat} {q : Plan}
    (hk : k < lockCount n) (good : Valid (preparedLocked allow m n) q)
    (low : rowBound m n (target q))
    (names : ∀ z ∈ target q, z = positive (lock k).pivot ∨
      z = positive (lock k).alternate ∨ z = positive (lock k).other) :
    dropped q ≠ positive (lock k).alternate := by
  intro tryAlt
  let z := positive (lockName m n k)
  let row := blocker (lockName m n k)
  have probe : z ∈ row := by simp [z,row,blocker]
  have rowUsed : row ∈ lockedRows m n := List.mem_append_right _
    (List.mem_map_of_mem (List.mem_range.mpr hk))
  have different : row ≠ target q := by
    intro same
    obtain ⟨x,eq,hx⟩ := low z (same ▸ probe)
    have equal : lockName m n k = x := congrArg Prod.fst eq
    unfold lockName at equal
    omega
  obtain ⟨firstOut,stable⟩ := output_details good (a := q.2.1) (by simp)
  have onRow := (List.mem_filter.mp firstOut).1
  have notRemoved : q.2.1.2 ≠ positive (lock k).alternate := by
    simpa only [remaining,List.mem_filter,bne_iff_ne,tryAlt] using (List.mem_filter.mp firstOut).2
  have only : q.2.1.2 = positive (lock k).pivot ∨ q.2.1.2 = positive (lock k).other := by
    rcases names _ onRow with first | second | third
    · exact Or.inl first
    · exact (notRemoved second).elim
    · exact Or.inr third
  obtain ⟨h,hEq,bh,wh⟩ := firstCatalog (witnessSelected good)
  have dropFit : pinCompatible (lockedOracle allow m n) (dropped q) z = true := by
    rw [tryAlt]
    have side := alternate_untouched (m := m) hk
    exact (pairLock allow m n side.1 hk).mpr side.2
  have hostFit : pinCompatible (lockedOracle allow m n) q.2.1.1 z = true := by
    rw [hEq]
    exact (pairLock allow m n bh hk).mpr (host_untouched hk wh)
  have forced := stableTransfers stable rowUsed different probe dropFit hostFit
  rcases only with e | e <;> rw [e] at forced
  · exact ((pairLock allow m n (pivotBound (m := m) hk).1 hk).mp forced).1 rfl
  · exact ((pairLock allow m n (pivotBound (m := m) hk).2.1 hk).mp forced).2 rfl

private theorem centerListed (n : Nat) : leftTarget ∈ taggedRows n :=
  List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

private theorem peerListed {n j : Nat} (atPeer : j < n) : rightTarget j ∈ taggedRows n :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr atPeer))))

theorem center_deletion_forced {allow : Nat → Nat → Bool} {m n : Nat} {q : Plan}
    (isCenter : target q = leftTarget) (good : Valid (preparedLocked allow m n) q) :
    dropped q = positive 0 := by
  have h := delete_present (by rw [isCenter]; rfl) good.small
  rw [isCenter] at h
  obtain ⟨x,eq,which⟩ := in_positive_triple h
  rcases which with rfl | rfl | rfl
  · exact eq
  · have stop := refuse_alternate (k := 0) (by unfold lockCount; omega) good
      (isCenter ▸ centerBound m n) ?_
    · exact (stop eq).elim
    · intro z hz
      rw [isCenter] at hz
      simpa only [leftTarget,List.mem_cons,List.not_mem_nil,or_false,onCenter1] using hz
  · have stop := refuse_alternate (k := 1) (by unfold lockCount; omega) good
      (isCenter ▸ centerBound m n) ?_
    · exact (stop eq).elim
    · intro z hz
      rw [isCenter] at hz
      simp only [leftTarget,List.mem_cons,List.not_mem_nil,or_false] at hz
      simp only [onCenter2]
      exact hz.imp id Or.symm

theorem peer_deletion_forced {allow : Nat → Nat → Bool} {m n j : Nat} {q : Plan}
    (atPeer : j < n) (isPeer : target q = rightTarget j) (good : Valid (preparedLocked allow m n) q) :
    dropped q = positive (peerDrop j) := by
  have h := delete_present (by rw [isPeer]; rfl) good.small
  rw [isPeer] at h
  obtain ⟨x,eq,which⟩ := in_positive_triple h
  rcases which with rfl | rfl | rfl
  · exact eq
  · have stop := refuse_alternate (k := 2+2*j) (by unfold lockCount; omega) good
      (isPeer ▸ peerBound atPeer) ?_
    · exact (stop (by simpa only [onPeer1] using eq)).elim
    · intro z hz
      rw [isPeer] at hz
      simpa only [rightTarget,List.mem_cons,List.not_mem_nil,or_false,onPeer1] using hz
  · have stop := refuse_alternate (k := 3+2*j) (by unfold lockCount; omega) good
      (isPeer ▸ peerBound atPeer) ?_
    · exact (stop (by simpa only [onPeer2] using eq)).elim
    · intro z hz
      rw [isPeer] at hz
      simp only [rightTarget,List.mem_cons,List.not_mem_nil,or_false] at hz
      simp only [onPeer2]
      exact hz.imp id Or.symm


private theorem antecedentKept (allow : Nat → Nat → Bool) (m n : Nat) {q r : Plan} {a b : Move}
    (qDrop : litBound m n (dropped q)) (rDrop : litBound m n (dropped r))
    (x : litBound m n a.1) (y : litBound m n b.1) :
    Shared.check (lockedOracle allow m n).1 (Reachable.antecedents (lockedOracle allow m n).2 q r a b) =
      Shared.check (taggedOracle allow m n).1 (Reachable.antecedents (taggedOracle allow m n).2 q r a b) := by
  obtain ⟨d,hd,bd⟩ := qDrop
  obtain ⟨e,he,be⟩ := rDrop
  obtain ⟨u,hu,bu⟩ := x
  obtain ⟨v,hv,bv⟩ := y
  change Shared.check (lockedOracle allow m n).1 [positive 3,dropped q,dropped r,a.1,b.1] =
    Shared.check (taggedOracle allow m n).1 [positive 3,dropped q,dropped r,a.1,b.1]
  rw [hd,he,hu,hv]
  apply guardKeptBelow (vs := [3,d,e,u,v])
  intro w used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl
  · unfold cutoff
    omega
  · exact bd
  · exact be
  · exact bu
  · exact bv

private theorem literalPairKept (allow : Nat → Nat → Bool) (m n : Nat) {x y : Lit}
    (bx : litBound m n x) (by' : litBound m n y) :
    pinCompatible (lockedOracle allow m n) x y = pinCompatible (taggedOracle allow m n) x y := by
  obtain ⟨x,rfl,hx⟩ := bx
  obtain ⟨y,rfl,hy⟩ := by'
  exact pairKeptBelow allow m n hx hy

private theorem togetherBelow (allow : Nat → Nat → Bool) (m n : Nat) {q r : Plan}
    (bq : planBound m n q) (br : planBound m n r) :
    Reachable.together (lockedOracle allow m n) q r = Reachable.together (taggedOracle allow m n) q r := by
  apply Bool.eq_iff_iff.mpr
  simp only [Reachable.together_exact]
  apply or_congr Iff.rfl
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro ha
  apply forall_congr'
  intro b
  apply imp_congr_right
  intro hb
  rw [antecedentKept allow m n bq.1 br.1 (bq.2 a ha).1 (br.2 b hb).1,
    literalPairKept allow m n (bq.2 a ha).2 (br.2 b hb).2]

theorem compatibility_matrix_kept (allow : Nat → Nat → Bool) {m n i j : Nat} (inside : i < m) (atPeer : j < n) :
    Reachable.together (lockedOracle allow m n) (leftPlan i) (rightPlan j) = !(allow i j) :=
  (togetherBelow allow m n (scopedPlan (left_locked_valid allow inside) (centerListed n) rfl)
    (scopedPlan (right_locked_valid allow atPeer) (peerListed atPeer) rfl)).trans
    (original_plans_still_compatible allow inside atPeer)

theorem peers_still_combine (allow : Nat → Nat → Bool) {m n j k : Nat} (hj : j < n) (hk : k < n) :
    Reachable.together (lockedOracle allow m n) (rightPlan j) (rightPlan k) = true :=
  (togetherBelow allow m n (scopedPlan (right_locked_valid allow hj) (peerListed hj) rfl)
    (scopedPlan (right_locked_valid allow hk) (peerListed hk) rfl)).trans
    (tagged_peers_combine allow m n j k)

/-- Valid allows every deletion, every prepared witness row, and every legal
replacement output. The center plan must fit all the requested peers. -/
def commonWithFreeChoices (n : Nat) (neighbors : List Nat) : Prop :=
  ∃ q : Plan, Valid (preparedLocked distinctIndex n n) q ∧ target q = leftTarget ∧
    ∀ j ∈ neighbors, ∃ r : Plan, Valid (preparedLocked distinctIndex n n) r ∧ target r = rightTarget j ∧
      Reachable.together (lockedOracle distinctIndex n n) q r = true

theorem free_choices_exact {n : Nat} {neighbors : List Nat} (scope : neighbors ⊆ List.range n) :
    commonWithFreeChoices n neighbors ↔ ∃ i < n, i ∉ neighbors := by
  constructor
  · rintro ⟨q,hq,qT,ready⟩
    have qScope : target q ∈ taggedRows n := qT ▸ centerListed n
    have qLen : (target q).length = 3 := by rw [qT]; rfl
    have qOld := valid_transfers_to_tagged hq qScope qLen
    have qD := center_deletion_forced qT hq
    obtain ⟨i,inside,qW,_⟩ := center_only_center_witnesses qT qD qOld
    refine ⟨i,inside,?_⟩
    intro used
    obtain ⟨r,hr,rT,together⟩ := ready i used
    have rScope : target r ∈ taggedRows n := rT ▸ peerListed inside
    have rLen : (target r).length = 3 := by rw [rT]; rfl
    have rOld := valid_transfers_to_tagged hr rScope rLen
    have rD := peer_deletion_forced inside rT hr
    rw [togetherBelow distinctIndex n n (scopedPlan hq qScope qLen) (scopedPlan hr rScope rLen)] at together
    have diagonal := arbitrary_witness_choices_cannot_bypass inside inside qOld rOld qT qD qW rT rD together
    simp [distinctIndex] at diagonal
  · rintro ⟨i,inside,missing⟩
    refine ⟨leftPlan i,left_locked_valid distinctIndex inside,rfl,?_⟩
    intro j used
    have atPeer := List.mem_range.mp (scope used)
    have dist : i ≠ j := fun same => missing (same ▸ used)
    refine ⟨rightPlan j,right_locked_valid distinctIndex atPeer,rfl,?_⟩
    rw [compatibility_matrix_kept distinctIndex inside atPeer]
    simp [distinctIndex,dist]

theorem free_choices_fewer_peers {n : Nat} {neighbors : List Nat}
    (scope : neighbors ⊆ List.range n) (few : neighbors.length < n) :
    commonWithFreeChoices n neighbors := by
  apply (free_choices_exact scope).mpr
  by_contra covers
  have subset : List.range n ⊆ neighbors := by
    intro i used
    by_contra missing
    exact covers ⟨i,List.mem_range.mp used,missing⟩
  have long := (List.nodup_range (n := n)).length_le_of_subset subset
  simp only [List.length_range] at long
  omega

theorem free_choices_full_neighborhood (n : Nat) :
    ¬ commonWithFreeChoices n (List.range n) := by
  intro yes
  obtain ⟨i,within,absent⟩ := (free_choices_exact (List.Subset.refl _)).mp yes
  exact absent (List.mem_range.mpr within)

theorem free_choices_certificate_sharp {n : Nat} {neighbors : List Nat}
    (scope : neighbors ⊆ List.range n) (fails : ¬ commonWithFreeChoices n neighbors) :
    n ≤ neighbors.length := by
  by_contra shorter
  exact fails (free_choices_fewer_peers scope (by omega))

theorem added_deletion_lock_rows (allow : Nat → Nat → Bool) (m n : Nat) :
    (lockedBase allow m n).length = (taggedBase allow m n).length + 4*(n+1) ∧
    (lockedDemands m n).length = (taggedDemands m n).length + 2*(n+1) := by
  have tall (ks : List Nat) :
      (ks.flatMap fun k => [((lock k).pivot,lockName m n k),((lock k).other,lockName m n k)]).length =
        2*ks.length := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  constructor
  · simp only [lockedBase,taggedBase,extended,lockEdges,List.length_map,List.length_append,tall,List.length_range,lockCount]
    omega
  · simp only [lockedDemands,taggedDemands,lockedRows,List.length_map,List.length_append,List.length_range,lockCount]
    omega


def centerRedrop (i : Nat) : Plan :=
  ((leftTarget,positive 1),((positive (leftHost i),positive 0),(positive (leftOther i),positive 0)))

private theorem taggedPairZero (allow : Nat → Nat → Bool) (m n y : Nat) :
    pinCompatible (taggedOracle allow m n) (positive 0) (positive y) = true := by
  apply (compatible_positive (allEdges allow m n) 0 y).mpr
  intro e used ⟨first,second⟩
  have no : e.1 ≠ 0 ∧ e.2 ≠ 0 := by
    rcases List.mem_append.mp used with prior | tagPart
    · rcases List.mem_append.mp prior with init | extra
      · rcases frame_edges init with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ <;>
          simp only [leftHost,rightHost,peerBadOutput] <;> omega
      · rcases extraShape extra with ⟨h,g⟩ | ⟨h,g⟩
        · rcases leftShape h with eq | ⟨i,_,eq⟩
          · omega
          · unfold leftOther at eq
            omega
        · obtain ⟨j,_,eq⟩ := rightShape h
          simp only [rightGood,rightOther] at eq
          omega
    · obtain ⟨j,_,h,g⟩ := taggedShape tagPart
      simp only [tag] at h
      simp only [rightHost,peerBadOutput] at g
      omega
  have shape := oldNonloop used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at first second
  omega

theorem previous_redeletion_escape (allow : Nat → Nat → Bool) {m n i : Nat} (inside : i < m) :
    Valid (preparedTagged allow m n) (centerRedrop i) ∧
    ∀ j < n, Reachable.together (taggedOracle allow m n) (centerRedrop i) (rightPlan j) = true := by
  have seed := left_tagged_valid allow (n := n) inside
  have kept : positive 0 ∈ remaining (target (centerRedrop i)) (dropped (centerRedrop i)) := by
    simp [centerRedrop,target,dropped,leftTarget,remaining,positive]
  have ok (h : Lit) :
      Cached.stable (taggedOracle allow m n) (taggedRows n) leftTarget (positive 1) (h,positive 0) = true := by
    unfold Cached.stable
    refine Bool.and_eq_true_iff.mpr ⟨taggedPairZero allow m n 0,List.all_eq_true.mpr ?_⟩
    intro s hs
    apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨y,rfl,_⟩ := taggedRowBound (m := m) hs z hz
    simp [taggedPairZero allow m n y]
  constructor
  · refine ⟨seed.selected,seed.witness_selected,?_,?_⟩
    · simp [centerRedrop,target,dropped,leftTarget,remaining,positive]
    · intro a ha
      rw [rowsTagged]
      change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (taggedBase allow m n) (positive 3))) _ _ _ _ = _
      rw [stableTagged]
      rcases List.mem_pair.mp ha with rfl | rfl
      · exact ⟨kept,ok (positive (leftHost i))⟩
      · exact ⟨kept,ok (positive (leftOther i))⟩
  · intro j _
    apply (Reachable.together_exact ..).mpr
    apply Or.inr
    intro a ha b hb _
    rcases List.mem_pair.mp ha with rfl | rfl <;> rcases List.mem_pair.mp hb with rfl | rfl
    · exact taggedPairZero allow m n (peerBadOutput j)
    · exact taggedPairZero allow m n (rightGood j)
    · exact taggedPairZero allow m n (peerBadOutput j)
    · exact taggedPairZero allow m n (rightGood j)

theorem redeletion_escape_now_refused (allow : Nat → Nat → Bool) (m n i : Nat) :
    ¬ Valid (preparedLocked allow m n) (centerRedrop i) := by
  intro v
  have equal : positive 1 = positive 0 := center_deletion_forced rfl v
  exact (by decide : positive 1 ≠ positive 0) equal

private def witnessAssignment (m n v : Nat) : Bool :=
  if v < cutoff m n then simpleModel v else false

private theorem priorBaseOnWitness (allow : Nat → Nat → Bool) (m n : Nat) :
    (taggedBase allow m n).eval (witnessAssignment m n) = true := by
  rw [← baseOnModel allow m n]
  apply CNF.eval_congr
  intro v used
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨h₁,h₂⟩ := oldBounds he
  have hv : v < cutoff m n := by
    rcases List.mem_pair.mp hb with l | r
    · have eq : v = e.1 := congrArg Prod.fst l
      exact eq ▸ h₁
    · have eq : v = e.2 := congrArg Prod.fst r
      exact eq ▸ h₂
  simp [witnessAssignment,hv]

private theorem priorRowsOnWitness (m n : Nat) :
    (taggedDemands m n).eval (witnessAssignment m n) = true := by
  rw [← demandsOnModel m n]
  apply CNF.eval_congr
  intro v used
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  have bound : rowBound m n r := by
    rcases List.mem_append.mp hr with long | short
    · exact taggedRowBound long
    · exact shortRowBound short
  obtain ⟨x,eq,hx⟩ := bound (v,b) hb
  have name : v = x := congrArg Prod.fst eq
  simp [witnessAssignment,name,hx]

private theorem lockedBaseOnWitness (allow : Nat → Nat → Bool) (m n : Nat) :
    (lockedBase allow m n).eval (witnessAssignment m n) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  rcases List.mem_append.mp he with old | fresh
  · exact (CNF.eval_eq_true_iff ..).mp (priorBaseOnWitness allow m n) _
      (List.mem_map_of_mem old)
  · obtain ⟨k,_,name,_⟩ := lockShape fresh
    have falseName : witnessAssignment m n e.2 = false := by
      have limit : ¬ e.2 < cutoff m n := by unfold lockName at name; omega
      simp [witnessAssignment,limit]
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(e.2,false),by simp [negativeRow],falseName⟩

private theorem lockedRowsOnWitness (m n : Nat) :
    (lockedDemands m n).eval (witnessAssignment m n) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have old := (CNF.eval_eq_true_iff ..).mp (priorRowsOnWitness m n)
  rcases List.mem_append.mp used with longs | short
  · rcases List.mem_append.mp longs with tagged | locks
    · exact old _ (List.mem_append_left _ tagged)
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp locks
      have enabled : witnessAssignment m n 6 = true := by
        have below : 6 < cutoff m n := by unfold cutoff; omega
        simp [witnessAssignment,below,simpleModel]
      exact (Clause.eval_eq_true_iff ..).mpr ⟨positive 6,by simp [blocker],enabled⟩
  · exact old _ (List.mem_append_right _ short)

theorem locked_instances_satisfiable (allow : Nat → Nat → Bool) (m n : Nat) :
    (pinned (lockedBase allow m n) (positive 3) ++ lockedDemands m n).Satisfiable := by
  refine ⟨witnessAssignment m n,?_⟩
  rw [CNF.eval_append,pinned,CNF.eval_cons,lockedBaseOnWitness,lockedRowsOnWitness]
  have below : 3 < cutoff m n := by unfold cutoff; omega
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,positive,witnessAssignment,below,simpleModel]

#print axioms locked_rows_exact
#print axioms valid_transfers_to_tagged
#print axioms left_locked_valid
#print axioms right_locked_valid
#print axioms center_deletion_forced
#print axioms peer_deletion_forced
#print axioms compatibility_matrix_kept
#print axioms peers_still_combine
#print axioms free_choices_exact
#print axioms free_choices_fewer_peers
#print axioms free_choices_full_neighborhood
#print axioms free_choices_certificate_sharp
#print axioms added_deletion_lock_rows
#print axioms previous_redeletion_escape
#print axioms redeletion_escape_now_refused
#print axioms locked_instances_satisfiable

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.PeerMatrix.Forced.Tagged.Deletion
