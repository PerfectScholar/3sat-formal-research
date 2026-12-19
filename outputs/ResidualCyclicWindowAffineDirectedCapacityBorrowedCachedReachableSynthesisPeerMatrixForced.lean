import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisPeerMatrix

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.PeerMatrix.Forced

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

set_option maxRecDepth 18000
set_option maxHeartbeats 600000

open Shared (compatible)

def ordinary (v : Nat) : Prop := v ≤ 2 ∨ 8 ≤ v

def leftForbidden (m : Nat) : List Nat := 2 :: (List.range m).map leftOther

def rightForbidden (n : Nat) : List Nat :=
  (List.range n).flatMap fun j => [rightGood j,rightOther j]

def extraEdges (m n : Nat) : List Edge :=
  (leftForbidden m).map (fun x => (x,4)) ++ (rightForbidden n).map (fun x => (x,5))

def extendedEdges (allow : Nat → Nat → Bool) (m n : Nat) : List Edge :=
  edges allow m n ++ extraEdges m n

def base (allow : Nat → Nat → Bool) (m n : Nat) : CNF Nat :=
  (extendedEdges allow m n).map negativeRow

def oracle (allow : Nat → Nat → Bool) (m n : Nat) : PinOracle :=
  (GuardImplicationTable.build (base allow m n),positive 3)

def blocker (b : Nat) : Clause Nat := [positive b,positive 6,positive 7]

def longRows (n : Nat) : CNF Nat := targetRows n ++ [blocker 4,blocker 5]

def demandsWithBlockers (m n : Nat) : CNF Nat := longRows n ++ witnessRows m n

theorem frameShape {allow : Nat → Nat → Bool} {m n : Nat} {e : Edge}
    (he : e ∈ edges allow m n) : ordinary e.1 ∧ ordinary e.2 ∧ e.1 ≠ e.2 := by
  rcases frame_edges he with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ <;>
    simp only [ordinary,peerBadOutput,rightHost,leftHost] <;> omega

private theorem forbiddenLeftOrdinary {m x : Nat} (used : x ∈ leftForbidden m) : ordinary x := by
  rcases List.mem_cons.mp used with rfl | later
  · exact Or.inl (by decide)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp later
    exact Or.inr (by simp [leftOther])

private theorem forbiddenRightOrdinary {n x : Nat} (used : x ∈ rightForbidden n) : ordinary x := by
  obtain ⟨j,_,which⟩ := List.mem_flatMap.mp used
  rcases List.mem_pair.mp which with rfl | rfl <;> exact Or.inr (by simp [rightGood,rightOther])

theorem extraShape {m n : Nat} {e : Edge} (he : e ∈ extraEdges m n) :
    (e.1 ∈ leftForbidden m ∧ e.2 = 4) ∨ (e.1 ∈ rightForbidden n ∧ e.2 = 5) := by
  rcases List.mem_append.mp he with l | r
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp l
    exact Or.inl ⟨hx,rfl⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp r
    exact Or.inr ⟨hx,rfl⟩

private theorem extraLeft {m n x : Nat} (used : x ∈ leftForbidden m) : (x,4) ∈ extraEdges m n :=
  List.mem_append_left _ (List.mem_map_of_mem used)

private theorem extraRight {m n x : Nat} (used : x ∈ rightForbidden n) : (x,5) ∈ extraEdges m n :=
  List.mem_append_right _ (List.mem_map_of_mem used)

private theorem noExtraGuard (allow : Nat → Nat → Bool) (m n : Nat) {names : List Nat}
    (no4 : 4 ∉ names) (no5 : 5 ∉ names) :
    (∀ e ∈ extendedEdges allow m n, ¬ (e.1 ∈ names ∧ e.2 ∈ names)) ↔
      ∀ e ∈ edges allow m n, ¬ (e.1 ∈ names ∧ e.2 ∈ names) := by
  constructor
  · intro good e used
    exact good e (List.mem_append_left _ used)
  · intro old e used both
    rcases List.mem_append.mp used with prior | extra
    · exact old e prior both
    · rcases extraShape extra with ⟨_,h⟩ | ⟨_,h⟩
      · exact no4 (h ▸ both.2)
      · exact no5 (h ▸ both.2)

theorem pairAgrees (allow : Nat → Nat → Bool) (m n : Nat) {x y : Nat}
    (ox : ordinary x) (oy : ordinary y) :
    pinCompatible (oracle allow m n) (positive x) (positive y) =
      pinCompatible (view allow m n) (positive x) (positive y) := by
  apply Bool.eq_iff_iff.mpr
  change pinCompatible (GuardImplicationTable.build ((extendedEdges allow m n).map negativeRow),positive 3)
      (positive x) (positive y) = true ↔
    pinCompatible (GuardImplicationTable.build ((edges allow m n).map negativeRow),positive 3)
      (positive x) (positive y) = true
  rw [compatible_positive,compatible_positive]
  apply noExtraGuard
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold ordinary at ox oy
    omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold ordinary at ox oy
    omega

private theorem checkAgrees (allow : Nat → Nat → Bool) (m n : Nat) {names : List Nat}
    (no4 : 4 ∉ names) (no5 : 5 ∉ names) :
    Shared.check (oracle allow m n).1 (names.map positive) =
      Shared.check (view allow m n).1 (names.map positive) := by
  apply Bool.eq_iff_iff.mpr
  change Shared.check (GuardImplicationTable.build ((extendedEdges allow m n).map negativeRow))
      (names.map positive) = true ↔
    Shared.check (GuardImplicationTable.build ((edges allow m n).map negativeRow))
      (names.map positive) = true
  rw [mutex_feasible,mutex_feasible]
  exact noExtraGuard allow m n no4 no5

theorem guardedPair (allow : Nat → Nat → Bool) (m n : Nat) {x b : Nat}
    (ox : ordinary x) (lo : 4 ≤ b) (hi : b ≤ 7) :
    pinCompatible (oracle allow m n) (positive x) (positive b) = true ↔
      (b = 4 → x ∉ leftForbidden m) ∧ (b = 5 → x ∉ rightForbidden n) := by
  change pinCompatible (GuardImplicationTable.build ((extendedEdges allow m n).map negativeRow),positive 3)
    (positive x) (positive b) = true ↔ _
  rw [compatible_positive]
  constructor
  · intro live
    constructor
    · intro eq used
      subst b
      exact live (x,4) (List.mem_append_right _ (extraLeft used)) ⟨by simp,by simp⟩
    · intro eq used
      subst b
      exact live (x,5) (List.mem_append_right _ (extraRight used)) ⟨by simp,by simp⟩
  · intro live e used ⟨first,second⟩
    rcases List.mem_append.mp used with old | extra
    · obtain ⟨a,c,diff⟩ := frameShape old
      simp only [List.mem_cons,List.not_mem_nil,or_false] at first second
      unfold ordinary at a c
      omega
    · rcases extraShape extra with ⟨left,h⟩ | ⟨right,h⟩
      · have xEq : e.1 = x := by
          have ox' := forbiddenLeftOrdinary left
          unfold ordinary at ox'
          simp only [List.mem_cons,List.not_mem_nil,or_false] at first
          omega
        have bEq : b = 4 := by
          unfold ordinary at ox
          simp only [List.mem_cons,List.not_mem_nil,or_false] at second
          omega
        exact live.1 bEq (xEq ▸ left)
      · have xEq : e.1 = x := by
          have ox' := forbiddenRightOrdinary right
          unfold ordinary at ox'
          simp only [List.mem_cons,List.not_mem_nil,or_false] at first
          omega
        have bEq : b = 5 := by
          unfold ordinary at ox
          simp only [List.mem_cons,List.not_mem_nil,or_false] at second
          omega
        exact live.2 bEq (xEq ▸ right)

private theorem selfLive (allow : Nat → Nat → Bool) (m n x : Nat) :
    pinCompatible (oracle allow m n) (positive x) (positive x) = true := by
  apply (compatible_positive (extendedEdges allow m n) x x).mpr
  intro e used ⟨first,second⟩
  rcases List.mem_append.mp used with old | extra
  · obtain ⟨a,b,diff⟩ := frameShape old
    simp only [List.mem_cons,List.not_mem_nil,or_false] at first second
    unfold ordinary at a b
    omega
  · rcases extraShape extra with ⟨left,h⟩ | ⟨right,h⟩
    · have hL := forbiddenLeftOrdinary left
      unfold ordinary at hL
      simp only [List.mem_cons,List.not_mem_nil,or_false] at first second
      omega
    · have hR := forbiddenRightOrdinary right
      unfold ordinary at hR
      simp only [List.mem_cons,List.not_mem_nil,or_false] at first second
      omega

private theorem thin (allow : Nat → Nat → Bool) (m n : Nat) : Binary (base allow m n) := by
  intro r used
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
  exact le_rfl

private theorem trimPos (allow : Nat → Nat → Bool) (m n : Nat) (vs : List Nat) :
    Cached.trim (oracle allow m n) (vs.map positive) = vs.map positive := by
  apply List.filter_eq_self.mpr
  intro z used
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp used
  exact selfLive allow m n x

theorem prepares_with_blockers (allow : Nat → Nat → Bool) (m n : Nat) :
    (Cached.prepare (oracle allow m n) (demandsWithBlockers m n)).2 =
      (longRows n,witnessRows m n) := by
  have noTrim : (demandsWithBlockers m n).map (Cached.trim (oracle allow m n)) =
      demandsWithBlockers m n := by
    calc
      _ = (demandsWithBlockers m n).map id := by
        apply List.map_congr_left
        intro r used
        rcases List.mem_append.mp used with long | short
        · rcases List.mem_append.mp long with original | added
          · rcases List.mem_cons.mp original with rfl | other
            · exact trimPos allow m n [0,1,2]
            · obtain ⟨j,_,rfl⟩ := List.mem_map.mp other
              exact trimPos allow m n [peerDrop j,peerBadOutput j,rightGood j]
          · rcases List.mem_pair.mp added with rfl | rfl
            · exact trimPos allow m n [4,6,7]
            · exact trimPos allow m n [5,6,7]
        · rcases List.mem_append.mp short with left | right
          · obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
            exact trimPos allow m n [leftHost i,leftOther i]
          · obtain ⟨j,_,rfl⟩ := List.mem_map.mp right
            exact trimPos allow m n [rightHost j,rightOther j]
      _ = _ := List.map_id _
  simp only [Cached.prepare,noTrim]
  simp [demandsWithBlockers,longRows,targetRows,witnessRows,leftTarget,rightTarget,blocker,
    witness,leftPlan,rightPlan,List.filter_map,Function.comp_def]

private theorem preparedOld (allow : Nat → Nat → Bool) (m n : Nat) :
    (Borrowed.prepare (pinned (base allow m n) (positive 3)) (demandsWithBlockers m n)).2 =
      (longRows n,witnessRows m n) :=
  (Synthesis.source_preparation (thin allow m n) (positive 3) (demandsWithBlockers m n)).1.symm.trans
    (prepares_with_blockers allow m n)

private theorem oldStable (allow : Nat → Nat → Bool) (m n : Nat) (r : Clause Nat) (d : Lit) (move : Move) :
    Borrowed.stable (GuardImplicationTable.build (pinned (base allow m n) (positive 3)))
      (longRows n) r d move =
    Cached.stable (oracle allow m n) (longRows n) r d move := by
  have eq x y : pinCompatible (oracle allow m n) x y =
      compatible (GuardImplicationTable.build (pinned (base allow m n) (positive 3))) x y :=
    pin_compatible_exact (thin allow m n) (positive 3) x y
  simp only [Cached.stable,Borrowed.stable,eq]

theorem leftShape {m x : Nat} (h : x ∈ leftForbidden m) :
    x = 2 ∨ ∃ i < m, x = leftOther i := by
  rcases List.mem_cons.mp h with rfl | later
  · exact Or.inl rfl
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp later
    exact Or.inr ⟨i,List.mem_range.mp hi,rfl⟩

theorem rightShape {n x : Nat} (h : x ∈ rightForbidden n) :
    ∃ j < n, x = rightGood j ∨ x = rightOther j := by
  obtain ⟨j,hj,hit⟩ := List.mem_flatMap.mp h
  exact ⟨j,List.mem_range.mp hj,List.mem_pair.mp hit⟩

private theorem ordinaryRow {n : Nat} {r : Clause Nat} (used : r ∈ targetRows n)
    {z : Lit} (hz : z ∈ r) : ∃ x, z = positive x ∧ ordinary x := by
  rcases List.mem_cons.mp used with rfl | peer
  · obtain ⟨x,rfl,hx⟩ := in_positive_triple hz
    exact ⟨x,rfl,Or.inl (by omega)⟩
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp peer
    obtain ⟨x,rfl,hx⟩ := in_positive_triple hz
    refine ⟨x,rfl,Or.inr ?_⟩
    simp only [peerDrop,peerBadOutput,rightGood] at hx
    omega

private theorem extraStable {allow : Nat → Nat → Bool} {m n : Nat} {r : Clause Nat} {d h x : Nat}
    (do' : ordinary d) (ho : ordinary h) (xo : ordinary x)
    (previous : Cached.stable (view allow m n) (targetRows n) r (positive d) (positive h,positive x) = true)
    (left : x ∈ leftForbidden m → h ∈ leftForbidden m)
    (right : x ∈ rightForbidden n → h ∈ rightForbidden n) :
    Cached.stable (oracle allow m n) (longRows n) r (positive d) (positive h,positive x) = true := by
  unfold Cached.stable
  refine Bool.and_eq_true_iff.mpr ⟨selfLive allow m n x,List.all_eq_true.mpr ?_⟩
  intro s used
  rcases List.mem_append.mp used with baseRow | extraRow
  · have old := List.all_eq_true.mp (Bool.and_eq_true_iff.mp previous).2 s baseRow
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp old with same | rest
    · exact Or.inl same
    · apply Or.inr
      apply List.all_eq_true.mpr
      intro l hl
      obtain ⟨y,rfl,oy⟩ := ordinaryRow baseRow hl
      rw [pairAgrees allow m n do' oy,pairAgrees allow m n ho oy,pairAgrees allow m n xo oy]
      exact List.all_eq_true.mp rest (positive y) hl
  · have shape : ∃ b, s = blocker b ∧ (b = 4 ∨ b = 5) := by
      rcases List.mem_pair.mp extraRow with rfl | rfl
      · exact ⟨4,rfl,Or.inl rfl⟩
      · exact ⟨5,rfl,Or.inr rfl⟩
    obtain ⟨b,rfl,hb⟩ := shape
    apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨y,rfl,hy⟩ := in_positive_triple hl
    have small : 4 ≤ y := by omega
    have large : y ≤ 7 := by omega
    change (!pinCompatible (oracle allow m n) (positive d) (positive y) ||
      (!pinCompatible (oracle allow m n) (positive h) (positive y) ||
        pinCompatible (oracle allow m n) (positive x) (positive y))) = true
    by_cases fits : pinCompatible (oracle allow m n) (positive h) (positive y) = true
    · have hp := (guardedPair allow m n ho small large).mp fits
      have xp := (guardedPair allow m n xo small large).mpr
        ⟨fun eq bad => hp.1 eq (left bad),fun eq bad => hp.2 eq (right bad)⟩
      simp [xp]
    · have bad := Bool.eq_false_iff.mpr fits
      simp [bad]

theorem left_move_remains {allow : Nat → Nat → Bool} {m n i : Nat} (inside : i < m)
    (other : Bool) :
    Cached.stable (oracle allow m n) (longRows n) leftTarget (positive 0)
      (if other then (leftPlan i).2.2 else (leftPlan i).2.1) = true := by
  cases other
  · change Cached.stable (oracle allow m n) (longRows n) leftTarget (positive 0)
      (positive (leftHost i),positive 1) = true
    apply extraStable (Or.inl (by decide)) (Or.inr (by simp [leftHost])) (Or.inl (by decide))
      (left_stable inside false)
    · intro bad
      rcases leftShape bad with eq | ⟨k,_,eq⟩ <;> simp [leftOther] at eq
    · intro bad
      obtain ⟨k,_,eq⟩ := rightShape bad
      simp only [rightGood,rightOther] at eq
      omega
  · change Cached.stable (oracle allow m n) (longRows n) leftTarget (positive 0)
      (positive (leftOther i),positive 2) = true
    apply extraStable (Or.inl (by decide)) (Or.inr (by simp [leftOther])) (Or.inl (by decide))
      (left_stable inside true)
    · intro _
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr inside))
    · intro bad
      obtain ⟨k,_,eq⟩ := rightShape bad
      simp only [rightGood,rightOther] at eq
      omega

theorem right_move_remains {allow : Nat → Nat → Bool} {m n j : Nat} (atPeer : j < n)
    (other : Bool) :
    Cached.stable (oracle allow m n) (longRows n) (rightTarget j) (positive (peerDrop j))
      (if other then (rightPlan j).2.2 else (rightPlan j).2.1) = true := by
  cases other
  · change Cached.stable (oracle allow m n) (longRows n) (rightTarget j) (positive (peerDrop j))
      (positive (rightHost j),positive (peerBadOutput j)) = true
    apply extraStable (Or.inr (by simp [peerDrop])) (Or.inr (by simp [rightHost]))
      (Or.inr (by simp [peerBadOutput])) (right_stable atPeer false)
    · intro bad
      rcases leftShape bad with eq | ⟨k,_,eq⟩ <;> simp only [peerBadOutput,leftOther] at eq <;> omega
    · intro bad
      obtain ⟨k,_,eq⟩ := rightShape bad
      simp only [peerBadOutput,rightGood,rightOther] at eq
      omega
  · change Cached.stable (oracle allow m n) (longRows n) (rightTarget j) (positive (peerDrop j))
      (positive (rightOther j),positive (rightGood j)) = true
    apply extraStable (Or.inr (by simp [peerDrop])) (Or.inr (by simp [rightOther]))
      (Or.inr (by simp [rightGood])) (right_stable atPeer true)
    · intro bad
      rcases leftShape bad with eq | ⟨k,_,eq⟩ <;> simp only [rightGood,leftOther] at eq <;> omega
    · intro _
      exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr atPeer,by simp⟩

def prepared (allow : Nat → Nat → Bool) (m n : Nat) : Borrowed.Position :=
  Borrowed.prepare (pinned (base allow m n) (positive 3)) (demandsWithBlockers m n)

theorem left_valid_with_blockers (allow : Nat → Nat → Bool) {m n i : Nat} (inside : i < m) :
    Valid (prepared allow m n) (leftPlan i) := by
  have rows : (prepared allow m n).2 = _ := preparedOld allow m n
  constructor
  · rw [rows]
    exact List.mem_append_left _ List.mem_cons_self
  · rw [rows]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr inside))
  · simp [remaining,target,dropped,leftPlan,leftTarget,positive]
  · intro move used
    rw [rows]
    change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (base allow m n) (positive 3))) _ _ _ _ = _
    rw [oldStable]
    rcases List.mem_pair.mp used with rfl | rfl
    · exact ⟨by simp [remaining,target,dropped,leftPlan,leftTarget,positive],left_move_remains inside false⟩
    · exact ⟨by simp [remaining,target,dropped,leftPlan,leftTarget,positive],left_move_remains inside true⟩

theorem keptRight (j : Nat) :
    remaining (target (rightPlan j)) (dropped (rightPlan j)) =
      [positive (peerBadOutput j),positive (rightGood j)] := by
  have h₁ : peerBadOutput j ≠ peerDrop j := by simp [peerBadOutput,peerDrop]
  have h₂ : rightGood j ≠ peerDrop j := by simp [rightGood,peerDrop]
  simp [remaining,target,dropped,rightPlan,rightTarget,positive,h₁,h₂]

theorem right_valid_with_blockers (allow : Nat → Nat → Bool) {m n j : Nat} (atPeer : j < n) :
    Valid (prepared allow m n) (rightPlan j) := by
  have rows : (prepared allow m n).2 = _ := preparedOld allow m n
  have used := List.mem_range.mpr atPeer
  constructor
  · rw [rows]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem used))
  · rw [rows]
    exact List.mem_append_right _ (List.mem_map_of_mem used)
  · rw [keptRight]
    rfl
  · intro move selected
    rw [rows,keptRight]
    change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (base allow m n) (positive 3))) _ _ _ _ = _
    rw [oldStable]
    rcases List.mem_pair.mp selected with rfl | rfl
    · exact ⟨by simp [rightPlan],right_move_remains atPeer false⟩
    · exact ⟨by simp [rightPlan],right_move_remains atPeer true⟩

def reselect (q : Plan) (x y : Lit) : Plan :=
  (q.1,((q.2.1.1,x),(q.2.2.1,y)))

private theorem relaidOutput {allow : Nat → Nat → Bool} {m n : Nat} {q : Plan} {move : Move}
    (qOk : Valid (prepared allow m n) q) (used : move ∈ [q.2.1,q.2.2]) :
    move.2 ∈ remaining (target q) (dropped q) ∧
      Cached.stable (oracle allow m n) (longRows n) (target q) (dropped q) move = true := by
  obtain ⟨stays,ok⟩ := qOk.outputs move used
  have rows : (prepared allow m n).2 = _ := preparedOld allow m n
  rw [rows] at ok
  change Borrowed.stable (GuardImplicationTable.build (pinned (base allow m n) (positive 3))) _ _ _ _ = _ at ok
  rw [oldStable] at ok
  exact ⟨stays,ok⟩

private theorem stable_meets_blocker {allow : Nat → Nat → Bool} {m n : Nat}
    {r : Clause Nat} {d h x b : Nat} (atBlock : b = 4 ∨ b = 5) (different : blocker b ≠ r)
    (stable : Cached.stable (oracle allow m n) (longRows n) r (positive d) (positive h,positive x) = true)
    (dropFits : pinCompatible (oracle allow m n) (positive d) (positive b) = true)
    (hostFits : pinCompatible (oracle allow m n) (positive h) (positive b) = true) :
    pinCompatible (oracle allow m n) (positive x) (positive b) = true := by
  have used : blocker b ∈ longRows n := by
    apply List.mem_append_right
    exact List.mem_pair.mpr (atBlock.imp (congrArg blocker) (congrArg blocker))
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp stable).2 _ used
  have transfers := (Bool.or_eq_true_iff.mp check).resolve_left (fun e => different (beq_iff_eq.mp e))
  have move := List.all_eq_true.mp transfers (positive b) (by simp [blocker])
  simpa only [dropFits,hostFits,Bool.not_true,Bool.false_or] using move

theorem left_first_output_forced {allow : Nat → Nat → Bool} {m n i : Nat} {a b : Lit}
    (good : Valid (prepared allow m n) (reselect (leftPlan i) a b)) :
    a = positive 1 := by
  have chosen := relaidOutput good (by simp : (reselect (leftPlan i) a b).2.1 ∈ _)
  have opts : a = positive 1 ∨ a = positive 2 := by
    have hx := chosen.1
    simp [reselect,remaining,target,dropped,leftPlan,leftTarget,positive] at hx
    exact hx
  rcases opts with yes | redo
  · exact yes
  · subst a
    have dropFits : pinCompatible (oracle allow m n) (positive 0) (positive 4) = true := by
      apply (guardedPair allow m n (Or.inl (by decide)) (by decide) (by decide)).mpr
      refine ⟨fun _ bad => ?_,by intro h; contradiction⟩
      rcases leftShape bad with eq | ⟨k,_,eq⟩ <;> simp [leftOther] at eq
    have hostFits : pinCompatible (oracle allow m n) (positive (leftHost i)) (positive 4) = true := by
      apply (guardedPair allow m n (Or.inr (by simp [leftHost])) (by decide) (by decide)).mpr
      refine ⟨fun _ bad => ?_,by intro h; contradiction⟩
      rcases leftShape bad with eq | ⟨k,_,eq⟩ <;> simp only [leftHost,leftOther] at eq <;> omega
    have pass := stable_meets_blocker (r := leftTarget) (x := 2) (Or.inl rfl)
      (by decide) chosen.2 dropFits hostFits
    have excluded := ((guardedPair allow m n (x := 2) (b := 4) (Or.inl (by decide))
      (by decide) (by decide)).mp pass).1 rfl
    exact (excluded List.mem_cons_self).elim

theorem right_first_output_forced {allow : Nat → Nat → Bool} {m n j : Nat} {a b : Lit}
    (atPeer : j < n) (good : Valid (prepared allow m n) (reselect (rightPlan j) a b)) :
    a = positive (peerBadOutput j) := by
  have chosen := relaidOutput good (by simp : (reselect (rightPlan j) a b).2.1 ∈ _)
  have hx := chosen.1
  change a ∈ remaining (target (rightPlan j)) (dropped (rightPlan j)) at hx
  rw [keptRight] at hx
  rcases List.mem_pair.mp hx with yes | redo
  · exact yes
  · subst a
    have dropFits : pinCompatible (oracle allow m n) (positive (peerDrop j)) (positive 5) = true := by
      apply (guardedPair allow m n (Or.inr (by simp [peerDrop])) (by decide) (by decide)).mpr
      refine ⟨by intro h; contradiction,fun _ bad => ?_⟩
      obtain ⟨k,_,eq⟩ := rightShape bad
      simp only [peerDrop,rightGood,rightOther] at eq
      omega
    have hostFits : pinCompatible (oracle allow m n) (positive (rightHost j)) (positive 5) = true := by
      apply (guardedPair allow m n (Or.inr (by simp [rightHost])) (by decide) (by decide)).mpr
      refine ⟨by intro h; contradiction,fun _ bad => ?_⟩
      obtain ⟨k,_,eq⟩ := rightShape bad
      simp only [rightHost,rightGood,rightOther] at eq
      omega
    have different : blocker 5 ≠ rightTarget j := by
      intro eq
      have names : (5 : Nat) = peerDrop j := congrArg (fun r => (r.headD (positive 0)).1) eq
      simp only [peerDrop] at names
      omega
    have pass := stable_meets_blocker (r := rightTarget j) (x := rightGood j) (Or.inr rfl)
      different chosen.2 dropFits hostFits
    have blocked := ((guardedPair allow m n (x := rightGood j) (b := 5) (Or.inr (by simp [rightGood]))
      (by decide) (by decide)).mp pass).2 rfl
    exact (blocked (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr atPeer,by simp⟩)).elim

private def ordinaryLit (l : Lit) : Prop := ∃ x, l = positive x ∧ ordinary x

private def ordinaryPlan (q : Plan) : Prop :=
  ordinaryLit (dropped q) ∧ ∀ move ∈ [q.2.1,q.2.2], ordinaryLit move.1 ∧ ordinaryLit move.2

private theorem leftOrdinary (i : Nat) : ordinaryPlan (leftPlan i) := by
  refine ⟨⟨0,rfl,Or.inl (by decide)⟩,?_⟩
  intro move used
  rcases List.mem_pair.mp used with rfl | rfl
  · exact ⟨⟨_,rfl,Or.inr (by simp [leftHost])⟩,⟨1,rfl,Or.inl (by decide)⟩⟩
  · exact ⟨⟨_,rfl,Or.inr (by simp [leftOther])⟩,⟨2,rfl,Or.inl (by decide)⟩⟩

private theorem rightOrdinary (j : Nat) : ordinaryPlan (rightPlan j) := by
  refine ⟨⟨_,rfl,Or.inr (by simp [peerDrop])⟩,?_⟩
  intro move used
  rcases List.mem_pair.mp used with rfl | rfl
  · exact ⟨⟨_,rfl,Or.inr (by simp [rightHost])⟩,⟨_,rfl,Or.inr (by simp [peerBadOutput])⟩⟩
  · exact ⟨⟨_,rfl,Or.inr (by simp [rightOther])⟩,⟨_,rfl,Or.inr (by simp [rightGood])⟩⟩

private theorem guardsAgree (allow : Nat → Nat → Bool) (m n : Nat) {q r : Plan} {x y : Move}
    (qd : ordinaryLit (dropped q)) (rd : ordinaryLit (dropped r))
    (xh : ordinaryLit x.1) (yh : ordinaryLit y.1) :
    Shared.check (oracle allow m n).1 (Reachable.antecedents (oracle allow m n).2 q r x y) =
      Shared.check (view allow m n).1 (Reachable.antecedents (view allow m n).2 q r x y) := by
  obtain ⟨d,hd,od⟩ := qd
  obtain ⟨e,he,oe⟩ := rd
  obtain ⟨u,hu,ou⟩ := xh
  obtain ⟨v,hv,ov⟩ := yh
  change Shared.check (oracle allow m n).1 [positive 3,dropped q,dropped r,x.1,y.1] =
    Shared.check (view allow m n).1 [positive 3,dropped q,dropped r,x.1,y.1]
  rw [hd,he,hu,hv]
  apply checkAgrees (names := [3,d,e,u,v])
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold ordinary at od oe ou ov
    omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold ordinary at od oe ou ov
    omega

private theorem outputsAgree (allow : Nat → Nat → Bool) (m n : Nat) {x y : Lit}
    (xl : ordinaryLit x) (yl : ordinaryLit y) :
    pinCompatible (oracle allow m n) x y = pinCompatible (view allow m n) x y := by
  obtain ⟨u,rfl,ou⟩ := xl
  obtain ⟨v,rfl,ov⟩ := yl
  exact pairAgrees allow m n ou ov

private theorem togetherAgrees (allow : Nat → Nat → Bool) (m n : Nat) {q r : Plan}
    (qOrd : ordinaryPlan q) (rOrd : ordinaryPlan r) :
    Reachable.together (oracle allow m n) q r = Reachable.together (view allow m n) q r := by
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
  rw [guardsAgree allow m n qOrd.1 rOrd.1 (qOrd.2 x hx).1 (rOrd.2 y hy).1,
    outputsAgree allow m n (qOrd.2 x hx).2 (rOrd.2 y hy).2]

theorem original_outputs_table (allow : Nat → Nat → Bool) {m n i j : Nat} (inside : i < m) (atPeer : j < n) :
    Reachable.together (oracle allow m n) (leftPlan i) (rightPlan j) = !(allow i j) := by
  rw [togetherAgrees allow m n (leftOrdinary i) (rightOrdinary j),actual_compatibility_matrix allow inside atPeer]

theorem peers_remain_compatible (allow : Nat → Nat → Bool) (m n j k : Nat) :
    Reachable.together (oracle allow m n) (rightPlan j) (rightPlan k) = true := by
  rw [togetherAgrees allow m n (rightOrdinary j) (rightOrdinary k),peers_always_combine]

theorem first_outputs_clash (allow : Nat → Nat → Bool) {m n j : Nat} (atPeer : j < n) :
    pinCompatible (oracle allow m n) (positive 1) (positive (peerBadOutput j)) = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have permits := (compatible_positive (extendedEdges allow m n) 1 (peerBadOutput j)).mp pass
  have edge : (1,peerBadOutput j) ∈ edges allow m n := by
    apply List.mem_flatMap.mpr
    exact ⟨j,List.mem_range.mpr atPeer,List.mem_append_left _ (List.mem_append_left _ (by simp))⟩
  exact permits _ (List.mem_append_left _ edge) ⟨by simp,by simp⟩

theorem reselect_exact (allow : Nat → Nat → Bool) {m n i j : Nat} (inside : i < m) (atPeer : j < n) :
    (∃ a b c d : Lit,
      Valid (prepared allow m n) (reselect (leftPlan i) a b) ∧
      Valid (prepared allow m n) (reselect (rightPlan j) c d) ∧
      Reachable.together (oracle allow m n) (reselect (leftPlan i) a b) (reselect (rightPlan j) c d) = true) ↔
    allow i j = false := by
  constructor
  · rintro ⟨a,b,c,d,left,right,allowed⟩
    have eq1 := left_first_output_forced left
    have eq2 := right_first_output_forced atPeer right
    apply Bool.eq_false_iff.mpr
    intro impossible
    have distinct : reselect (leftPlan i) a b ≠ reselect (rightPlan j) c d := by
      intro eq
      have meets : (0 : Nat) = peerDrop j := congrArg (fun p => (dropped p).1) eq
      simp only [peerDrop] at meets
      omega
    have rules := (Reachable.together_exact ..).mp allowed |>.resolve_left distinct
    have possible : Shared.check (oracle allow m n).1
        (Reachable.antecedents (oracle allow m n).2 (reselect (leftPlan i) a b) (reselect (rightPlan j) c d)
          (reselect (leftPlan i) a b).2.1 (reselect (rightPlan j) c d).2.1) = true := by
      change Shared.check (oracle allow m n).1 ((probes i j).map positive) = true
      have onlyOrdinary (v : Nat) (hv : v = 4 ∨ v = 5) : v ∉ probes i j := by
        simp only [probes,List.mem_cons,List.not_mem_nil,or_false,peerDrop,leftHost,rightHost]
        omega
      rw [checkAgrees allow m n (onlyOrdinary 4 (Or.inl rfl)) (onlyOrdinary 5 (Or.inr rfl))]
      exact (arbitrary_guard_matrix allow inside atPeer).trans impossible
    have live := rules _ (by simp) _ (by simp) possible
    change pinCompatible (oracle allow m n) a c = true at live
    rw [eq1,eq2,first_outputs_clash allow atPeer] at live
    contradiction
  · intro safe
    refine ⟨positive 1,positive 2,positive (peerBadOutput j),positive (rightGood j),
      left_valid_with_blockers allow inside,right_valid_with_blockers allow atPeer,?_⟩
    exact (original_outputs_table allow inside atPeer).trans (by simp [safe])

def distinctIndex (i j : Nat) : Bool := i == j

def commonAfterReselection (n : Nat) (neighbors : List Nat) : Prop :=
  ∃ i < n, ∃ a b : Lit,
    Valid (prepared distinctIndex n n) (reselect (leftPlan i) a b) ∧
    ∀ j ∈ neighbors, ∃ c d : Lit,
      Valid (prepared distinctIndex n n) (reselect (rightPlan j) c d) ∧
      Reachable.together (oracle distinctIndex n n)
        (reselect (leftPlan i) a b) (reselect (rightPlan j) c d) = true

theorem every_smaller_neighborhood_after_reselection {n : Nat} {neighbors : List Nat}
    (scope : neighbors ⊆ List.range n) (few : neighbors.length < n) :
    commonAfterReselection n neighbors := by
  obtain ⟨i,inside,works⟩ := PeerMatrix.every_smaller_neighborhood scope few
  refine ⟨i,inside,positive 1,positive 2,left_valid_with_blockers distinctIndex inside,?_⟩
  intro j used
  have atPeer := List.mem_range.mp (scope used)
  refine ⟨positive (peerBadOutput j),positive (rightGood j),right_valid_with_blockers distinctIndex atPeer,?_⟩
  exact (togetherAgrees distinctIndex n n (leftOrdinary i) (rightOrdinary j)).trans (works j used)

theorem full_neighborhood_fails_after_reselection (n : Nat) :
    ¬ commonAfterReselection n (List.range n) := by
  rintro ⟨i,inside,a,b,left,works⟩
  obtain ⟨c,d,right,together⟩ := works i (List.mem_range.mpr inside)
  have ruled := (reselect_exact distinctIndex inside inside).mp ⟨a,b,c,d,left,right,together⟩
  simp [distinctIndex] at ruled

private theorem originalTwoFits (allow : Nat → Nat → Bool) (m n y : Nat) :
    pinCompatible (view allow m n) (positive 2) (positive y) = true := by
  apply (compatible_positive (edges allow m n) 2 y).mpr
  intro e used ⟨first,second⟩
  rcases frame_edges used with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,peerBadOutput,leftHost,rightHost] at first second <;>
    omega

theorem original_reselection_resolves (allow : Nat → Nat → Bool) {m n i : Nat} (inside : i < m) :
    let q := reselect (leftPlan i) (positive 2) (positive 2)
    Valid (Borrowed.prepare (pinned (frame allow m n) (positive 3)) (demands m n)) q ∧
      ∀ j < n, Reachable.together (view allow m n) q (rightPlan j) = true := by
  let q := reselect (leftPlan i) (positive 2) (positive 2)
  have oldWidth : Binary (frame allow m n) := by
    intro row used
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
    exact le_rfl
  have oldRows : (Borrowed.prepare (pinned (frame allow m n) (positive 3)) (demands m n)).2 =
      (targetRows n,witnessRows m n) :=
    (Synthesis.source_preparation oldWidth (positive 3) (demands m n)).1.symm.trans
      (prepared_rows allow m n)
  have old := left_plan_valid allow (n := n) inside
  have stays : positive 2 ∈ remaining (target q) (dropped q) := by
    simp [q,reselect,remaining,target,dropped,leftPlan,leftTarget,positive]
  have localGood (u : Lit) :
      Borrowed.stable (GuardImplicationTable.build (pinned (frame allow m n) (positive 3)))
        (targetRows n) leftTarget (positive 0) (u,positive 2) = true := by
    have eq x y : pinCompatible (view allow m n) x y =
        compatible (GuardImplicationTable.build (pinned (frame allow m n) (positive 3))) x y :=
      pin_compatible_exact oldWidth (positive 3) x y
    have yes : Cached.stable (view allow m n) (targetRows n) leftTarget (positive 0) (u,positive 2) = true := by
      unfold Cached.stable
      refine Bool.and_eq_true_iff.mpr ⟨originalTwoFits allow m n 2,List.all_eq_true.mpr ?_⟩
      intro r hr
      apply Bool.or_eq_true_iff.mpr
      apply Or.inr
      apply List.all_eq_true.mpr
      intro l hl
      obtain ⟨v,rfl,_⟩ := ordinaryRow hr hl
      simp [originalTwoFits allow m n v]
    simpa only [Cached.stable,Borrowed.stable,eq] using yes
  constructor
  · refine ⟨old.selected,old.witness_selected,old.small,?_⟩
    intro move used
    rw [oldRows]
    rcases List.mem_pair.mp used with rfl | rfl
    · exact ⟨stays,localGood (positive (leftHost i))⟩
    · exact ⟨stays,localGood (positive (leftOther i))⟩
  · intro j _
    apply (Reachable.together_exact ..).mpr
    apply Or.inr
    intro a ha b hb _
    rcases List.mem_pair.mp ha with rfl | rfl <;> rcases List.mem_pair.mp hb with rfl | rfl
    · exact originalTwoFits allow m n (peerBadOutput j)
    · exact originalTwoFits allow m n (rightGood j)
    · exact originalTwoFits allow m n (peerBadOutput j)
    · exact originalTwoFits allow m n (rightGood j)

theorem base_with_blockers_row_bound (allow : Nat → Nat → Bool) (m n : Nat) :
    (base allow m n).length ≤ n * (2+m+m) + (1+m+2*n) := by
  have peerLen (js : List Nat) :
      (js.flatMap fun j => [rightGood j,rightOther j]).length = 2 * js.length := by
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  have old := frame_row_bound allow m n
  simp only [frame,List.length_map] at old
  unfold base extendedEdges extraEdges leftForbidden rightForbidden
  simp only [List.length_map,List.length_append,List.length_cons,List.length_range,peerLen]
  omega

theorem reselection_certificate_sharp {n : Nat} {neighbors : List Nat}
    (scope : neighbors ⊆ List.range n) (fails : ¬ commonAfterReselection n neighbors) :
    n ≤ neighbors.length := by
  by_contra shorter
  exact fails (every_smaller_neighborhood_after_reselection scope (by omega))

/-- Two different targets can share one witness row while choosing their own outputs. -/
def withPeerWitness (targetIndex witnessIndex : Nat) : Plan :=
  ((rightPlan targetIndex).1,
    ((positive (rightHost witnessIndex),positive (peerBadOutput targetIndex)),
      (positive (rightOther witnessIndex),positive (rightGood targetIndex))))

theorem shared_peer_witness_escape :
    Valid (prepared distinctIndex 2 2) (leftPlan 0) ∧
    Valid (prepared distinctIndex 2 2) (withPeerWitness 0 1) ∧
    Valid (prepared distinctIndex 2 2) (rightPlan 1) ∧
    Reachable.together (oracle distinctIndex 2 2) (leftPlan 0) (withPeerWitness 0 1) = true ∧
    Reachable.together (oracle distinctIndex 2 2) (leftPlan 0) (rightPlan 1) = true ∧
    Reachable.together (oracle distinctIndex 2 2) (withPeerWitness 0 1) (rightPlan 1) = true := by
  refine ⟨left_valid_with_blockers distinctIndex (by decide),?_,
    right_valid_with_blockers distinctIndex (by decide),?_,?_,?_⟩
  · constructor
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro move used
      rcases List.mem_pair.mp used with rfl | rfl <;> decide +kernel
  · decide +kernel
  · exact (original_outputs_table distinctIndex (by decide) (by decide)).trans rfl
  · decide +kernel

#print axioms prepares_with_blockers
#print axioms left_valid_with_blockers
#print axioms right_valid_with_blockers
#print axioms left_first_output_forced
#print axioms right_first_output_forced
#print axioms original_outputs_table
#print axioms peers_remain_compatible
#print axioms reselect_exact
#print axioms every_smaller_neighborhood_after_reselection
#print axioms full_neighborhood_fails_after_reselection
#print axioms original_reselection_resolves
#print axioms base_with_blockers_row_bound
#print axioms reselection_certificate_sharp
#print axioms shared_peer_witness_escape

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.PeerMatrix.Forced
