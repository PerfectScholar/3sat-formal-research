import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesis

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.PeerMatrix

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

set_option maxRecDepth 18000
set_option maxHeartbeats 600000

abbrev Edge := Nat × Nat

def negativeRow (e : Edge) : Clause Nat := [(e.1,false),(e.2,false)]

def positive (v : Nat) : Literal Nat := (v,true)

theorem mutex_feasible (edges : List Edge) (ps : List Nat) :
    Shared.check (GuardImplicationTable.build (edges.map negativeRow)) (ps.map positive) = true ↔
      ∀ e ∈ edges, ¬(e.1 ∈ ps ∧ e.2 ∈ ps) := by
  let f : CNF Nat := edges.map negativeRow
  have width : Binary f := by
    intro r used
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
    exact le_rfl
  rw [Shared.pairwise_extend width,viable_exact width]
  constructor
  · rintro ⟨a,body,pins⟩ e used ⟨left,right⟩
    have x := pins (positive e.1) (List.mem_map_of_mem left)
    have y := pins (positive e.2) (List.mem_map_of_mem right)
    have row := (CNF.eval_eq_true_iff ..).mp body _ (List.mem_map_of_mem used)
    change a e.1 = true at x
    change a e.2 = true at y
    simp [negativeRow,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y] at row
  · intro excludes
    let a (v : Nat) := ps.contains v
    refine ⟨a, (CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro c used
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
      have clean := excludes e he
      by_cases left : e.1 ∈ ps
      · have right : e.2 ∉ ps := fun h => clean ⟨left,h⟩
        simp [negativeRow,Clause.eval_cons,Clause.eval_nil,Literal.eval,a,left,right]
      · simp [negativeRow,Clause.eval_cons,Clause.eval_nil,Literal.eval,a,left]
    · intro l used
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
      exact List.contains_iff_mem.mpr hv

def leftHost (i : Nat) : Nat := 8*i + 8
def peerDrop (j : Nat) : Nat := 8*j + 10
def peerBadOutput (j : Nat) : Nat := 8*j + 11
def rightHost (j : Nat) : Nat := 8*j + 13

def probes (i j : Nat) : List Nat := [3,0,peerDrop j,leftHost i,rightHost j]

/-- The first two edge families are local-output guards. The last family
encodes which pairs of old witnesses can share a model. -/
def edges (allow : Nat → Nat → Bool) (m n : Nat) : List Edge :=
  (List.range n).flatMap fun j =>
    [(1,peerBadOutput j),(rightHost j,1)] ++
    ((List.range m).map fun i => (leftHost i,peerBadOutput j)) ++
    ((List.range m).filter fun i => !allow i j).map fun i => (leftHost i,rightHost j)

theorem arbitrary_guard_matrix (allow : Nat → Nat → Bool) {m n i j : Nat} (inside : i < m) (atPeer : j < n) :
    Shared.check (GuardImplicationTable.build ((edges allow m n).map negativeRow))
      ((probes i j).map positive) = allow i j := by
  have badOut (k : Nat) : peerBadOutput k ∉ probes i j := by
    simp only [probes,List.mem_cons,List.not_mem_nil,or_false,peerBadOutput,peerDrop,leftHost,rightHost]
    omega
  have one : (1 : Nat) ∉ probes i j := by
    simp only [probes,List.mem_cons,List.not_mem_nil,or_false,peerDrop,leftHost,rightHost]
    omega
  have left (k : Nat) : leftHost k ∈ probes i j ↔ k = i := by
    simp only [probes,List.mem_cons,List.not_mem_nil,or_false,peerDrop,leftHost,rightHost]
    omega
  have right (k : Nat) : rightHost k ∈ probes i j ↔ k = j := by
    simp only [probes,List.mem_cons,List.not_mem_nil,or_false,peerDrop,leftHost,rightHost]
    omega
  apply Bool.eq_iff_iff.mpr
  rw [mutex_feasible]
  constructor
  · intro respects
    apply Bool.eq_true_of_not_eq_false
    intro refused
    have hfilter : i ∈ (List.range m).filter (fun i => !allow i j) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr inside,by simp [refused]⟩
    have present : (leftHost i,rightHost j) ∈ edges allow m n := by
      apply List.mem_flatMap.mpr
      refine ⟨j,List.mem_range.mpr atPeer,?_⟩
      exact List.mem_append_right _ (List.mem_map_of_mem (f := fun i => (leftHost i,rightHost j)) hfilter)
    exact respects _ present ⟨(left i).mpr rfl,(right j).mpr rfl⟩
  · intro permits e used ⟨seenL,seenR⟩
    obtain ⟨k,_,inRows⟩ := List.mem_flatMap.mp used
    rcases List.mem_append.mp inRows with early | conflict
    · rcases List.mem_append.mp early with unit | guard
      · rcases List.mem_pair.mp unit with rfl | rfl
        · exact one seenL
        · exact one seenR
      · obtain ⟨h,_,rfl⟩ := List.mem_map.mp guard
        exact badOut k seenR
    · obtain ⟨h,which,rfl⟩ := List.mem_map.mp conflict
      have absent := (List.mem_filter.mp which).2
      rw [(left h).mp seenL,(right k).mp seenR,permits] at absent
      contradiction

abbrev Lit := Literal Nat

def leftTarget : Clause Nat := [positive 0,positive 1,positive 2]

def leftOther (i : Nat) : Nat := 8*i+9

def rightGood (j : Nat) : Nat := 8*j+12

def rightOther (j : Nat) : Nat := 8*j+14

def rightTarget (j : Nat) : Clause Nat :=
  [positive (peerDrop j),positive (peerBadOutput j),positive (rightGood j)]

def leftPlan (i : Nat) : Plan :=
  ((leftTarget,positive 0),((positive (leftHost i),positive 1),(positive (leftOther i),positive 2)))

def rightPlan (j : Nat) : Plan :=
  ((rightTarget j,positive (peerDrop j)),
    ((positive (rightHost j),positive (peerBadOutput j)),(positive (rightOther j),positive (rightGood j))))

def frame (allow : Nat → Nat → Bool) (m n : Nat) : CNF Nat :=
  (edges allow m n).map negativeRow

def view (allow : Nat → Nat → Bool) (m n : Nat) : PinOracle :=
  (GuardImplicationTable.build (frame allow m n),positive 3)

open Shared (compatible)

private theorem unit_binary {f : CNF Nat} (thin : Binary f) (p : Lit) :
    Binary (pinned f p) := by
  intro r used
  rcases List.mem_cons.mp used with rfl | past
  · change 1 ≤ 2
    decide
  · exact thin _ past

private theorem pair_realized {f : CNF Nat} (thin : Binary f) (x y : Lit) :
    compatible (GuardImplicationTable.build f) x y = true ↔
      ∃ a, f.eval a = true ∧ a x.1 = x.2 ∧ a y.1 = y.2 := by
  rw [compatible, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (GuardImplicationTable.precedes (GuardImplicationTable.build f) x y.negate = true) ↔ _
  rw [GuardImplicationTable.precedes_exact thin]
  constructor
  · intro denied
    by_contra no
    apply denied
    intro a body left
    exact (Literal.eval_eq_true_iff ..).mpr ((holds_negate a y).mpr fun right =>
      no ⟨a,body,(Literal.eval_eq_true_iff ..).mp left,right⟩)
  · rintro ⟨a,body,left,right⟩ implies
    exact (holds_negate a y).mp
      ((Literal.eval_eq_true_iff ..).mp (implies a body ((Literal.eval_eq_true_iff ..).mpr left))) right

private theorem reuse_for_pin {f : CNF Nat} (thin : Binary f) (p x y : Lit) :
    compatible (GuardImplicationTable.build (pinned f p)) x y =
      Shared.check (GuardImplicationTable.build f) [p,x,y] := by
  apply Bool.eq_iff_iff.mpr
  rw [pair_realized (unit_binary thin p), Shared.pairwise_extend thin, viable_exact thin]
  have unit (a : Nat → Bool) : (pinned f p).eval a = true ↔ a p.1 = p.2 ∧ f.eval a = true := by
    simp only [pinned,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.and_eq_true,
      Literal.eval_eq_true_iff]
  constructor
  · rintro ⟨a,pins,left,right⟩
    obtain ⟨on,body⟩ := (unit a).mp pins
    refine ⟨a,body,?_⟩
    intro l used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> assumption
  · rintro ⟨a,body,holds⟩
    exact ⟨a,(unit a).mpr ⟨holds p (by simp),body⟩,holds x (by simp),holds y (by simp)⟩



private theorem mutex_width (edges : List Edge) : Binary (edges.map negativeRow) := by
  intro r used
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
  exact le_rfl

theorem compatible_positive (es : List Edge) (x y : Nat) :
    pinCompatible (GuardImplicationTable.build (es.map negativeRow),positive 3)
      (positive x) (positive y) = true ↔ ∀ e ∈ es, ¬(e.1 ∈ [3,x,y] ∧ e.2 ∈ [3,x,y]) := by
  rw [pin_compatible_exact (mutex_width es),reuse_for_pin (mutex_width es)]
  exact mutex_feasible es [3,x,y]

theorem frame_edges {allow : Nat → Nat → Bool} {m n : Nat} {e : Edge}
    (used : e ∈ edges allow m n) :
    (∃ j, e = (1,peerBadOutput j)) ∨ (∃ j, e = (rightHost j,1)) ∨
      (∃ h j, e = (leftHost h,peerBadOutput j)) ∨ (∃ h j, e = (leftHost h,rightHost j)) := by
  obtain ⟨j,_,member⟩ := List.mem_flatMap.mp used
  rcases List.mem_append.mp member with prior | extra
  · rcases List.mem_append.mp prior with fixed | cross
    · rcases List.mem_pair.mp fixed with rfl | rfl
      · exact Or.inl ⟨j,rfl⟩
      · exact Or.inr (Or.inl ⟨j,rfl⟩)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp cross
      exact Or.inr (Or.inr (Or.inl ⟨i,j,rfl⟩))
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp extra
    exact Or.inr (Or.inr (Or.inr ⟨i,j,rfl⟩))

private theorem central_output_ban (allow : Nat → Nat → Bool) {m n j : Nat} (used : j < n) :
    (1,peerBadOutput j) ∈ edges allow m n := by
  apply List.mem_flatMap.mpr
  exact ⟨j,List.mem_range.mpr used,List.mem_append_left _ (List.mem_append_left _ (by simp))⟩

private theorem right_witness_ban (allow : Nat → Nat → Bool) {m n j : Nat} (used : j < n) :
    (rightHost j,1) ∈ edges allow m n := by
  apply List.mem_flatMap.mpr
  exact ⟨j,List.mem_range.mpr used,List.mem_append_left _ (List.mem_append_left _ (by simp))⟩

private theorem left_witness_ban (allow : Nat → Nat → Bool) {m n i j : Nat}
    (inside : i < m) (used : j < n) :
    (leftHost i,peerBadOutput j) ∈ edges allow m n := by
  apply List.mem_flatMap.mpr
  exact ⟨j,List.mem_range.mpr used,List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := fun i => (leftHost i,peerBadOutput j)) (List.mem_range.mpr inside)))⟩

private theorem banned_incompatible {allow : Nat → Nat → Bool} {m n : Nat} {x y : Nat}
    (edge : (x,y) ∈ edges allow m n ∨ (y,x) ∈ edges allow m n) :
    pinCompatible (view allow m n) (positive x) (positive y) = false := by
  apply Bool.eq_false_iff.mpr
  intro compatible
  have allowed := (compatible_positive (edges allow m n) x y).mp compatible
  rcases edge with edge | edge
  · exact allowed _ edge ⟨by simp,by simp⟩
  · exact allowed _ edge ⟨by simp,by simp⟩

private theorem positive_symmetric (allow : Nat → Nat → Bool) (m n x y : Nat) :
    pinCompatible (view allow m n) (positive x) (positive y) =
      pinCompatible (view allow m n) (positive y) (positive x) := by
  apply Bool.eq_iff_iff.mpr
  change pinCompatible (GuardImplicationTable.build ((edges allow m n).map negativeRow),positive 3)
      (positive x) (positive y) = true ↔ _
  rw [compatible_positive]
  change (∀ e ∈ edges allow m n, ¬(e.1 ∈ [3,x,y] ∧ e.2 ∈ [3,x,y])) ↔
    pinCompatible (GuardImplicationTable.build ((edges allow m n).map negativeRow),positive 3)
      (positive y) (positive x) = true
  rw [compatible_positive]
  simp only [List.mem_cons,List.not_mem_nil,or_left_comm,or_comm,or_assoc]

private theorem compatible_self_all (allow : Nat → Nat → Bool) (m n x : Nat) :
    pinCompatible (view allow m n) (positive x) (positive x) = true := by
  have fit := (compatible_positive (edges allow m n) x x).mpr ?_
  · exact fit
  · intro e used ⟨a,b⟩
    rcases frame_edges used with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false,peerBadOutput,leftHost,rightHost] at a b <;> omega

private theorem compatible_left_right {allow : Nat → Nat → Bool} {m n j x y : Nat}
    (hx : x ≤ 2)
    (hy : y = peerDrop j ∨ y = peerBadOutput j ∨ y = rightGood j)
    (ok : ¬ (x = 1 ∧ y = peerBadOutput j)) :
    pinCompatible (view allow m n) (positive x) (positive y) = true := by
  apply (compatible_positive (edges allow m n) x y).mpr
  intro e used ⟨a,b⟩
  rcases frame_edges used with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨i,k,rfl⟩ | ⟨i,k,rfl⟩ <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,peerDrop,peerBadOutput,
      rightGood,leftHost,rightHost] at a b hy ok <;> omega

private theorem compatible_right_right {allow : Nat → Nat → Bool} {m n j k x y : Nat}
    (hx : x = peerDrop j ∨ x = peerBadOutput j ∨ x = rightGood j)
    (hy : y = peerDrop k ∨ y = peerBadOutput k ∨ y = rightGood k) :
    pinCompatible (view allow m n) (positive x) (positive y) = true := by
  apply (compatible_positive (edges allow m n) x y).mpr
  intro e used ⟨a,b⟩
  rcases frame_edges used with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,peerDrop,peerBadOutput,
      rightGood,leftHost,rightHost] at a b hx hy <;> omega

private theorem guard_seen {allow : Nat → Nat → Bool} {m n i j : Nat} (inside : i < m) (atPeer : j < n) :
    Shared.check (view allow m n).1
      (Reachable.antecedents (view allow m n).2 (leftPlan i) (rightPlan j)
        (leftPlan i).2.1 (rightPlan j).2.1) = allow i j := by
  exact arbitrary_guard_matrix allow inside atPeer

theorem actual_compatibility_matrix (allow : Nat → Nat → Bool) {m n i j : Nat}
    (inside : i < m) (atPeer : j < n) :
    Reachable.together (view allow m n) (leftPlan i) (rightPlan j) = !(allow i j) := by
  have notSame : leftPlan i ≠ rightPlan j := by
    intro eq
    have d : (0 : Nat) = peerDrop j := congrArg (fun p => (dropped p).1) eq
    simp only [peerDrop] at d
    omega
  have clash : pinCompatible (view allow m n) (leftPlan i).2.1.2 (rightPlan j).2.1.2 = false :=
    banned_incompatible (Or.inl (central_output_ban allow atPeer))
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro together
    have checks := (Reachable.together_exact ..).mp together |>.resolve_left notSame
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro yes
    have possible := (guard_seen inside atPeer).trans yes
    have forward := checks _ (by simp) _ (by simp) possible
    rw [clash] at forward
    contradiction
  · intro refused
    apply (Reachable.together_exact ..).mpr
    apply Or.inr
    intro a ha b hb possible
    rcases List.mem_pair.mp ha with rfl | rfl <;> rcases List.mem_pair.mp hb with rfl | rfl
    · rw [guard_seen inside atPeer] at possible
      rw [Bool.not_eq_true'] at refused
      rw [refused] at possible
      contradiction
    · exact compatible_left_right (x := 1) (j := j) (by omega) (Or.inr (Or.inr rfl))
        (by simp [rightGood,peerBadOutput])
    · exact compatible_left_right (x := 2) (j := j) (by omega) (Or.inr (Or.inl rfl))
        (by simp)
    · exact compatible_left_right (x := 2) (j := j) (by omega) (Or.inr (Or.inr rfl))
        (by simp)

theorem peers_always_combine (allow : Nat → Nat → Bool) (m n j k : Nat) :
    Reachable.together (view allow m n) (rightPlan j) (rightPlan k) = true := by
  apply (Reachable.together_exact ..).mpr
  apply Or.inr
  intro a ha b hb _
  rcases List.mem_pair.mp ha with rfl | rfl <;> rcases List.mem_pair.mp hb with rfl | rfl
  · exact compatible_right_right (j := j) (k := k) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  · exact compatible_right_right (j := j) (k := k) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  · exact compatible_right_right (j := j) (k := k) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
  · exact compatible_right_right (j := j) (k := k) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))



theorem frame_row_bound (allow : Nat → Nat → Bool) (m n : Nat) :
    (frame allow m n).length ≤ n * (2 + m + m) := by
  let rows (j : Nat) : List Edge :=
    [(1,peerBadOutput j),(rightHost j,1)] ++
    ((List.range m).map fun i => (leftHost i,peerBadOutput j)) ++
    ((List.range m).filter fun i => !allow i j).map fun i => (leftHost i,rightHost j)
  have rowBound (j : Nat) : (rows j).length ≤ 2 + m + m := by
    have inner := List.length_filter_le (fun i => !allow i j) (List.range m)
    simp only [List.length_range] at inner
    simp only [rows,List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range]
    omega
  have allRows (js : List Nat) : (js.flatMap rows).length ≤ js.length * (2 + m + m) := by
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      have hj := rowBound j
      omega
  simpa only [frame,edges,List.length_map,List.length_range,rows] using allRows (List.range n)

def targetRows (n : Nat) : CNF Nat := leftTarget :: (List.range n).map rightTarget

def witnessRows (m n : Nat) : CNF Nat :=
  ((List.range m).map fun i => witness (leftPlan i)) ++
    ((List.range n).map fun j => witness (rightPlan j))

def demands (m n : Nat) : CNF Nat := targetRows n ++ witnessRows m n

theorem in_positive_triple {z : Lit} {x y w : Nat}
    (used : z ∈ [positive x,positive y,positive w]) :
    ∃ v, z = positive v ∧ (v = x ∨ v = y ∨ v = w) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact ⟨x,rfl,Or.inl rfl⟩
  · exact ⟨y,rfl,Or.inr (Or.inl rfl)⟩
  · exact ⟨w,rfl,Or.inr (Or.inr rfl)⟩

private theorem trim_positive (allow : Nat → Nat → Bool) (m n : Nat) (vs : List Nat) :
    Cached.trim (view allow m n) (vs.map positive) = vs.map positive := by
  apply List.filter_eq_self.mpr
  intro z used
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp used
  exact compatible_self_all allow m n x

theorem prepared_rows (allow : Nat → Nat → Bool) (m n : Nat) :
    (Cached.prepare (view allow m n) (demands m n)).2 = (targetRows n,witnessRows m n) := by
  have noTrim :
      (demands m n).map (Cached.trim (view allow m n)) = demands m n := by
    calc
      _ = (demands m n).map id := by
        apply List.map_congr_left
        intro r used
        rcases List.mem_append.mp used with long | short
        · rcases List.mem_cons.mp long with rfl | other
          · exact trim_positive allow m n [0,1,2]
          · obtain ⟨j,_,rfl⟩ := List.mem_map.mp other
            exact trim_positive allow m n [peerDrop j,peerBadOutput j,rightGood j]
        · rcases List.mem_append.mp short with left | right
          · obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
            exact trim_positive allow m n [leftHost i,leftOther i]
          · obtain ⟨j,_,rfl⟩ := List.mem_map.mp right
            exact trim_positive allow m n [rightHost j,rightOther j]
      _ = _ := List.map_id _
  simp only [Cached.prepare,noTrim]
  simp [demands,targetRows,witnessRows,leftTarget,rightTarget,
    witness,leftPlan,rightPlan,List.filter_map,Function.comp_def]

private theorem stable_from {o : PinOracle} {ds : CNF Nat} {r : Clause Nat} {d : Lit} {m : Move}
    (diag : pinCompatible o m.2 m.2 = true)
    (transfer : ∀ s ∈ ds, s ≠ r → ∀ z ∈ s,
      pinCompatible o m.1 z = false ∨ pinCompatible o m.2 z = true) :
    Cached.stable o ds r d m = true := by
  unfold Cached.stable
  refine Bool.and_eq_true_iff.mpr ⟨diag,List.all_eq_true.mpr ?_⟩
  intro s used
  by_cases same : s = r
  · simp [same]
  · apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    apply List.all_eq_true.mpr
    intro z seen
    rcases transfer s used same z seen with bad | good
    · simp [bad]
    · simp [good]

theorem left_stable {allow : Nat → Nat → Bool} {m n i : Nat} (inside : i < m)
    (other : Bool) :
    Cached.stable (view allow m n) (targetRows n) (leftTarget) (positive 0)
      (if other then (leftPlan i).2.2 else (leftPlan i).2.1) = true := by
  let host := if other then leftOther i else leftHost i
  let out : Nat := if other then 2 else 1
  have move : (if other then (leftPlan i).2.2 else (leftPlan i).2.1) =
      (positive host,positive out) := by cases other <;> rfl
  rw [move]
  refine stable_from (o := view allow m n) (ds := targetRows n) (r := leftTarget)
    (d := positive 0) (m := (positive host,positive out)) (compatible_self_all allow m n out) ?_
  intro s used different z this
  rcases List.mem_cons.mp used with rfl | peer
  · exact (different rfl).elim
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp peer
  obtain ⟨v,rfl,onPeer⟩ := in_positive_triple this
  by_cases bad : out = 1 ∧ v = peerBadOutput j
  · have first : other = false := by cases other <;> simp_all [out]
    have old : host = leftHost i := by simp [host,first]
    apply Or.inl
    rw [old,bad.2]
    exact banned_incompatible (Or.inl (left_witness_ban allow inside (List.mem_range.mp hj)))
  · have bound : out ≤ 2 := by cases other <;> simp [out]
    exact Or.inr (compatible_left_right bound onPeer bad)

theorem right_stable {allow : Nat → Nat → Bool} {m n j : Nat} (atPeer : j < n)
    (other : Bool) :
    Cached.stable (view allow m n) (targetRows n) (rightTarget j) (positive (peerDrop j))
      (if other then (rightPlan j).2.2 else (rightPlan j).2.1) = true := by
  let host := if other then rightOther j else rightHost j
  let out := if other then rightGood j else peerBadOutput j
  have move : (if other then (rightPlan j).2.2 else (rightPlan j).2.1) =
      (positive host,positive out) := by cases other <;> rfl
  rw [move]
  have onPeer : out = peerDrop j ∨ out = peerBadOutput j ∨ out = rightGood j := by
    cases other <;> simp [out]
  refine stable_from (o := view allow m n) (ds := targetRows n) (r := rightTarget j)
    (d := positive (peerDrop j)) (m := (positive host,positive out))
    (compatible_self_all allow m n out) ?_
  intro s used _ z this
  rcases List.mem_cons.mp used with rfl | peer
  · obtain ⟨v,rfl,inCenter⟩ := in_positive_triple this
    by_cases bad : v = 1 ∧ out = peerBadOutput j
    · have first : other = false := by
        cases other
        · rfl
        · have impossible : rightGood j = peerBadOutput j := bad.2
          simp [rightGood,peerBadOutput] at impossible
      have old : host = rightHost j := by simp [host,first]
      apply Or.inl
      rw [old,bad.1]
      exact banned_incompatible (Or.inl (right_witness_ban allow atPeer))
    · apply Or.inr
      change pinCompatible (view allow m n) (positive out) (positive v) = true
      rw [positive_symmetric allow m n out v]
      exact compatible_left_right (by omega) onPeer bad
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp peer
    obtain ⟨v,rfl,onOther⟩ := in_positive_triple this
    exact Or.inr (compatible_right_right onPeer onOther)

private theorem old_rows {allow : Nat → Nat → Bool} {m n : Nat} :
    (Borrowed.prepare (pinned (frame allow m n) (positive 3)) (demands m n)).2 =
      (targetRows n,witnessRows m n) := by
  exact (Synthesis.source_preparation (f := frame allow m n) (mutex_width (edges allow m n))
    (positive 3) (demands m n)).1.symm.trans (prepared_rows allow m n)

private theorem old_stable {allow : Nat → Nat → Bool} {m n : Nat} {r : Clause Nat} {d : Lit} {q : Move}
    (ok : Cached.stable (view allow m n) (targetRows n) r d q = true) :
    Borrowed.stable (GuardImplicationTable.build (pinned (frame allow m n) (positive 3)))
      (targetRows n) r d q = true := by
  have eq x y : pinCompatible (view allow m n) x y =
      compatible (GuardImplicationTable.build (pinned (frame allow m n) (positive 3))) x y :=
    pin_compatible_exact (mutex_width (edges allow m n)) (positive 3) x y
  simpa only [Cached.stable,Borrowed.stable,eq] using ok

theorem left_plan_valid (allow : Nat → Nat → Bool) {m n i : Nat} (inside : i < m) :
    Valid (Borrowed.prepare (pinned (frame allow m n) (positive 3)) (demands m n)) (leftPlan i) := by
  constructor
  · rw [old_rows]
    exact List.mem_cons_self
  · rw [old_rows]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr inside))
  · simp [remaining,target,dropped,leftPlan,leftTarget,positive]
  · intro move used
    rw [old_rows]
    rcases List.mem_pair.mp used with rfl | rfl
    · refine ⟨by simp [remaining,target,dropped,leftPlan,leftTarget,positive],?_⟩
      apply old_stable
      exact left_stable inside false
    · refine ⟨by simp [remaining,target,dropped,leftPlan,leftTarget,positive],?_⟩
      apply old_stable
      exact left_stable inside true

theorem right_plan_valid (allow : Nat → Nat → Bool) {m n j : Nat} (atPeer : j < n) :
    Valid (Borrowed.prepare (pinned (frame allow m n) (positive 3)) (demands m n)) (rightPlan j) := by
  have used := List.mem_range.mpr atPeer
  have kept : remaining (target (rightPlan j)) (dropped (rightPlan j)) =
      [positive (peerBadOutput j),positive (rightGood j)] := by
    have h₁ : peerBadOutput j ≠ peerDrop j := by simp [peerBadOutput,peerDrop]
    have h₂ : rightGood j ≠ peerDrop j := by simp [rightGood,peerDrop]
    simp [remaining,target,dropped,rightPlan,rightTarget,positive,h₁,h₂]
  constructor
  · rw [old_rows]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem used)
  · rw [old_rows]
    exact List.mem_append_right _ (List.mem_map_of_mem used)
  · rw [kept]
    rfl
  · intro move selected
    rw [old_rows,kept]
    rcases List.mem_pair.mp selected with rfl | rfl
    · refine ⟨by simp [rightPlan],?_⟩
      apply old_stable
      exact right_stable atPeer false
    · refine ⟨by simp [rightPlan],?_⟩
      apply old_stable
      exact right_stable atPeer true


def diagonal (n i j : Nat) : Bool :=
  Reachable.together (view (fun u v => u == v) n n) (leftPlan i) (rightPlan j)

theorem every_smaller_neighborhood {n : Nat} {neighbors : List Nat}
    (scope : neighbors ⊆ List.range n) (few : neighbors.length < n) :
    ∃ i < n, ∀ j ∈ neighbors, diagonal n i j = true := by
  have missing : ∃ i ∈ List.range n, i ∉ neighbors := by
    by_contra no
    have covers : List.range n ⊆ neighbors := by
      intro i hi
      by_contra out
      exact no ⟨i,hi,out⟩
    have size := (List.nodup_range (n := n)).length_le_of_subset covers
    simp only [List.length_range] at size
    omega
  obtain ⟨i,inside,out⟩ := missing
  refine ⟨i,List.mem_range.mp inside,?_⟩
  intro j used
  unfold diagonal
  rw [actual_compatibility_matrix (fun u v => u == v) (List.mem_range.mp inside)
    (List.mem_range.mp (scope used)),Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun same => out ((beq_iff_eq.mp same).symm ▸ used))

theorem no_witness_for_full_neighborhood {n i : Nat} (inside : i < n) :
    ∃ j < n, diagonal n i j = false := by
  refine ⟨i,inside,?_⟩
  simp [diagonal,actual_compatibility_matrix (fun u v => u == v) inside inside]


/-- A failed finite common-witness check has a certificate with at most one
neighbor per recipe. The diagonal family makes this cardinality sharp. -/
theorem failed_intersection_certificate (accepts : Nat → Nat → Bool) (recipes neighbors : List Nat)
    (fails : ∀ i ∈ recipes, ∃ j ∈ neighbors, accepts i j = false) :
    ∃ kept : List Nat, kept ⊆ neighbors ∧ kept.length ≤ recipes.length ∧
      ∀ i ∈ recipes, ∃ j ∈ kept, accepts i j = false := by
  induction recipes with
  | nil =>
    exact ⟨[],List.nil_subset _,Nat.le_refl _,by simp⟩
  | cons i rest ih =>
    obtain ⟨j,hj,blocks⟩ := fails i List.mem_cons_self
    obtain ⟨kept,subset,bound,covers⟩ := ih (fun k hk => fails k (List.mem_cons_of_mem _ hk))
    refine ⟨j :: kept,?_,Nat.succ_le_succ bound,?_⟩
    · intro k used
      rcases List.mem_cons.mp used with rfl | later
      · exact hj
      · exact subset later
    · intro k used
      rcases List.mem_cons.mp used with rfl | later
      · exact ⟨j,List.mem_cons_self,blocks⟩
      · obtain ⟨l,hl,bad⟩ := covers k later
        exact ⟨l,List.mem_cons_of_mem _ hl,bad⟩

theorem diagonal_certificate_sharp {n : Nat} {neighbors : List Nat}
    (scope : neighbors ⊆ List.range n)
    (fails : ∀ i < n, ∃ j ∈ neighbors, diagonal n i j = false) :
    n ≤ neighbors.length := by
  by_contra short
  obtain ⟨i,inside,accepts⟩ := every_smaller_neighborhood scope (by omega)
  obtain ⟨j,hj,bad⟩ := fails i inside
  rw [accepts j hj] at bad
  contradiction

#print axioms mutex_feasible
#print axioms arbitrary_guard_matrix
#print axioms actual_compatibility_matrix
#print axioms peers_always_combine
#print axioms frame_row_bound
#print axioms prepared_rows
#print axioms left_plan_valid
#print axioms right_plan_valid
#print axioms every_smaller_neighborhood
#print axioms no_witness_for_full_neighborhood
#print axioms failed_intersection_certificate
#print axioms diagonal_certificate_sharp

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.PeerMatrix
