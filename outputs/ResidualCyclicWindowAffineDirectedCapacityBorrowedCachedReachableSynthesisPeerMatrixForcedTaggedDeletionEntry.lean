import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisPeerMatrixForcedTaggedDeletion
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominance

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.PeerMatrix.Forced.Tagged.Deletion.Entry

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

set_option maxRecDepth 18000
set_option maxHeartbeats 750000

private theorem findSome_succeeds {A B : Type} (xs : List A) (f : A → Option B)
    {x : A} {a : B} (used : x ∈ xs) (success : f x = some a) :
    ∃ b, xs.findSome? f = some b := by
  cases run : xs.findSome? f with
  | none =>
    have failed := List.findSome?_eq_none_iff.mp run x used
    rw [success] at failed
    contradiction
  | some b => exact ⟨b,rfl⟩

private theorem read_succeeds {p : Borrowed.Position} {q : Plan} (good : Valid p q)
    {m : Move} (h : m ∈ [q.2.1,q.2.2]) :
    ∃ a, Borrowed.read p (target q) (dropped q) m.1 = some a := by
  obtain ⟨kept,stable⟩ := good.outputs m h
  cases run : Borrowed.read p (target q) (dropped q) m.1 with
  | none =>
    exact (List.find?_eq_none.mp run m.2 kept stable).elim
  | some a => exact ⟨a,rfl⟩

/-- The existing first-success traversal reaches every selected row with at
least one valid plan whose deleted literal belongs to that row. -/
theorem valid_row_is_proposed {p : Borrowed.Position} {q : Plan} (good : Valid p q)
    (dropInRow : dropped q ∈ target q) :
    ∃ r, Borrowed.propose p (target q) = some r := by
  obtain ⟨a,readA⟩ := read_succeeds good (m := q.2.1) (by simp)
  obtain ⟨b,readB⟩ := read_succeeds good (m := q.2.2) (by simp)
  have oneWitness : Borrowed.readWitness p (target q) (dropped q) (witness q) =
      some ((target q,dropped q),((q.2.1.1,a),(q.2.2.1,b))) := by
    simp [Borrowed.readWitness,witness,readA,readB]
  obtain ⟨r,selected⟩ := findSome_succeeds p.2.2 (Borrowed.readWitness p (target q) (dropped q))
    good.witness_selected oneWitness
  exact findSome_succeeds (target q) _ dropInRow (by simpa only [good.small,ite_true] using selected)

private theorem map_filterMap_exact {A B : Type} {f : A → Option B} {g : B → A} {xs : List A}
    (rows : ∀ x ∈ xs, ∃ y, f x = some y ∧ g y = x) :
    (xs.filterMap f).map g = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨y,read,same⟩ := rows x (by simp)
    have rest := ih (fun a ha => rows a (by simp [ha]))
    simp [read,same,rest]

theorem validSeed {f ms : CNF Nat} (thin : Binary f) (pin : Lit)
    {q : Plan} (used : q ∈ Cached.plans (Cached.prepare (GuardImplicationTable.build f,pin) ms)) :
    Valid (Borrowed.prepare (pinned f pin) ms) q :=
  Synthesis.source_plan_valid ((Synthesis.source_preparation thin pin ms).2 ▸ used)

theorem proposals_have_exact_targets {f ms : CNF Nat} (thin : Binary f) (pin : Lit)
    (available : ∀ r ∈ (Borrowed.prepare (pinned f pin) ms).2.1,
      ∃ q : Plan, Valid (Borrowed.prepare (pinned f pin) ms) q ∧ target q = r ∧ dropped q ∈ r) :
    (Cached.plans (Cached.prepare (GuardImplicationTable.build f,pin) ms)).map target =
      (Borrowed.prepare (pinned f pin) ms).2.1 := by
  rw [(Synthesis.source_preparation thin pin ms).2]
  unfold Borrowed.plans
  apply map_filterMap_exact
  intro r used
  obtain ⟨q,good,isRow,inRow⟩ := available r used
  have hd : dropped q ∈ target q := isRow ▸ inRow
  obtain ⟨out,found⟩ := valid_row_is_proposed good hd
  rw [isRow] at found
  exact ⟨out,found,(Borrowed.propose_valid used found).1⟩

/-- Success at the actual dominance projection entry carries a compatible
legal plan for every target already selected by the first-success pass. -/
theorem dominance_success_has_family {f ms extra : CNF Nat} (thin : Binary f) (pin : Lit)
    (made : Dominance.projectRows (GuardImplicationTable.build f,pin) ms = some extra) :
    ∃ qs : List Plan, clauses qs = extra ∧
      (∀ q ∈ qs, Valid (Borrowed.prepare (pinned f pin) ms) q) ∧
      (∀ q ∈ qs, ∀ r ∈ qs, Reachable.together (GuardImplicationTable.build f,pin) q r = true) ∧
      (∀ t, t ∈ qs.map target ↔ t ∈ (Cached.plans (Cached.prepare (GuardImplicationTable.build f,pin) ms)).map target) := by
  let p := Cached.prepare (GuardImplicationTable.build f,pin) ms
  let ps := Cached.plans p
  let ready := ps.all (fun q => ps.all (Reachable.together p.1 q))
  change (if ready then some (clauses ps)
    else (Synthesis.synthesize p (Dominance.elect p ps.dedup)).map clauses) = some extra at made
  by_cases fast : ready = true
  · rw [ite_eq_left fast] at made
    exact ⟨ps,Option.some.inj made,fun _ h => validSeed thin pin h,
      fun q hq r hr => List.all_eq_true.mp (List.all_eq_true.mp fast q hq) r hr,fun _ => Iff.rfl⟩
  · rw [ite_eq_right fast] at made
    obtain ⟨qs,found,projected⟩ := Option.map_eq_some_iff.mp made
    obtain ⟨bits,model,answer⟩ := Option.map_eq_some_iff.mp found
    subst qs
    have valid := Dominance.elected_valid thin pin
      (Synthesis.choose_model_sound (Synthesis.rules_width p (Dominance.elect p ps.dedup)) model)
    refine ⟨_,projected,valid.1,fun q hq r hr => List.all_eq_true.mp (List.all_eq_true.mp valid.2.2 q hq) r hr,?_⟩
    intro t
    rw [Synthesis.decoded_target_order,Dominance.elected_targets]
    change t ∈ ps.dedup.map target ↔ t ∈ ps.map target
    simp only [List.mem_map,List.mem_dedup]


private theorem lockSourceShape {m n k x : Nat} (hk : k < lockCount n)
    (hx : x = (lock k).pivot ∨ x = (lock k).other) : ordinary x ∧ x < cutoff m n := by
  have scope : k/2-1 < n ∨ k < 2 := by unfold lockCount at hk; omega
  unfold lock at hx
  split at hx
  · rename_i small
    split at hx <;> simp only [ordinary,cutoff] at * <;> omega
  · rename_i big
    split at hx <;> simp only [ordinary,peerDrop,peerBadOutput,rightGood,cutoff] at * <;> omega

private theorem noEdgeWithPadding {allow : Nat → Nat → Bool} {m n : Nat} {e : Edge}
    (used : e ∈ extended allow m n) :
    e.1 ≠ 3 ∧ e.2 ≠ 3 ∧ e.1 ≠ 6 ∧ e.2 ≠ 6 ∧ e.1 ≠ e.2 := by
  rcases List.mem_append.mp used with old | new
  · have ⟨h1,h2,ne⟩ := oldNonloop old
    have ⟨h3,_,h4,_⟩ := oldNoPadding old
    exact ⟨h1,h2,h3,h4,ne⟩
  · obtain ⟨k,hk,endName,which⟩ := lockShape new
    have source := lockSourceShape (m := m) hk which
    unfold lockName cutoff at endName
    unfold ordinary cutoff at source
    omega

private theorem onePaddingIsSafe (allow : Nat → Nat → Bool) (m n v : Nat) :
    ∀ e ∈ extended allow m n, ¬ (e.1 ∈ [3,6,v] ∧ e.2 ∈ [3,6,v]) := by
  intro e used ⟨p,q⟩
  have shape := noEdgeWithPadding used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at p q
  omega

theorem paddingWorks (allow : Nat → Nat → Bool) (m n v : Nat) :
    pinCompatible (lockedOracle allow m n) (positive 6) (positive v) = true :=
  (compatible_positive (extended allow m n) 6 v).mpr (onePaddingIsSafe allow m n v)

theorem paddingWorksRight (allow : Nat → Nat → Bool) (m n v : Nat) :
    pinCompatible (lockedOracle allow m n) (positive v) (positive 6) = true := by
  apply (compatible_positive (extended allow m n) v 6).mpr
  intro e used
  simpa only [List.mem_cons,List.not_mem_nil,or_false,or_comm,or_left_comm,or_assoc] using
    onePaddingIsSafe allow m n v e used

theorem rowShape {m n : Nat} {r : Clause Nat} (used : r ∈ lockedRows m n) :
    r = leftTarget ∨ (∃ j < n, r = rightTarget j) ∨
      ∃ b, r = blocker b ∧ b ≠ 6 ∧ b ≠ 7 := by
  rcases List.mem_append.mp used with earlier | locks
  · rcases List.mem_append.mp earlier with old | tags
    · rcases List.mem_append.mp old with targets | blockers
      · rcases List.mem_cons.mp targets with rfl | peer
        · exact Or.inl rfl
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp peer
          exact Or.inr (Or.inl ⟨j,List.mem_range.mp hj,rfl⟩)
      · rcases List.mem_pair.mp blockers with rfl | rfl
        · exact Or.inr (Or.inr ⟨4,rfl,by decide,by decide⟩)
        · exact Or.inr (Or.inr ⟨5,rfl,by decide,by decide⟩)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp tags
      exact Or.inr (Or.inr ⟨tag j,rfl,by unfold tag; omega,by unfold tag; omega⟩)
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp locks
    exact Or.inr (Or.inr ⟨lockName m n k,rfl,by unfold lockName cutoff; omega,by unfold lockName cutoff; omega⟩)

theorem allRowLiteralsPositive {m n : Nat} {r : Clause Nat} (used : r ∈ lockedRows m n)
    {z : Lit} (atRow : z ∈ r) : ∃ y, z = positive y := by
  rcases rowShape used with rfl | ⟨j,_,rfl⟩ | ⟨b,rfl,_,_⟩
  · obtain ⟨y,e,_⟩ := in_positive_triple atRow
    exact ⟨y,e⟩
  · obtain ⟨y,e,_⟩ := in_positive_triple atRow
    exact ⟨y,e⟩
  · obtain ⟨y,e,_⟩ := in_positive_triple atRow
    exact ⟨y,e⟩

def auxiliaryPlan (i b : Nat) : Plan :=
  ((blocker b,positive b),((positive (leftHost i),positive 6),(positive (leftOther i),positive 6)))

theorem auxiliary_plan_valid (allow : Nat → Nat → Bool) {m n i b : Nat} (inside : i < m)
    (inRows : blocker b ∈ lockedRows m n) (different6 : b ≠ 6) (different7 : b ≠ 7) :
    Valid (preparedLocked allow m n) (auxiliaryPlan i b) := by
  have kept : remaining (target (auxiliaryPlan i b)) (dropped (auxiliaryPlan i b)) =
      [positive 6,positive 7] := by
    simp [remaining,target,dropped,auxiliaryPlan,blocker,positive,Ne.symm different6,Ne.symm different7]
  have known := left_locked_valid allow (n := n) inside
  have stable (u : Lit) :
      Cached.stable (lockedOracle allow m n) (lockedRows m n) (blocker b) (positive b) (u,positive 6) = true := by
    unfold Cached.stable
    refine Bool.and_eq_true_iff.mpr ⟨paddingWorks allow m n 6,List.all_eq_true.mpr ?_⟩
    intro r hr
    apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨v,rfl⟩ := allRowLiteralsPositive hr hz
    simp [paddingWorks allow m n v]
  constructor
  · rw [rowsLocked]
    exact inRows
  · exact known.witness_selected
  · rw [kept]
    rfl
  · intro a ha
    rw [rowsLocked,kept]
    change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (lockedBase allow m n) (positive 3))) _ _ _ _ = _
    rw [stableLocked]
    rcases List.mem_pair.mp ha with rfl | rfl
    · exact ⟨by simp [auxiliaryPlan],stable (positive (leftHost i))⟩
    · exact ⟨by simp [auxiliaryPlan],stable (positive (leftOther i))⟩

theorem every_locked_row_has_a_plan (allow : Nat → Nat → Bool) {m n : Nat} (positiveM : 0 < m)
    {r : Clause Nat} (used : r ∈ lockedRows m n) :
    ∃ q : Plan, Valid (preparedLocked allow m n) q ∧ target q = r ∧ dropped q ∈ r := by
  rcases rowShape used with rfl | ⟨j,hj,rfl⟩ | ⟨b,rfl,h6,h7⟩
  · exact ⟨leftPlan 0,left_locked_valid allow positiveM,rfl,by simp [dropped,leftPlan,leftTarget]⟩
  · exact ⟨rightPlan j,right_locked_valid allow hj,rfl,by simp [dropped,rightPlan,rightTarget]⟩
  · exact ⟨auxiliaryPlan 0 b,auxiliary_plan_valid allow positiveM used h6 h7,rfl,
      by simp [auxiliaryPlan,dropped,blocker]⟩

theorem thinFrame (allow : Nat → Nat → Bool) (m n : Nat) : Binary (lockedBase allow m n) := by
  intro r used
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
  exact le_rfl

theorem actual_proposal_targets (allow : Nat → Nat → Bool) {m n : Nat} (positiveM : 0 < m) :
    (Cached.plans (Cached.prepare (lockedOracle allow m n) (lockedDemands m n))).map target = lockedRows m n := by
  have exact := proposals_have_exact_targets (ms := lockedDemands m n) (thinFrame allow m n) (positive 3) ?_
  · exact exact.trans (congrArg Prod.fst (rowsLocked allow m n))
  · intro r used
    change r ∈ (preparedLocked allow m n).2.1 at used
    rw [rowsLocked] at used
    exact every_locked_row_has_a_plan allow positiveM used

theorem actual_proposal_count (allow : Nat → Nat → Bool) {m n : Nat} (positiveM : 0 < m) :
    (Cached.plans (Cached.prepare (lockedOracle allow m n) (lockedDemands m n))).length = 4*n+5 := by
  have count := congrArg List.length (actual_proposal_targets allow (n := n) positiveM)
  simp only [List.length_map,lockedRows,taggedRows,longRows,targetRows,lockCount,List.length_append,List.length_cons,
    List.length_nil,List.length_range] at count
  omega


private theorem center_long (m n : Nat) : leftTarget ∈ lockedRows m n :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))

private theorem peer_long {m n j : Nat} (nearby : j < n) : rightTarget j ∈ lockedRows m n :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr nearby)))))

/-- Compatibility of a plan family is enough to force a missing target
from the designated set, regardless of auxiliary rows in the family. -/
theorem a_compatible_family_omits_a_designated_target {n : Nat} {qs : List Plan}
    (valid : ∀ q ∈ qs, Valid (preparedLocked distinctIndex n n) q)
    (together : ∀ q ∈ qs, ∀ r ∈ qs, Reachable.together (lockedOracle distinctIndex n n) q r = true) :
    ∃ t ∈ targetRows n, t ∉ qs.map target := by
  by_contra complete
  have coverage : ∀ t ∈ targetRows n, t ∈ qs.map target := by
    intro t demanded
    by_contra missing
    exact complete ⟨t,demanded,missing⟩
  have needed : commonWithFreeChoices n (List.range n) := by
    obtain ⟨q,hq,qt⟩ := List.mem_map.mp (coverage leftTarget List.mem_cons_self)
    refine ⟨q,valid q hq,qt,?_⟩
    intro j hj
    have usePeer : rightTarget j ∈ targetRows n := List.mem_cons_of_mem _ (List.mem_map_of_mem hj)
    obtain ⟨r,hr,rt⟩ := List.mem_map.mp (coverage _ usePeer)
    exact ⟨r,valid r hr,rt,together q hq r hr⟩
  exact free_choices_full_neighborhood n needed

private theorem target_in_locked {m n : Nat} {t : Clause Nat} (used : t ∈ targetRows n) : t ∈ lockedRows m n :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ used))

theorem actual_first_pass_fails {n : Nat} (positiveN : 0 < n) :
    let p := Cached.prepare (lockedOracle distinctIndex n n) (lockedDemands n n)
    let qs := Cached.plans p
    qs.all (fun q => qs.all (Reachable.together p.1 q)) = false := by
  let p := Cached.prepare (lockedOracle distinctIndex n n) (lockedDemands n n)
  let qs := Cached.plans p
  change qs.all (fun q => qs.all (Reachable.together (lockedOracle distinctIndex n n) q)) = false
  apply Bool.eq_false_iff.mpr
  intro checked
  have cert (q : Plan) (hq : q ∈ qs) : Valid (preparedLocked distinctIndex n n) q :=
    validSeed (thinFrame distinctIndex n n) (positive 3) hq
  have pair q hq r hr := List.all_eq_true.mp (List.all_eq_true.mp checked q hq) r hr
  obtain ⟨t,needs,missing⟩ := a_compatible_family_omits_a_designated_target cert pair
  apply missing
  change t ∈ (Cached.plans p).map target
  rw [actual_proposal_targets distinctIndex positiveN]
  exact target_in_locked needs

theorem dominance_entry_is_undecided {n : Nat} (positiveN : 0 < n) :
    Dominance.projectRows (lockedOracle distinctIndex n n) (lockedDemands n n) = none := by
  cases run : Dominance.projectRows (lockedOracle distinctIndex n n) (lockedDemands n n) with
  | none => rfl
  | some outside =>
    obtain ⟨qs,_,valid,pair,coverage⟩ := dominance_success_has_family
      (thinFrame distinctIndex n n) (positive 3) run
    obtain ⟨t,needs,missing⟩ := a_compatible_family_omits_a_designated_target valid pair
    apply False.elim
    apply missing
    apply (coverage t).mpr
    change t ∈ (Cached.plans (Cached.prepare (lockedOracle distinctIndex n n) (lockedDemands n n))).map target
    rw [actual_proposal_targets distinctIndex positiveN]
    exact target_in_locked needs

theorem synthesis_entry_is_undecided {n : Nat} (positiveN : 0 < n) :
    Synthesis.projectRows (lockedOracle distinctIndex n n) (lockedDemands n n) = none := by
  cases run : Synthesis.projectRows (lockedOracle distinctIndex n n) (lockedDemands n n) with
  | none => rfl
  | some outside =>
    have next := Dominance.keeps_projection (thinFrame distinctIndex n n) (positive 3) run
    rw [show (GuardImplicationTable.build (lockedBase distinctIndex n n),positive 3) =
      lockedOracle distinctIndex n n from rfl,dominance_entry_is_undecided positiveN] at next
    contradiction

theorem dominance_fallback_rules_unsatisfiable {n : Nat} (positiveN : 0 < n) :
    let p := Cached.prepare (lockedOracle distinctIndex n n) (lockedDemands n n)
    ¬ (Synthesis.rules p (Dominance.elect p (Cached.plans p).dedup)).Satisfiable := by
  let p := Cached.prepare (lockedOracle distinctIndex n n) (lockedDemands n n)
  let ps := Cached.plans p
  change ¬ (Synthesis.rules p (Dominance.elect p ps.dedup)).Satisfiable
  intro yes
  obtain ⟨out,found⟩ := (Synthesis.synthesize_exact p (Dominance.elect p ps.dedup)).mpr yes
  have entry := dominance_entry_is_undecided positiveN
  let ready := ps.all (fun q => ps.all (Reachable.together p.1 q))
  change (if ready then some (clauses ps)
    else (Synthesis.synthesize p (Dominance.elect p ps.dedup)).map clauses) = none at entry
  have failed : ready = false := actual_first_pass_fails positiveN
  simp [failed,found] at entry

theorem synthesis_fallback_rules_unsatisfiable {n : Nat} (positiveN : 0 < n) :
    let p := Cached.prepare (lockedOracle distinctIndex n n) (lockedDemands n n)
    ¬ (Synthesis.rules p (Cached.plans p).dedup).Satisfiable := by
  let p := Cached.prepare (lockedOracle distinctIndex n n) (lockedDemands n n)
  let ps := Cached.plans p
  change ¬ (Synthesis.rules p ps.dedup).Satisfiable
  intro yes
  obtain ⟨out,found⟩ := (Synthesis.synthesize_exact p ps.dedup).mpr yes
  have entry := synthesis_entry_is_undecided positiveN
  let ready := ps.all (fun q => ps.all (Reachable.together p.1 q))
  change (if ready then some (clauses ps) else (Synthesis.synthesize p ps.dedup).map clauses) = none at entry
  have failed : ready = false := actual_first_pass_fails positiveN
  simp [failed,found] at entry

theorem inspection_does_not_refute_pin {n : Nat} (positiveN : 0 < n) :
    Dominance.inspect (GuardImplicationTable.build (lockedBase distinctIndex n n))
      (lockedDemands n n) (positive 3) = false := by
  unfold Dominance.inspect
  exact congrArg (fun out : Option (CNF Nat) => out.elim false
    (fun extra => Cached.detectsConflict (GuardImplicationTable.build (lockedBase distinctIndex n n))
      ([positive 3] :: extra))) (dominance_entry_is_undecided positiveN)

theorem obstruction_has_satisfying_input {n : Nat} (positiveN : 0 < n) :
    (pinned (lockedBase distinctIndex n n) (positive 3) ++ lockedDemands n n).Satisfiable ∧
      Dominance.projectRows (lockedOracle distinctIndex n n) (lockedDemands n n) = none :=
  ⟨locked_instances_satisfiable distinctIndex n n,dominance_entry_is_undecided positiveN⟩


private def auxiliaryNames (m n : Nat) : List Nat :=
  ([4,5] ++ (List.range n).map tag) ++ (List.range (lockCount n)).map (lockName m n)

def plansWithoutCenter (n : Nat) : List Plan :=
  (List.range n).map rightPlan ++ (auxiliaryNames n n).map (auxiliaryPlan 0)

private theorem listed_auxiliary {m n b : Nat} (used : b ∈ auxiliaryNames m n) :
    blocker b ∈ lockedRows m n ∧ b ≠ 6 ∧ b ≠ 7 := by
  rcases List.mem_append.mp used with old | locks
  · rcases List.mem_append.mp old with globals | tags
    · rcases List.mem_pair.mp globals with rfl | rfl
      · exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp))),
          by decide,by decide⟩
      · exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp))),
          by decide,by decide⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp tags
      exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hj)),
        by unfold tag; omega,by unfold tag; omega⟩
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp locks
    exact ⟨List.mem_append_right _ (List.mem_map_of_mem hk),by unfold lockName cutoff; omega,
      by unfold lockName cutoff; omega⟩

private theorem no_center_targets (n : Nat) :
    (plansWithoutCenter n).map target = (lockedRows n n).tail := by
  simp [plansWithoutCenter,auxiliaryNames,lockedRows,taggedRows,longRows,targetRows,auxiliaryPlan,
    rightPlan,target,List.map_map,Function.comp_def,List.append_assoc]

private theorem output_positive_in_remaining {n : Nat} {p : Plan} (used : p ∈ plansWithoutCenter n)
    {a : Move} (move : a ∈ [p.2.1,p.2.2]) :
    ∃ x, a.2 = positive x := by
  rcases List.mem_append.mp used with peers | auxiliary
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp peers
    rcases List.mem_pair.mp move with rfl | rfl
    · exact ⟨peerBadOutput j,rfl⟩
    · exact ⟨rightGood j,rfl⟩
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp auxiliary
    rcases List.mem_pair.mp move with rfl | rfl <;> exact ⟨6,rfl⟩

private theorem aux_on_left {n b : Nat} {r : Plan} (used : r ∈ plansWithoutCenter n) :
    Reachable.together (lockedOracle distinctIndex n n) (auxiliaryPlan 0 b) r = true := by
  apply (Reachable.together_exact ..).mpr
  apply Or.inr
  intro a ha z hz _
  obtain ⟨v,name⟩ := output_positive_in_remaining used hz
  rw [name]
  rcases List.mem_pair.mp ha with rfl | rfl <;> exact paddingWorks distinctIndex n n v

private theorem aux_on_right {n b : Nat} {q : Plan} (used : q ∈ plansWithoutCenter n) :
    Reachable.together (lockedOracle distinctIndex n n) q (auxiliaryPlan 0 b) = true := by
  apply (Reachable.together_exact ..).mpr
  apply Or.inr
  intro a ha z hz _
  obtain ⟨v,name⟩ := output_positive_in_remaining used ha
  rw [name]
  rcases List.mem_pair.mp hz with rfl | rfl <;> exact paddingWorksRight distinctIndex n n v

/-- Removing the center restores a compatible family for every other prepared
target, including the auxiliary targets. -/
theorem omitting_center_suffices {n : Nat} (positiveN : 0 < n) :
    let qs := plansWithoutCenter n
    qs.map target = (lockedRows n n).tail ∧
    (∀ q ∈ qs, Valid (preparedLocked distinctIndex n n) q) ∧
    (∀ q ∈ qs, ∀ r ∈ qs, Reachable.together (lockedOracle distinctIndex n n) q r = true) := by
  change (plansWithoutCenter n).map target = _ ∧
    (∀ q ∈ plansWithoutCenter n, Valid (preparedLocked distinctIndex n n) q) ∧ _
  refine ⟨no_center_targets n,?_,?_⟩
  · intro q used
    rcases List.mem_append.mp used with peer | auxiliary
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp peer
      exact right_locked_valid distinctIndex (List.mem_range.mp hj)
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp auxiliary
      obtain ⟨row,h6,h7⟩ := listed_auxiliary hb
      exact auxiliary_plan_valid distinctIndex positiveN row h6 h7
  · intro q hq r hr
    rcases List.mem_append.mp hq with qPeer | qAux
    · rcases List.mem_append.mp hr with rPeer | rAux
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp qPeer
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp rPeer
        exact peers_still_combine distinctIndex (List.mem_range.mp hj) (List.mem_range.mp hk)
      · obtain ⟨b,_,rfl⟩ := List.mem_map.mp rAux
        exact aux_on_right hq
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp qAux
      exact aux_on_left hr

private theorem auxiliary_name_differs_from_peer {m n b j : Nat} (used : b ∈ auxiliaryNames m n)
    (peer : j < n) : b ≠ peerDrop j := by
  rcases List.mem_append.mp used with tags | locks
  · rcases List.mem_append.mp tags with globals | indexed
    · rcases List.mem_pair.mp globals with rfl | rfl <;> unfold peerDrop <;> omega
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp indexed
      unfold tag peerDrop
      omega
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp locks
    unfold lockName cutoff peerDrop
    omega

private theorem target_identifies_remaining_plan {n : Nat} {q r : Plan}
    (hq : q ∈ plansWithoutCenter n) (hr : r ∈ plansWithoutCenter n)
    (equal : target q = target r) : q = r := by
  have first := congrArg (fun row => (row.headD (positive 0)).1) equal
  rcases List.mem_append.mp hq with p1 | a1 <;> rcases List.mem_append.mp hr with p2 | a2
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp p1
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp p2
    change peerDrop j = peerDrop k at first
    simp only [peerDrop] at first
    exact congrArg rightPlan (by omega)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp p1
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp a2
    change peerDrop j = b at first
    exact (auxiliary_name_differs_from_peer hb (List.mem_range.mp hj) first.symm).elim
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp a1
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp p2
    change b = peerDrop j at first
    exact (auxiliary_name_differs_from_peer hb (List.mem_range.mp hj) first).elim
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp a1
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp a2
    change b = c at first
    exact congrArg (auxiliaryPlan 0) first

theorem omission_yields_sound_binary_projection {n : Nat} (positiveN : 0 < n) {a : Nat → Bool}
    (body : (lockedBase distinctIndex n n).eval a = true) (onPin : (positive 3).eval a = true)
    (demands : (lockedDemands n n).eval a = true) :
    (lockedBase distinctIndex n n ++ [positive 3] :: clauses (plansWithoutCenter n)).Satisfiable ∧
      Binary ([positive 3] :: clauses (plansWithoutCenter n)) := by
  have family := omitting_center_suffices positiveN
  exact Synthesis.projection_from_valid (thinFrame distinctIndex n n) (positive 3) body onPin demands
    (plansWithoutCenter n) family.2.1
    (fun _ _ hq hr => target_identifies_remaining_plan hq hr)
    (List.all_eq_true.mpr fun q hq => List.all_eq_true.mpr fun r hr => family.2.2 q hq r hr)

private theorem prepare_ignores_singleton (o : PinOracle) (ms : CNF Nat) (l : Lit) :
    Cached.prepare o ([l] :: ms) = Cached.prepare o ms := by
  have trimOnly : Cached.trim o [l] = [l] ∨ Cached.trim o [l] = [] := by
    cases h : pinCompatible o l l <;> simp [Cached.trim,h]
  rcases trimOnly with eq | eq <;> simp [Cached.prepare,eq]

/-- An explicit singleton makes the pin eligible for the actual report
traversal while retaining the very same prepared repair problem. -/
theorem reports_traversal_encounters_obstruction {n : Nat} (positiveN : 0 < n) :
    let ms := [positive 3] :: lockedDemands n n
    positive 3 ∈ ms.flatten.dedup ∧
    Dominance.projectRows (lockedOracle distinctIndex n n) ms = none ∧
    positive 3 ∉ Dominance.reports (GuardImplicationTable.build (lockedBase distinctIndex n n)) ms := by
  let ms := [positive 3] :: lockedDemands n n
  have same : Dominance.projectRows (lockedOracle distinctIndex n n) ms =
      Dominance.projectRows (lockedOracle distinctIndex n n) (lockedDemands n n) := by
    unfold Dominance.projectRows
    rw [show Cached.prepare (lockedOracle distinctIndex n n) ms =
      Cached.prepare (lockedOracle distinctIndex n n) (lockedDemands n n) from
        prepare_ignores_singleton _ _ _]
  have blocked := same.trans (dominance_entry_is_undecided positiveN)
  have asked : positive 3 ∈ ms.flatten.dedup := by simp [ms]
  refine ⟨asked,blocked,?_⟩
  intro returned
  have yes := (List.mem_filter.mp returned).2
  change (Dominance.projectRows (lockedOracle distinctIndex n n) ms).elim false _ = true at yes
  simp [blocked] at yes

#print axioms valid_row_is_proposed
#print axioms proposals_have_exact_targets
#print axioms dominance_success_has_family
#print axioms auxiliary_plan_valid
#print axioms every_locked_row_has_a_plan
#print axioms actual_proposal_targets
#print axioms actual_proposal_count
#print axioms a_compatible_family_omits_a_designated_target
#print axioms actual_first_pass_fails
#print axioms dominance_entry_is_undecided
#print axioms synthesis_entry_is_undecided
#print axioms dominance_fallback_rules_unsatisfiable
#print axioms synthesis_fallback_rules_unsatisfiable
#print axioms inspection_does_not_refute_pin
#print axioms obstruction_has_satisfying_input
#print axioms omitting_center_suffices
#print axioms omission_yields_sound_binary_projection
#print axioms reports_traversal_encounters_obstruction

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.PeerMatrix.Forced.Tagged.Deletion.Entry
