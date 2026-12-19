import ResidualAffineObservationRankSharedStack

/-! Bounds on the whole work tape, including suspended phase menus and rank-zero replies. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Stack

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open AffineClauseVolume (Query)
open ClosedComponentSqueeze (assignments assignments_count)

set_option maxHeartbeats 2700000
set_option maxRecDepth 15500

abbrev encVerdict := encOption encBool
abbrev encMenus := encList (encList encQuery)
abbrev encTask := encSum (encPair encUnary encQuery) encMenus
abbrev encState := encPair (encList encTask) (encList encVerdict)

def controlBudget (k bits : Nat) : Nat := 2 * fullCallBudget k bits

def taskBudget (k bits : Nat) : Nat :=
  (2*bits + bitBudget bits + 2) + (2^k * (2*((bits+1)*(2*bitBudget bits+1))+1)+1)

def tapeBudget (k bits : Nat) : Nat :=
  let steps := controlBudget k bits
  2 * ((1 + steps*(fanoutBudget k bits+1))*(2*taskBudget k bits+1)) + 1 + 7*steps

private theorem root_names_le (q : Query) : q.2.distinctVars.length ≤ (encQuery q).length := by
  rw [CNF.length_distinctVars]
  exact (q.2.numVars_le_length_vars.trans (SAT.length_vars_le q.2)).trans
    (length_le_encPair_right AffineRows.encSystem encCNF q)

private theorem menu_counts {k : Nat} {q : Query} {cut : List Nat} (fit : rank q.1 cut ≤ k) :
    (menus k q cut).length ≤ 2^k ∧
      ∀ ps ∈ menus k q cut, ps.length ≤ q.2.distinctVars.length+1 := by
  let raw := rawMenus k q cut
  constructor
  · change (raw.map _).length ≤ _
    rw [List.length_map]
    change ((assignments k (cutBasis q.1 cut)).map _).length ≤ _
    rw [List.length_map,assignments_count fit]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) fit
  · intro ps used
    obtain ⟨rs,hr,rfl⟩ := List.mem_map.mp used
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
    rw [List.length_map]
    exact piece_count (condition q (cutBasis q.1 cut) w)

theorem reached_menu_encoding_le {k : Nat} {root q : Query} {plan : Plan}
    (path : Reachable k root q) (hit : choose k q = some plan) :
    (encMenus plan.2).length ≤
      2^k * (2 * (((encQuery root).length+1)*(2*bitBudget (encQuery root).length+1)) + 1) := by
  let L := (encQuery root).length
  have certificate := choose_sound hit
  have counts := menu_counts (q := q) certificate.2.2.2.1
  rw [← certificate.1] at counts
  have names := ((CNF.nodup_distinctVars q.2).length_le_of_subset (reachable_cnf_scope path)).trans
    (root_names_le root)
  have each (ps : List Query) (used : ps ∈ plan.2) : (encList encQuery ps).length ≤ (L+1)*(2*bitBudget L+1) := by
    have querySize (p : Query) (seen : p ∈ ps) : (encQuery p).length ≤ bitBudget L :=
      reachable_bit_bound (Reachable.child path hit (List.mem_dedup.mpr (List.mem_flatten.mpr ⟨ps,used,seen⟩)))
    exact (length_encList_le encQuery ps querySize).trans
      (Nat.mul_le_mul_right _ ((counts.2 ps used).trans (Nat.add_le_add_right names 1)))
  exact (length_encList_le (encList encQuery) plan.2 each).trans (Nat.mul_le_mul_right _ counts.1)

def SafeTask (k : Nat) (root : Query) : Task → Prop
  | .inl (fuel,q) => Reachable k root q ∧ fuel ≤ observationRank root
  | .inr ms => ∃ q plan, Reachable k root q ∧ choose k q = some plan ∧ plan.2 = ms

structure SafeState (k : Nat) (root : Query) (i : Nat) (s : State) : Prop where
  tasks : ∀ t ∈ s.1, SafeTask k root t
  taskCount : s.1.length ≤ 1+i*(fanoutBudget k (encQuery root).length+1)
  replyCount : s.2.length ≤ i

def initial (q : Query) : State := ([.inl (observationRank q,q)],[])

theorem initial_safe (k : Nat) (q : Query) : SafeState k q 0 (initial q) := by
  refine ⟨?_,by simp [initial],by simp [initial]⟩
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨.initial,Nat.le_refl _⟩

theorem safe_task_encoding {k : Nat} {root : Query} {t : Task} (safe : SafeTask k root t) :
    (encTask t).length ≤ taskBudget k (encQuery root).length := by
  cases t with
  | inl p =>
    have query := reachable_bit_bound safe.1
    have fuel := safe.2.trans ((rank_le_vars root).trans (root_names_le root))
    simp only [encTask,encSum_inl,List.length_cons,length_encPair,encUnary_apply,List.length_replicate]
    simp only [encQuery,length_encPair] at query fuel
    unfold taskBudget
    omega
  | inr ms =>
    obtain ⟨q,plan,path,hit,rfl⟩ := safe
    have length := reached_menu_encoding_le path hit
    simp only [encTask,encSum_inr,List.length_cons,taskBudget]
    omega

private theorem small_reply (x : Option Bool) : (encVerdict x).length ≤ 3 := by
  cases x with
  | none => decide
  | some b => cases b <;> decide

theorem safe_state_encoding {k i : Nat} {root : Query} {s : State}
    (safe : SafeState k root i s) (time : i ≤ controlBudget k (encQuery root).length) :
    (encState s).length ≤ tapeBudget k (encQuery root).length := by
  let L := (encQuery root).length
  have tasks := length_encList_le encTask s.1 (fun t ht => safe_task_encoding (safe.tasks t ht))
  have shape := safe.taskCount.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ time) 1)
  have todo := tasks.trans (Nat.mul_le_mul_right _ shape)
  have done := (length_encList_le encVerdict s.2 (fun x _ => small_reply x)).trans
    (Nat.mul_le_mul_right _ (safe.replyCount.trans time))
  rw [encState,length_encPair]
  unfold tapeBudget
  change 2 * ((encList encTask) s.1).length + 1 + ((encList encVerdict) s.2).length ≤
    2 * ((1 + controlBudget k L * (fanoutBudget k L+1))*(2*taskBudget k L+1)) + 1 + 7*controlBudget k L
  have todo' : ((encList encTask) s.1).length ≤
    ((1 + controlBudget k L * (fanoutBudget k L+1))*(2*taskBudget k L+1)) := todo
  have done' : ((encList encVerdict) s.2).length ≤ controlBudget k L * (2*3+1) := done
  omega

theorem safe_tick {k cap i : Nat} {root : Query} {s : State} (safe : SafeState k root i s) :
    SafeState k root (i+1) (tick k cap s) := by
  obtain ⟨todo,done⟩ := s
  let C := fanoutBudget k (encQuery root).length + 1
  have oldTodo : todo.length ≤ 1+i*C := safe.taskCount
  have oldDone : done.length ≤ i := safe.replyCount
  have names := root_names_le root
  have replace {tail : List Task} (inside : tail.Sublist todo)
      {replies : List (Option Bool)} (short : replies.length ≤ done.length+1) :
      SafeState k root (i+1) (tail,replies) := by
    exact ⟨fun t ht => safe.tasks t (inside.subset ht),
      (inside.length_le.trans oldTodo).trans (Nat.add_le_add_left (Nat.mul_le_mul_right C (Nat.le_succ i)) 1),
      short.trans (Nat.add_le_add_right oldDone 1)⟩
  cases todo with
  | nil =>
    change SafeState k root (i+1) ([],done)
    exact ⟨(by simp),by simp,oldDone.step⟩
  | cons task rest =>
    have tailIn : rest ⊆ task::rest := fun _ h => List.mem_cons_of_mem _ h
    have parent := safe.tasks task List.mem_cons_self
    cases task with
    | inr ms =>
      change SafeState k root (i+1) (rest,_ :: done.drop (keys ms).length)
      exact replace (List.sublist_cons_self ..) (by simp only [List.length_cons]; exact Nat.add_le_add_right (List.drop_sublist (i := (keys ms).length) (l := done)).length_le 1)
    | inl p =>
      obtain ⟨fuel,q⟩ := p
      cases fuel with
      | zero =>
        change SafeState k root (i+1) (rest,Conditioned.solve k cap q :: done)
        exact replace (List.sublist_cons_self ..) (by simp)
      | succ fuel =>
        cases base : Conditioned.solve k cap q with
        | some b =>
          rw [tick,base]
          exact replace (List.sublist_cons_self ..) (by simp)
        | none =>
          cases selected : choose k q with
          | none =>
            rw [tick,base,selected]
            exact replace (List.sublist_cons_self ..) (by simp)
          | some plan =>
            rw [tick,base,selected]
            refine ⟨?_,?_,oldDone.step⟩
            · intro t ht
              rcases List.mem_append.mp ht with children | saved
              · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp children
                exact ⟨.child parent.1 selected hp,(Nat.le_succ fuel).trans parent.2⟩
              · rcases List.mem_cons.mp saved with rfl | other
                · exact ⟨q,plan,parent.1,selected,rfl⟩
                · exact safe.tasks t (tailIn other)
            · have fan := (reachable_fanout parent.1 selected).trans
                (Nat.mul_le_mul_left _ (Nat.add_le_add_right names 1))
              change (((keys plan.2).map (fun p => (Sum.inl (fuel,p) : Task))) ++ (Sum.inr plan.2::rest)).length ≤ 1+(i+1)*C
              simp only [List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul]
              change (keys plan.2).length ≤ fanoutBudget k (encQuery root).length at fan
              change rest.length + 1 ≤ 1+i*C at oldTodo
              dsimp only [C] at *
              omega

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Stack