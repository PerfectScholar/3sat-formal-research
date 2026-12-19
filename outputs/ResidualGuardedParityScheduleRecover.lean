import ResidualGuardedParityScheduleExact
import ResidualGuardedParityDelayedNative

/-! Backtrack an optimal interleaving and certify the memory bound at every cut. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid

open Delayed (Event pending)

private def event (p : Program) (b : Bool) (i : Nat) : Event :=
  (b,p.getD i (0,false,false,false))

inductive Route (p q : Program) (allowed : Mask) : Nat → Nat → List Event → Prop
  | start (ok : allowed 0 0 = true) : Route p q allowed 0 0 []
  | left {i j : Nat} {s : List Event}
      (prev : Route p q allowed i j s) (ok : allowed (i+1) j = true) :
      Route p q allowed (i+1) j (s++[event p false i])
  | right {i j : Nat} {s : List Event}
      (prev : Route p q allowed i j s) (ok : allowed i (j+1) = true) :
      Route p q allowed i (j+1) (s++[event q true j])

def recover (p q : Program) (allowed : Mask) : Nat → Nat → List Event
  | 0,0 => []
  | i+1,0 => recover p q allowed i 0 ++ [event p false i]
  | 0,j+1 => recover p q allowed 0 j ++ [event q true j]
  | i+1,j+1 =>
    if atCell allowed q.length i (j+1) then
      recover p q allowed i (j+1) ++ [event p false i]
    else
      recover p q allowed (i+1) j ++ [event q true j]
termination_by i j => i+j

private theorem ends {allowed : Mask} {i j : Nat} (h : Path allowed i j) : allowed i j = true := by
  cases h <;> assumption

theorem recover_route (p q : Program) (allowed : Mask) {i j : Nat}
    (fits : j ≤ q.length) (path : Path allowed i j) :
    Route p q allowed i j (recover p q allowed i j) := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero =>
      simpa only [recover] using Route.start (p := p) (q := q) (ends path)
    | succ j ih =>
      have prior : Path allowed 0 j := by cases path; assumption
      simpa only [recover] using Route.right (ih (by omega) prior) (ends path)
  | succ i above =>
    induction j with
    | zero =>
      have prior : Path allowed i 0 := by cases path; assumption
      simpa only [recover] using Route.left (above fits prior) (ends path)
    | succ j prev =>
      rw [recover]
      by_cases use : atCell allowed q.length i (j+1) = true
      · exact (ite_eq_left use).symm ▸ Route.left
          (above fits ((cell_exact _ _ _ _ fits).mp use)) (ends path)
      · have prior : Path allowed (i+1) j := by
          cases path with
          | left h _ => exact (use ((cell_exact _ _ _ _ fits).mpr h)).elim
          | right h _ => exact h
        exact (ite_eq_right use).symm ▸ Route.right (prev (by omega) prior) (ends path)

theorem route_sides {p q : Program} {allowed : Mask} {i j : Nat} {s : List Event}
    (path : Route p q allowed i j s) (leftBound : i ≤ p.length) (rightBound : j ≤ q.length) :
    Delayed.side s false = p.take i ∧ Delayed.side s true = q.take j := by
  induction path with
  | start => exact ⟨rfl,rfl⟩
  | @left i j s prev ok ih =>
    have lt : i < p.length := by omega
    obtain ⟨l,r⟩ := ih (by omega) rightBound
    constructor
    · rw [side_append,l,List.take_succ_eq_append_getElem lt]
      change p.take i ++ [p.getD i (0,false,false,false)] = p.take i ++ [p[i]]
      rw [List.getD_eq_getElem _ _ lt]
    · rw [side_append,r]
      simp [Delayed.side,event]
  | @right i j s prev ok ih =>
    have lt : j < q.length := by omega
    obtain ⟨l,r⟩ := ih leftBound (by omega)
    constructor
    · rw [side_append,l]
      simp [Delayed.side,event]
    · rw [side_append,r,List.take_succ_eq_append_getElem lt]
      change q.take j ++ [q.getD j (0,false,false,false)] = q.take j ++ [q[j]]
      rw [List.getD_eq_getElem _ _ lt]

private theorem route_counts {p q : Program} {allowed : Mask} {i j : Nat} {s : List Event}
    (path : Route p q allowed i j s) :
    (Delayed.side s false).length = i ∧ (Delayed.side s true).length = j := by
  induction path with
  | start => exact ⟨rfl,rfl⟩
  | left _ _ ih => simp [Delayed.side,event] at ih ⊢; omega
  | right _ _ ih => simp [Delayed.side,event] at ih ⊢; omega

private theorem route_prefix {p q : Program} {allowed : Mask} {i j : Nat} {s : List Event}
    (path : Route p q allowed i j s) (n : Nat) (fit : n ≤ s.length) :
    allowed (Delayed.side (s.take n) false).length (Delayed.side (s.take n) true).length = true := by
  induction path with
  | start ok =>
    have eq : n=0 := by simpa using fit
    simpa [eq,Delayed.side] using ok
  | @left i j s prev ok ih =>
    by_cases small : n ≤ s.length
    · simpa only [List.take_append_of_le_length small] using ih small
    · have last : n = (s++[event p false i]).length := by simp at fit ⊢; omega
      rw [last,List.take_length]
      have counts := route_counts (Route.left prev ok)
      rw [counts.1,counts.2,ok]
  | @right i j s prev ok ih =>
    by_cases small : n ≤ s.length
    · simpa only [List.take_append_of_le_length small] using ih small
    · have last : n = (s++[event q true j]).length := by simp at fit ⊢; omega
      rw [last,List.take_length]
      have counts := route_counts (Route.right prev ok)
      rw [counts.1,counts.2,ok]

def best (p q : Program) : Option (Nat × List Event) :=
  (optimum (order p) (order q)).map fun k =>
    (k,recover p q (fun i j => decide (gap (order p) (order q) i j ≤ k)) p.length q.length)

theorem best_total (p q : Program) : (best p q).isSome = true := by
  simpa only [best,Option.isSome_map] using optimum_total (order p) (order q)

theorem best_exact {p q : Program} {k : Nat} {s : List Event} (result : best p q = some (k,s))
    (readsLeft : (order p).Nodup) (readsRight : (order q).Nodup) :
    Delayed.side s false = p ∧ Delayed.side s true = q ∧
      (∀ pre post, pre++post = s → (pending pre post).length ≤ k) ∧
      (∀ j < k, ¬Path (fun a b => decide (gap (order p) (order q) a b ≤ j)) p.length q.length) := by
  unfold best at result
  cases o : optimum (order p) (order q) with
  | none => simp [o] at result
  | some k' =>
    rw [o,Option.map_some] at result
    have equal := Option.some.inj result
    have first : k' = k := congrArg Prod.fst equal
    subst k'
    have recovered := congrArg Prod.snd equal
    let allowed := fun i j => decide (gap (order p) (order q) i j ≤ k)
    have course := (optimum_exact o).1
    have path : Path allowed p.length q.length := by simpa [allowed,order] using course
    have route := recover_route p q allowed (Nat.le_refl _) path
    change recover p q allowed p.length q.length = s at recovered
    rw [recovered] at route
    obtain ⟨l,r⟩ := route_sides route (Nat.le_refl _) (Nat.le_refl _)
    rw [List.take_length] at l r
    refine ⟨l,r,?_,?_⟩
    · intro pre post same
      have size : pre.length ≤ s.length := by rw [← same,List.length_append]; omega
      have width := route_prefix route pre.length size
      have cut : s.take pre.length = pre := by rw [← same,List.take_append_length]
      rw [cut] at width
      have left : (order (Delayed.side (pre++post) false)).Nodup := by rwa [same,l]
      have right : (order (Delayed.side (pre++post) true)).Nodup := by rwa [same,r]
      rw [pending_count pre post left right,same,l,r]
      simpa [allowed,order] using of_decide_eq_true width
    · simpa [order] using (optimum_exact o).2

theorem path_of_schedule {p q : Program} {k : Nat} (s : List Event)
    (left : Delayed.side s false = p) (right : Delayed.side s true = q)
    (readsLeft : (order p).Nodup) (readsRight : (order q).Nodup)
    (bounded : ∀ pre post, pre++post = s → (pending pre post).length ≤ k) :
    Path (fun i j => decide (gap (order p) (order q) i j ≤ k)) p.length q.length := by
  let allowed := fun i j => decide (gap (order p) (order q) i j ≤ k)
  have fits (pre : List Event) (h : pre <+: s) :
      allowed (Delayed.side pre false).length (Delayed.side pre true).length = true := by
    obtain ⟨post,same⟩ := h
    have uniqueL : (order (Delayed.side (pre++post) false)).Nodup := by rwa [same,left]
    have uniqueR : (order (Delayed.side (pre++post) true)).Nodup := by rwa [same,right]
    have count := pending_count pre post uniqueL uniqueR
    rw [same,left,right] at count
    have budget := bounded pre post same
    rw [count] at budget
    exact decide_eq_true (by simpa [order] using budget)
  have prefixPath (pre : List Event) (h : pre <+: s) :
      Path allowed (Delayed.side pre false).length (Delayed.side pre true).length := by
    induction pre using List.reverseRecOn with
    | nil => exact Path.start (fits [] h)
    | append_singleton rest ev ih =>
      have prior := ih ((List.prefix_append ..).trans h)
      have next := fits (rest++[ev]) h
      rcases ev with ⟨b,c⟩
      cases b
      · simpa [Delayed.side] using Path.left prior (by simpa [Delayed.side] using next)
      · simpa [Delayed.side] using Path.right prior (by simpa [Delayed.side] using next)
  simpa only [left,right] using prefixPath s ⟨[],List.append_nil _⟩

theorem best_minimal {p q : Program} {k : Nat} {s : List Event} (result : best p q = some (k,s))
    (readsLeft : (order p).Nodup) (readsRight : (order q).Nodup)
    {z : Nat} (s' : List Event) (left : Delayed.side s' false = p) (right : Delayed.side s' true = q)
    (bounded : ∀ pre post, pre++post = s' → (pending pre post).length ≤ z) :
    k ≤ z := by
  by_contra! small
  exact (best_exact result readsLeft readsRight).2.2.2 z small
    (path_of_schedule s' left right readsLeft readsRight bounded)

theorem best_then_check {p q : Program} {k cap : Nat} {s : List Event}
    (result : best p q = some (k,s)) (room : k ≤ cap)
    (readsLeft : (order p).Nodup) (readsRight : (order q).Nodup) :
    ∃ answer, Delayed.checkSchedule cap s = some answer ∧
      (answer = true ↔ ∃ a, evaluate p a = true ∧ evaluate q a = true) := by
  obtain ⟨left,right,counts,_⟩ := best_exact result readsLeft readsRight
  refine ⟨Delayed.solve s,Delayed.checkSchedule_exact cap s (fun pre post eq => (counts pre post eq).trans room),?_⟩
  rw [Delayed.solve_exact,left,right]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid.recover_route
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid.best_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid.best_minimal
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid.best_then_check
