import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierDominance

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut

open Merge (Edges)
open SignedSharing (Triple rowHolds)
open Cslib.Complexity

set_option maxHeartbeats 1500000

abbrev Frame := Query × (List Nat × Edges)
abbrev State := List Nat × Bool

def frame (q : Query) : Frame := (q,Ports.Closure.keys q,support q.1)

def adjacent (seen : List Nat) (v : Nat) (e : Link) : Bool :=
  (e.1 == v && seen.contains e.2) || (e.2 == v && seen.contains e.1)

def grow (f : Frame) (seen : List Nat) : List Nat :=
  f.2.1.filter fun v => seen.contains v || f.2.2.any (adjacent seen v)

theorem grow_sublist (f : Frame) (seen : List Nat) : (grow f seen).Sublist f.2.1 :=
  List.filter_sublist

theorem grow_keeps {f : Frame} {seen : List Nat} (within : seen ⊆ f.2.1) :
    seen ⊆ grow f seen := by
  intro v used
  refine List.mem_filter.mpr ⟨within used,?_⟩
  rw [Bool.or_eq_true]
  exact .inl (List.contains_iff_mem.mpr used)

theorem grow_follows {f : Frame} {seen : List Nat} {x y : Nat}
    (prior : x ∈ seen) (named : y ∈ f.2.1) (link : (x,y) ∈ f.2.2 ∨ (y,x) ∈ f.2.2) :
    y ∈ grow f seen := by
  apply List.mem_filter.mpr
  refine ⟨named,?_⟩
  rw [Bool.or_eq_true]
  refine .inr (List.any_eq_true.mpr ?_)
  rcases link with a | b
  · exact ⟨(x,y),a,by simp [adjacent,prior]⟩
  · exact ⟨(y,x),b,by simp [adjacent,prior]⟩

def rowCheck (seen : List Nat) (r : Triple) : Bool :=
  (seen.contains r.1 == seen.contains r.2.1) ||
    (seen.contains r.1 == seen.contains r.2.2)

theorem rowCheck_exact (seen : List Nat) (r : Triple) :
    rowCheck seen r = true ↔ rowHolds r seen.contains := by
  simp only [rowCheck,Bool.or_eq_true,beq_iff_eq,rowHolds]

def passes (q : Query) (seen : List Nat) : Bool :=
  seen.contains q.2.1 && (!seen.contains q.2.2 && q.1.all (rowCheck seen))

theorem passes_sound {q : Query} {seen : List Nat} (hit : passes q seen = true) : Pinned q := by
  rw [passes,Bool.and_eq_true,Bool.and_eq_true] at hit
  obtain ⟨high,low,allRows⟩ := hit
  exact ⟨seen.contains,fun r hr => (rowCheck_exact seen r).mp (List.all_eq_true.mp allRows r hr),
    high,by cases eq : seen.contains q.2.2 <;> simp_all⟩

def initial (f : Frame) : State := ([f.1.2.1],false)

def tick (f : Frame) (s : State) : State :=
  (grow f s.1,s.2 || passes f.1 s.1)

def ball (q : Query) (i : Nat) : List Nat :=
  (grow (frame q))^[i] [q.2.1]

def run (q : Query) (rounds : Nat) : State :=
  (tick (frame q))^[rounds] (initial (frame q))

theorem run_ball (q : Query) (n : Nat) : (run q n).1 = ball q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ball,Function.iterate_succ_apply',Function.iterate_succ_apply']
    change grow (frame q) (run q n).1 = grow (frame q) (ball q n)
    rw [ih]

theorem run_exact (q : Query) (n : Nat) :
    (run q n).2 = true ↔ ∃ i < n,passes q (ball q i) = true := by
  induction n with
  | zero => simp [run,initial]
  | succ n ih =>
    rw [run,Function.iterate_succ_apply']
    change ((run q n).2 || passes q (run q n).1) = true ↔ _
    rw [Bool.or_eq_true,run_ball,ih]
    exact ⟨fun h => h.elim (fun ⟨i,hi,h⟩ => ⟨i,by omega,h⟩) (fun h => ⟨n,by omega,h⟩),
      fun ⟨i,hi,h⟩ => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim
        (fun eq => .inr (eq ▸ h)) (fun earlier => .inl ⟨i,earlier,h⟩)⟩

def finds (q : Query) : Bool := (run q ((frame q).2.1.length+1)).2

theorem finds_exact (q : Query) :
    finds q = true ↔ ∃ i ≤ (frame q).2.1.length,passes q (ball q i) = true := by
  simpa only [finds,Nat.lt_succ_iff] using run_exact q ((frame q).2.1.length+1)

theorem finds_sound {q : Query} (hit : finds q = true) : Pinned q := by
  obtain ⟨_,_,passed⟩ := (finds_exact q).mp hit
  exact passes_sound passed

def solve (cap : Nat) (q : Query) : Option Bool :=
  if finds q then some true else Dominance.solve cap q

theorem solve_sound {cap : Nat} {q : Query} {answer : Bool}
    (hit : solve cap q = some answer) : answer = true ↔ Pinned q := by
  by_cases found : finds q = true
  · have eq : true = answer := by simpa [solve,found] using hit
    rw [← eq]
    exact ⟨fun _ => finds_sound found,fun _ => rfl⟩
  · exact Dominance.solve_sound (by simpa [solve,found] using hit)

theorem retains {cap : Nat} {q : Query} {answer : Bool}
    (old : Dominance.solve cap q = some answer) : solve cap q = some answer := by
  by_cases found : finds q = true
  · simp [solve,found,(Dominance.solve_sound old).mpr (finds_sound found)]
  · simpa [solve,found] using old

private theorem ball_next (q : Query) (i : Nat) : ball q (i+1) = grow (frame q) (ball q i) := by
  rw [ball,Function.iterate_succ_apply']
  rfl

theorem ball_scoped (q : Query) (i : Nat) : ball q i ⊆ (frame q).2.1 := by
  cases i with
  | zero =>
    intro v used
    change v ∈ [q.2.1] at used
    have eq := List.mem_singleton.mp used
    subst v
    simp [frame,Ports.Closure.keys]
  | succ i => rw [ball_next]; exact (grow_sublist ..).subset

theorem ball_nested (q : Query) {i j : Nat} (ordered : i ≤ j) : ball q i ⊆ ball q j := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero ordered]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ordered with same | before
    · rw [same]
    · rw [ball_next]
      exact fun _ used => grow_keeps (ball_scoped q j) (ih (Nat.le_of_lt_succ before) used)

theorem edge_crosses_once {q : Query} {x y i j : Nat}
    (edges : (x,y) ∈ (frame q).2.2 ∨ (y,x) ∈ (frame q).2.2)
    (xs : x ∈ (frame q).2.1) (ys : y ∈ (frame q).2.1) (earlier : i < j)
    (cross : (ball q i).contains x ≠ (ball q i).contains y) :
    (ball q j).contains x = (ball q j).contains y := by
  have enters {a b : Nat} (seen : a ∈ ball q i) (other : b ∈ (frame q).2.1)
      (link : (a,b) ∈ (frame q).2.2 ∨ (b,a) ∈ (frame q).2.2) : b ∈ ball q j := by
    apply ball_nested q (Nat.succ_le_of_lt earlier)
    rw [ball_next]
    exact grow_follows seen other link
  have atLeast : x ∈ ball q i ∨ y ∈ ball q i := by
    by_contra absent
    push Not at absent
    exact cross (by simp [absent.1,absent.2])
  obtain ⟨xj,yj⟩ : x ∈ ball q j ∧ y ∈ ball q j := atLeast.elim
    (fun h => ⟨ball_nested q earlier.le h,enters h ys edges⟩)
    (fun h => ⟨enters h xs edges.symm,ball_nested q earlier.le h⟩)
  simp [xj,yj]

private theorem row_names {q : Query} {r : Triple} (listed : r ∈ q.1) :
    r.1 ∈ (frame q).2.1 ∧ r.2.1 ∈ (frame q).2.1 := by
  have atName (v : Nat) (atRow : v ∈ Pivot.rowNames r) : v ∈ (frame q).2.1 := by
    suffices v ∈ Pivot.names q.1 by simp [frame,Ports.Closure.keys,this]
    exact List.mem_flatMap.mpr ⟨r,listed,atRow⟩
  exact ⟨atName _ (by simp [Pivot.rowNames]),atName _ (by simp [Pivot.rowNames])⟩

theorem row_blocks_once {q : Query} {r : Triple} (listed : r ∈ q.1) {i j : Nat}
    (earlier : i < j) (blocked : rowCheck (ball q i) r = false) :
    rowCheck (ball q j) r = true := by
  have crossed : (ball q i).contains r.1 ≠ (ball q i).contains r.2.1 := by
    intro same
    exact Bool.noConfusion (blocked.symm.trans ((rowCheck_exact ..).mpr (.inl same)))
  have diff : r.1 ≠ r.2.1 := fun eq => crossed (congrArg _ eq)
  have live : edge r.1 r.2.1 ∈ (frame q).2.2 := by
    change edge r.1 r.2.1 ∈ support q.1
    have nonloop : (edge r.1 r.2.1).1 ≠ (edge r.1 r.2.1).2 := by
      unfold edge
      rcases Nat.le_total r.1 r.2.1 with left | right
      · simpa [min_eq_left left,max_eq_right left] using diff
      · simpa [min_eq_right right,max_eq_left right] using diff.symm
    exact List.mem_dedup.mpr (List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨r,listed,by simp [rowEdges]⟩,bne_iff_ne.mpr nonloop⟩)
  have edges : (r.1,r.2.1) ∈ (frame q).2.2 ∨ (r.2.1,r.1) ∈ (frame q).2.2 := by
    rcases Nat.le_total r.1 r.2.1 with left | right
    · exact .inl (by simpa [edge,min_eq_left left,max_eq_right left] using live)
    · exact .inr (by simpa [edge,min_eq_right right,max_eq_left right] using live)
  obtain ⟨xs,ys⟩ := row_names listed
  have same := edge_crosses_once edges xs ys earlier crossed
  exact (rowCheck_exact ..).mpr (.inl same)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut
