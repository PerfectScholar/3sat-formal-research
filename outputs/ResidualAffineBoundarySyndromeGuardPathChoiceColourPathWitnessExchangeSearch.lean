import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchange

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4700

abbrev Edge := Pick × Option Nat
abbrev Edges := List Edge

def outgoing (q : Query) (old : Picks) (p : Pick) : Edges :=
  let e := equationAt q p
  if free q.1 (rowsAt q old) e then [(p,none)]
  else (old.zipIdx.filter fun slot => free q.1 (rowsAt q (old.eraseIdx slot.2)) e).map
    (fun slot => (p,some slot.1.1))

def edges (q : Query) (old : Picks) (r : Nat) : Edges :=
  (choices q r ++ old.flatMap (fun p => choices q p.1)).flatMap (outgoing q old)

def mark (seen : Edges) (r : Nat) : Option Edge :=
  seen.find? (fun e => e.1.1 == r)

def known (seen : Edges) (r : Nat) : Bool := (mark seen r).isSome

def reachesMarked (seen : Edges) (e : Edge) : Bool :=
  e.2.elim true (known seen)

/-- A row's first marks point only to rows marked in earlier rounds, or to the sink.
    Once marked, the same edges remain its marks. -/
def extend (pool seen : Edges) : Edges :=
  pool.filter fun e => seen.contains e || (!known seen e.1.1 && reachesMarked seen e)

def close (pool : Edges) : Edges :=
  (extend pool)^[pool.length] []

abbrev Walk := Option Nat × Picks

def step (seen : Edges) (st : Walk) : Walk :=
  match st.1.bind (mark seen) with
  | none => st
  | some e => (e.2,e.1 :: st.2)

def follow (pool : Edges) (r : Nat) : Walk :=
  (step (close pool))^[pool.length] (some r,[])

def replaceAlong (q : Query) (old : Picks) (r : Nat) : Option Picks :=
  let finish := follow (edges q old r) r
  if finish.1.isNone then
    let changed := finish.2.map Prod.fst
    some (finish.2 ++ old.filter (fun p => !(changed.contains p.1)))
  else none

def augment (q : Query) (old : Picks) (r : Nat) : Option Picks :=
  (replaceAlong q old r).filter (fun ps =>
    ps.length ≤ q.2.length && (ps.all fun p => (catalog q).contains p) &&
      independent q.1 (rowsAt q ps))

def tick (q : Query) (st : Option Picks) (r : Nat) : Option Picks :=
  st.bind (fun old => augment q old r)

def build (q : Query) : Option Picks :=
  (List.range q.2.length).foldl (tick q) (some [])

def certificate (q : Query) : Bool :=
  XORSAT.solve q.1 && ((build q).map (verified q)).getD false

def attempt (q : Query) : Option Bool :=
  if certificate q then some true else Witness.attempt q

private theorem slot_source {q : Query} {old : Picks} {p : Pick} {e : Edge}
    (used : e ∈ outgoing q old p) : e.1 = p := by
  dsimp only [outgoing] at used
  split at used
  · rcases List.mem_singleton.mp used with rfl
    rfl
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
    rfl

theorem edge_catalog {q : Query} {old : Picks} {r : Nat} {e : Edge}
    (used : e ∈ edges q old r) : e.1 ∈ catalog q := by
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp used
  rw [slot_source he]
  rcases List.mem_append.mp hp with first | prev
  · exact choices_catalog first
  · obtain ⟨_,_,alternative⟩ := List.mem_flatMap.mp prev
    exact choices_catalog alternative

theorem extend_sublist (pool seen : Edges) : (extend pool seen).Sublist pool :=
  List.filter_sublist

theorem mark_mem {seen : Edges} {r : Nat} {e : Edge} (hit : mark seen r = some e) : e ∈ seen :=
  List.mem_of_find?_eq_some hit

theorem mark_source {seen : Edges} {r : Nat} {e : Edge} (hit : mark seen r = some e) : e.1.1 = r := by
  exact beq_iff_eq.mp (List.find?_some (p := fun z : Edge => z.1.1 == r) hit)

theorem step_shape (seen : Edges) (st : Walk) :
    step seen st = st ∨ ∃ e ∈ seen, step seen st = (e.2,e.1 :: st.2) := by
  cases hr : st.1 with
  | none => exact .inl (by simp [step,hr])
  | some r =>
    cases hit : mark seen r with
    | none => exact .inl (by simp [step,hr,hit])
    | some e => exact .inr ⟨e,mark_mem hit,by simp [step,hr,hit]⟩

theorem augment_limits {q : Query} {old : Picks} {r : Nat} {out : Picks}
    (hit : augment q old r = some out) :
    out.length ≤ q.2.length ∧ (∀ p ∈ out,p ∈ catalog q) ∧ independent q.1 (rowsAt q out) = true := by
  unfold augment at hit
  have passes := (Option.filter_eq_some_iff.mp hit).2
  simpa only [Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,and_assoc] using passes

theorem certificate_sound {q : Query} (hit : certificate q = true) : Satisfiable q := by
  obtain ⟨ambient,cert⟩ := Bool.and_eq_true_iff.mp hit
  cases got : build q with
  | none => simp [got] at cert
  | some ps => exact verified_exact ((XORSAT.solve_eq_true_iff _).mp ambient) (by simpa [got] using cert)

theorem attempt_retains {q : Query} {b : Bool} (old : Witness.attempt q = some b) :
    attempt q = some b := by
  cases yes : certificate q
  · simpa [attempt,yes] using old
  · have verdict := (Witness.attempt_exact old).mpr (certificate_sound yes)
    simp [attempt,yes,verdict]

theorem attempt_exact {q : Query} {b : Bool} (hit : attempt q = some b) :
    b = true ↔ Satisfiable q := by
  unfold attempt at hit
  split at hit
  · rename_i cert
    obtain rfl := Option.some.inj hit
    exact iff_of_true rfl (certificate_sound cert)
  · exact Witness.attempt_exact hit


theorem known_iff (seen : Edges) (r : Nat) :
    known seen r = true ↔ ∃ e ∈ seen,e.1.1 = r := by
  constructor
  · intro yes
    cases hit : mark seen r with
    | none => simp [known,hit] at yes
    | some e => exact ⟨e,mark_mem hit,mark_source hit⟩
  · rintro ⟨e,used,source⟩
    cases hit : mark seen r with
    | none =>
      have check := (List.find?_eq_none.mp hit) e used
      simp [source] at check
    | some z => simp [known,hit]

theorem extend_exact (pool seen : Edges) (r : Nat) (inside : seen.Sublist pool) :
    known (extend pool seen) r = true ↔ known seen r = true ∨
      ∃ e ∈ pool,e.1.1 = r ∧ reachesMarked seen e = true := by
  rw [known_iff]
  constructor
  · rintro ⟨e,via,source⟩
    obtain ⟨used,accept⟩ := List.mem_filter.mp via
    rcases Bool.or_eq_true_iff.mp accept with held | new
    · exact .inl ((known_iff ..).mpr ⟨e,List.contains_iff_mem.mp held,source⟩)
    · exact .inr ⟨e,used,source,(Bool.and_eq_true_iff.mp new).2⟩
  · intro next
    rcases next with held | ⟨e,used,source,ready⟩
    · obtain ⟨e,prior,source⟩ := (known_iff ..).mp held
      exact ⟨e,List.mem_filter.mpr ⟨inside.subset prior,
        Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr prior))⟩,source⟩
    · cases was : known seen r
      · exact ⟨e,List.mem_filter.mpr ⟨used,by simp [source,was,ready]⟩,source⟩
      · obtain ⟨z,prior,origin⟩ := (known_iff ..).mp was
        exact ⟨z,List.mem_filter.mpr ⟨inside.subset prior,
          Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr prior))⟩,origin⟩

def CanReach (pool : Edges) : Nat → Nat → Prop
  | 0, _ => False
  | n+1, r => CanReach pool n r ∨ ∃ e ∈ pool,e.1.1 = r ∧
      e.2.elim True (CanReach pool n)

theorem mark_layers_exact (pool : Edges) (n r : Nat) :
    known ((extend pool)^[n] []) r = true ↔ CanReach pool n r := by
  induction n generalizing r with
  | zero => simp [known,mark,CanReach]
  | succ n ih =>
    rw [Function.iterate_succ_apply',extend_exact,CanReach,ih]
    · apply or_congr Iff.rfl
      apply exists_congr
      intro e
      apply and_congr Iff.rfl
      apply and_congr Iff.rfl
      cases dest : e.2
      · simp [reachesMarked,dest]
      · simpa [reachesMarked,dest] using ih _
    · cases n with
      | zero => simp
      | succ n => rw [Function.iterate_succ_apply']; exact extend_sublist _ _

theorem close_exact (pool : Edges) (r : Nat) :
    known (close pool) r = true ↔ CanReach pool pool.length r :=
  mark_layers_exact pool pool.length r


theorem first_mark_target {pool seen : Edges} {r : Nat} {e : Edge}
    (new : known seen r = false) (hit : mark (extend pool seen) r = some e) :
    e ∈ pool ∧ e.1.1 = r ∧ reachesMarked seen e = true := by
  have src := mark_source hit
  obtain ⟨inPool,test⟩ := List.mem_filter.mp (mark_mem hit)
  rcases Bool.or_eq_true_iff.mp test with prior | eligible
  · have h := (known_iff ..).mpr ⟨e,List.contains_iff_mem.mp prior,src⟩
    rw [new] at h
    contradiction
  · exact ⟨inPool,src,(Bool.and_eq_true_iff.mp eligible).2⟩

theorem keep_mark {pool seen : Edges} {r : Nat}
    (shape : ∃ test : Edge → Bool, seen = pool.filter test)
    (had : known seen r = true) : mark (extend pool seen) r = mark seen r := by
  obtain ⟨p,eq⟩ := shape
  conv_rhs => rw [eq]
  simp only [mark,extend,List.find?_filter]
  apply List.find?_congr
  intro e h
  cases src : e.1.1 == r
  · simp
  · have source := beq_iff_eq.mp src
    rw [eq] at had
    simp [source,had,eq,h]


theorem extend_retains {pool seen : Edges} (inside : seen.Sublist pool) :
    seen.Sublist (extend pool seen) := by
  let accept := fun e : Edge => seen.contains e || (!known seen e.1.1 && reachesMarked seen e)
  have retains : seen.filter accept = seen := by
    apply List.filter_eq_self.mpr
    intro e used
    simp only [accept,List.contains_iff_mem.mpr used,Bool.true_or]
  change seen.Sublist (pool.filter accept)
  simpa only [retains] using inside.filter accept

private theorem iterate_fixed_of_room (pool seen : Edges) (n : Nat)
    (inside : seen.Sublist pool) (enough : pool.length ≤ seen.length + n) :
    extend pool ((extend pool)^[n] seen) = (extend pool)^[n] seen := by
  induction n generalizing seen with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at *
    exact ((extend_retains inside).eq_of_length_le
      ((extend_sublist pool seen).length_le.trans (by simpa using enough))).symm
  | succ n ih =>
    by_cases idle : extend pool seen = seen
    · rw [Function.iterate_fixed idle, idle]
    · have bigger : seen.length < (extend pool seen).length := by
        have sub := extend_retains inside
        exact lt_of_le_of_ne sub.length_le (fun eq => idle (sub.eq_of_length eq).symm)
      rw [Function.iterate_succ_apply]
      exact ih _ (extend_sublist ..) (by omega)

theorem close_fixed (pool : Edges) : extend pool (close pool) = close pool :=
  iterate_fixed_of_room pool [] pool.length (List.nil_sublist _) (by simp)

theorem close_all_routes (pool : Edges) (r : Nat) :
    known (close pool) r = true ↔ ∃ n, CanReach pool n r := by
  constructor
  · intro yes
    exact ⟨pool.length,(close_exact pool r).mp yes⟩
  · rintro ⟨n,path⟩
    have enough (k : Nat) : CanReach pool (n+k) r := by
      induction k with
      | zero => exact path
      | succ k ih => exact .inl ih
    have yes := (mark_layers_exact pool (n+pool.length) r).mpr (enough pool.length)
    rwa [Function.iterate_add_apply,← close,Function.iterate_fixed (close_fixed pool)] at yes

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
