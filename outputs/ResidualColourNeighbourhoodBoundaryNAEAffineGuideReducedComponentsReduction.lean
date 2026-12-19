import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.PhaseJoin.AffineRows.PivotReduction

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 18500
set_option maxHeartbeats 8000000

abbrev Pivot := Nat × Eqn
abbrev State := List Pivot × Equations

def equations (s : State) : Equations := s.1.map Prod.snd ++ s.2

def step (ns : List Nat) (s : State) (v : Nat) : State :=
  match s.2.find? (fun e => e.vars.contains v) with
  | none => s
  | some p => ((v,p) :: s.1.map (fun q => (q.1,clear ns v p q.2)), AffineRows.step ns v s.2)

def reduce (rows : Equations) : State :=
  let ns := XORSAT.labels rows
  ns.foldl (step ns) ([],normalize ns rows)

structure Valid (ns : List Nat) (s : State) : Prop where
  chosen : ∀ p ∈ s.1, p.2.vars.Sublist ns
  pending : AffineRows.Board ns s.2
  own : ∀ p ∈ s.1, p.1 ∈ p.2.vars
  unique : (s.1.map Prod.fst).Nodup
  separate : ∀ p ∈ s.1, ∀ q ∈ s.1, p.1 ≠ q.1 → p.1 ∉ q.2.vars
  cleared : ∀ p ∈ s.1, ∀ e ∈ s.2, p.1 ∉ e.vars

theorem valid_init (ns : List Nat) (rows : Equations) : Valid ns ([],normalize ns rows) :=
  ⟨by simp,normalize_board ns rows,by simp,List.nodup_nil,by simp,by simp⟩

theorem pivot_count {ns : List Nat} {s : State} (ok : Valid ns s) : s.1.length ≤ ns.length := by
  have bound := ok.unique.length_le_of_subset (l₂ := ns) (by
    intro v used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    exact (ok.chosen p hp).subset (ok.own p hp))
  simpa only [List.length_map] using bound

theorem pending_count (ns : List Nat) (s : State) (v : Nat) : (step ns s v).2.length ≤ s.2.length := by
  unfold step
  split
  · exact le_rfl
  · exact step_length _ _ _

private theorem clear_scope {ns : List Nat} {v : Nat} {p e : Eqn} (ok : e.vars.Sublist ns) :
    (clear ns v p e).vars.Sublist ns := by
  unfold clear
  split
  · exact List.filter_sublist
  · exact ok

private theorem clear_keep {ns : List Nat} {v w : Nat} {p e : Eqn}
    (nd : ns.Nodup) (hp : p.vars.Sublist ns) (he : e.vars.Sublist ns) (absent : w ∉ p.vars) :
    w ∈ (clear ns v p e).vars ↔ w ∈ e.vars := by
  unfold clear
  split
  · rw [show (plus ns e p).vars = ns.filter (fun x => XORSAT.coefficient e.vars x + XORSAT.coefficient p.vars x) from rfl,
      List.mem_filter,coefficient_mem _ (he.nodup nd),coefficient_mem _ (hp.nodup nd)]
    have none : p.vars.contains w = false := Bool.eq_false_iff.mpr (fun yes => absent (List.contains_iff_mem.mp yes))
    rw [none,← Bool.zero_eq_false,add_zero,List.contains_iff_mem]
    exact and_iff_right_of_imp (fun present => he.subset present)
  · rfl

theorem step_valid {ns : List Nat} {s : State} (nd : ns.Nodup) (ok : Valid ns s) (v : Nat) :
    Valid ns (step ns s v) := by
  cases found : s.2.find? (fun e => e.vars.contains v) with
  | none => simpa only [step,found] using ok
  | some p =>
    have src := List.mem_of_find?_eq_some found
    have atP := ok.pending p src
    have hit : p.vars.contains v = true := List.find?_some (p := fun e : Eqn => e.vars.contains v) found
    have own := List.contains_iff_mem.mp hit
    let cleaned (q : Pivot) : Pivot := (q.1,clear ns v p q.2)
    have changed : step ns s v = ((v,p) :: s.1.map cleaned,AffineRows.step ns v s.2) := by
      simp only [step,found]; rfl
    have keep (q : Pivot) (hq : q ∈ s.1) (w : Nat) (outside : w ∉ p.vars) :
        w ∈ (cleaned q).2.vars ↔ w ∈ q.2.vars := clear_keep nd atP (ok.chosen q hq) outside
    have fresh (q : Pivot) (hq : q ∈ s.1) : v ≠ q.1 := fun same => ok.cleared q hq p src (same ▸ own)
    rw [changed]
    refine ⟨?_,step_board v ok.pending,?_,?_,?_,?_⟩
    · intro q used
      rcases List.mem_cons.mp used with rfl | older
      · exact atP
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp older
        exact clear_scope (ok.chosen r hr)
    · intro q used
      rcases List.mem_cons.mp used with rfl | older
      · exact own
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp older
        exact (keep r hr r.1 (ok.cleared r hr p src)).mpr (ok.own r hr)
    · change (v :: (s.1.map cleaned).map Prod.fst).Nodup
      have keys : (s.1.map cleaned).map Prod.fst = s.1.map Prod.fst := List.map_map ..
      rw [keys]
      exact List.nodup_cons.mpr ⟨fun seen => by
        obtain ⟨q,hq,eq⟩ := List.mem_map.mp seen
        exact fresh q hq eq.symm,ok.unique⟩
    · intro a ha b hb different
      rcases List.mem_cons.mp ha with rfl | olderA
      · rcases List.mem_cons.mp hb with rfl | olderB
        · exact (different rfl).elim
        · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp olderB
          exact clear_free (atP.nodup nd) ((ok.chosen q hq).nodup nd) hit
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp olderA
        rcases List.mem_cons.mp hb with rfl | olderB
        · exact ok.cleared q hq p src
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp olderB
          exact fun seen => ok.separate q hq r hr different ((keep r hr q.1 (ok.cleared q hq p src)).mp seen)
    · intro q used e pending
      rcases List.mem_cons.mp used with rfl | older
      · exact step_omits nd ok.pending v e pending
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp older
        exact step_preserves_absence nd ok.pending (ok.cleared r hr) v e pending

theorem step_exact {ns : List Nat} {s : State} (nd : ns.Nodup) (ok : Valid ns s) (v : Nat)
    (a : Nat → Bool) : (equations (step ns s v)).Holds a ↔ (equations s).Holds a := by
  cases found : s.2.find? (fun e => e.vars.contains v) with
  | none => simp only [step,found]
  | some p =>
    have src := List.mem_of_find?_eq_some found
    have pick : AffineRows.step ns v s.2 = trim (s.2.map (clear ns v p)) := by
      simp only [AffineRows.step,found,Option.elim_some]
    have live (pin : p.Holds a) : (AffineRows.step ns v s.2).Holds a ↔ s.2.Holds a := by
      rw [pick,trim_eval]
      simp only [AffineSystem.Holds,List.forall_mem_map]
      exact forall_congr' fun e => forall_congr' fun he =>
        clear_eval nd (ok.pending p src).subset (ok.pending e he).subset pin
    have active (pin : p.Holds a) :
        (∀ q ∈ s.1,(clear ns v p q.2).Holds a) ↔ ∀ q ∈ s.1,q.2.Holds a :=
      forall_congr' fun q => forall_congr' fun hq =>
        clear_eval nd (ok.pending p src).subset (ok.chosen q hq).subset pin
    simp only [step,found,equations,List.map_cons,List.map_map,Function.comp_def,
      AffineSystem.Holds,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map]
    constructor
    · rintro ⟨⟨pin,basis⟩,rest⟩
      exact ⟨(active pin).mp basis,(live pin).mp rest⟩
    · rintro ⟨basis,rest⟩
      have pin := rest p src
      exact ⟨⟨pin,(active pin).mpr basis⟩,(live pin).mpr rest⟩

private theorem step_pending_scope (ns : List Nat) (s : State) (v : Nat) :
    (step ns s v).2 = AffineRows.step ns v s.2 := by
  cases found : s.2.find? (fun e => e.vars.contains v) <;>
    simp only [step,AffineRows.step,found,Option.elim_none,Option.elim_some]

theorem fold_valid {ns : List Nat} (todo : List Nat) {s : State} (nd : ns.Nodup) (ok : Valid ns s) :
    Valid ns (todo.foldl (step ns) s) := by
  induction todo generalizing s with
  | nil => exact ok
  | cons v vs ih => exact ih (step_valid nd ok v)

private theorem fold_exact {ns : List Nat} (todo : List Nat) {s : State} (nd : ns.Nodup)
    (ok : Valid ns s) (a : Nat → Bool) :
    (equations (todo.foldl (step ns) s)).Holds a ↔ (equations s).Holds a := by
  induction todo generalizing s with
  | nil => rfl
  | cons v vs ih => exact (ih (step_valid nd ok v)).trans (step_exact nd ok v a)

private theorem fold_pending_scope {ns : List Nat} (todo : List Nat) {s : State} (nd : ns.Nodup)
    (ok : Valid ns s) (remaining : ∀ e ∈ s.2, e.vars ⊆ todo) :
    ∀ e ∈ (todo.foldl (step ns) s).2,e.vars = [] := by
  induction todo generalizing s with
  | nil => exact fun e used => List.eq_nil_iff_forall_not_mem.mpr (fun x hx => List.not_mem_nil (remaining e used hx))
  | cons v vs ih =>
    apply ih (step_valid nd ok v)
    intro e used x hx
    rw [step_pending_scope] at used
    by_contra missing
    by_cases same : x = v
    · subst x
      exact step_omits nd ok.pending v e used hx
    · exact step_preserves_absence nd ok.pending
        (fun old ho atX => (List.mem_cons.mp (remaining old ho atX)).elim same missing) v e used hx

theorem reduce_valid (rows : Equations) : Valid (XORSAT.labels rows) (reduce rows) :=
  fold_valid _ (XORSAT.nodup_labels rows) (valid_init ..)

theorem reduce_exact (rows : Equations) (a : Nat → Bool) :
    (equations (reduce rows)).Holds a ↔ rows.Holds a :=
  (fold_exact _ (XORSAT.nodup_labels rows) (valid_init ..) a).trans (normalize_eval rows a)

theorem reduce_constants (rows : Equations) : ∀ e ∈ (reduce rows).2,e.vars = [] :=
  fold_pending_scope _ (XORSAT.nodup_labels rows) (valid_init ..)
    (fun e used => (normalize_board (XORSAT.labels rows) rows e used).subset)

#print axioms step_valid
#print axioms step_exact
#print axioms reduce_valid
#print axioms reduce_exact
#print axioms reduce_constants

end CanonicalResidual.PhaseJoin.AffineRows.PivotReduction
