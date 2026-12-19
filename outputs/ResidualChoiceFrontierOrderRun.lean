import ResidualChoiceFrontierOrder

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Order

inductive Trace : State → State → Prop
  | same (s : State) : Trace s s
  | push {s q : State} {t : Table} : t ∈ s.2 → Width 1 (move s t) →
      Trace (move s t) q → Trace s q

theorem Trace.trans {s p q : State} (first : Trace s p) (second : Trace p q) : Trace s q := by
  induction first with
  | same => exact second
  | push used fit _ ih => exact .push used fit (ih second)

theorem Trace.perm {s q : State} (trace : Trace s q) : (q.1 ++ q.2).Perm (s.1 ++ s.2) := by
  induction trace with
  | same => exact .refl _
  | @push s q t used fit after ih =>
    have next : ((move s t).1 ++ (move s t).2).Perm (s.1 ++ s.2) := by
      change (t::(s.1 ++ s.2.erase t)).Perm (s.1 ++ s.2)
      exact (List.perm_middle (a := t) (l₁ := s.1) (l₂ := s.2.erase t)).symm.trans
        ((List.perm_cons_erase used).symm.append_left _)
    exact ih.trans next

theorem Trace.remaining {s q : State} (trace : Trace s q) : q.2.Sublist s.2 := by
  induction trace with
  | same => exact List.Sublist.refl _
  | push _ _ _ ih => exact ih.trans List.erase_sublist

private theorem Trace.project {s q : State} (trace : Trace s q) {order : Network} (perm : order.Perm s.2) :
    ∃ short : Network, short.Sublist order ∧ short.Perm q.2 := by
  induction trace generalizing order with
  | same => exact ⟨order,List.Sublist.refl _,perm⟩
  | @push s q t used fit after ih =>
    obtain ⟨short,sub,same⟩ := ih (perm.erase t)
    exact ⟨short,sub.trans (List.erase_sublist (a := t)),same⟩

theorem Trace.closed_preserves {s q : State} (trace : Trace s q) (closed : idle q = true)
    (possible : Feasible 1 s) : Feasible 1 q := by
  obtain ⟨order,perm,valid⟩ := possible
  obtain ⟨short,sub,same⟩ := trace.project perm
  refine ⟨short,same,narrow_sublist valid sub ?_⟩
  intro v future past
  have atEnd : v ∈ names q.2 := by
    obtain ⟨t,used,seen⟩ := mem_names.mp future
    exact mem_names.mpr ⟨t,same.mem_iff.mp used,seen⟩
  have h := mem_live.mpr ⟨past,atEnd⟩
  have empty : live q.1 q.2 = [] := List.isEmpty_iff.mp closed
  exact (List.not_mem_nil (empty ▸ h)).elim

private theorem Trace.replay {s q : State} (trace : Trace s q) (ended : q.2 = []) :
    ∃ order, q.1 = order.reverse ++ s.1 ∧ order.Perm s.2 ∧ Narrow 1 s.1 order := by
  induction trace with
  | same =>
    exact ⟨[],rfl,ended.symm ▸ List.Perm.refl [],.nil _⟩
  | @push s q t used fit after ih =>
    obtain ⟨tail,shape,represent,valid⟩ := ih ended
    have tailFits : Width 1 (t::s.1,tail) := by
      have sub : live (t::s.1) tail ⊆ live (move s t).1 (move s t).2 := by
        intro v hv
        obtain ⟨t',used',seen⟩ := mem_names.mp (mem_live.mp hv).2
        exact mem_live.mpr ⟨(mem_live.mp hv).1,mem_names.mpr ⟨t',represent.mem_iff.mp used',seen⟩⟩
      exact ((show (live (t::s.1) tail).Nodup from (List.nodup_dedup _).filter _).length_le_of_subset sub).trans fit
    exact ⟨t::tail,by simpa [List.reverse_cons,List.append_assoc,move] using shape,
      (represent.cons t).trans (List.perm_cons_erase used).symm,.cons tailFits valid⟩

def guarded (s : State) (t : Table) : Option State :=
  let next := move s t
  if fits next then some next else none

private theorem guarded_hit {s q : State} {t : Table} (found : guarded s t = some q) :
    q = move s t ∧ Width 1 q := by
  change (if fits (move s t) then some (move s t) else none) = some q at found
  split at found
  · have same := (Option.some.inj found).symm
    exact ⟨same,same.symm ▸ of_decide_eq_true (by assumption : fits (move s t) = true)⟩
  · contradiction

def inner (current : Option State) : Option State :=
  current.bind fun s => if idle s then some s else (choose s).bind (guarded s)

theorem inner_sound {s q : State} (found : inner (some s) = some q) :
    Trace s q ∧ (idle s = true ∧ q = s ∨ q.2.length < s.2.length) := by
  by_cases rest : idle s = true
  · have same : s = q := by simpa [inner,rest] using found
    subst q
    exact ⟨.same _,Or.inl ⟨rest,rfl⟩⟩
  · have picked : (choose s).bind (guarded s) = some q := by simpa [inner,rest] using found
    obtain ⟨t,choice,checked⟩ := Option.bind_eq_some_iff.mp picked
    obtain ⟨rfl,fit⟩ := guarded_hit checked
    have used : t ∈ s.2 := by
      cases h : s.2.find? (passive s) with
      | none =>
        have hit : s.2.find? (fun u => fits (move s u)) = some t := by simpa [choose,h] using choice
        exact List.mem_of_find?_eq_some hit
      | some a =>
        have same : a = t := by simpa [choose,h] using choice
        exact same ▸ List.mem_of_find?_eq_some h
    have length := List.length_erase_of_mem used
    have pos : 0 < s.2.length := List.length_pos_of_mem used
    exact ⟨.push used fit (.same _),Or.inr (by change (s.2.erase t).length < s.2.length; omega)⟩

def chase (s : State) : Option State := ((inner^[s.2.length]) (some s)).filter idle

private theorem repeated_trace (step : Option State → Option State) (stops : step none = none)
    (correct : ∀ {s q}, step (some s) = some q → Trace s q)
    {n : Nat} {s q : State} (found : (step^[n]) (some s) = some q) : Trace s q := by
  induction n generalizing q with
  | zero => cases found; exact .same _
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at found
    cases h : (step^[n]) (some s) with
    | none => rw [h,stops] at found; contradiction
    | some p =>
      rw [h] at found
      exact (ih h).trans (correct found)

theorem chase_sound {s q : State} (found : chase s = some q) : Trace s q ∧ idle q = true := by
  have ⟨hit,closed⟩ := Option.filter_eq_some_iff.mp found
  exact ⟨repeated_trace inner rfl (fun h => (inner_sound h).1) hit,closed⟩

theorem chase_complete {s : State} (fit : Width 1 s) (possible : Feasible 1 s) :
    ∃ q, chase s = some q := by
  have settles (n : Nat) (s : State) (enough : s.2.length ≤ n)
      (fit : Width 1 s) (possible : Feasible 1 s) :
      ∃ q, (inner^[n]) (some s) = some q ∧ idle q = true := by
    induction n generalizing s with
    | zero =>
      have nil : s.2 = [] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨s,rfl,by simp [idle,live,nil,names]⟩
    | succ n ih =>
      by_cases rest : idle s = true
      · exact ⟨s,Function.iterate_fixed (by simp [inner,rest]) _,rest⟩
      · obtain ⟨t,found,used,next,valid⟩ := choose_preserves (Bool.eq_false_of_not_eq_true rest) fit possible
        have once : inner (some s) = some (move s t) := by simp [inner,rest,found,guarded,next]
        have smaller : (move s t).2.length ≤ n := by
          change (s.2.erase t).length ≤ n
          rw [List.length_erase_of_mem used]
          omega
        obtain ⟨q,hit,closed⟩ := ih (move s t) smaller (of_decide_eq_true next) valid
        exact ⟨q,by rw [Function.iterate_succ_apply,once,hit],closed⟩
  obtain ⟨q,hit,closed⟩ := settles s.2.length s le_rfl fit possible
  exact ⟨q,Option.filter_eq_some_iff.mpr ⟨hit,closed⟩⟩

def seed (s : State) (t : Table) : Option State := (guarded s t).bind chase

def launch (s : State) : Option State := s.2.findSome? (seed s)

theorem launch_sound {s q : State} (found : launch s = some q) :
    Trace s q ∧ idle q = true ∧ q.2.length < s.2.length := by
  obtain ⟨t,used,hit⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨p,checked,run⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨rfl,fit⟩ := guarded_hit checked
  have ⟨trace,closed⟩ := chase_sound run
  have le := trace.remaining.length_le
  change q.2.length ≤ (s.2.erase t).length at le
  have len := List.length_erase_of_mem used
  have pos := List.length_pos_of_mem used
  exact ⟨.push used fit trace,closed,by omega⟩

theorem launch_complete {s : State} (nonempty : s.2 ≠ []) (possible : Feasible 1 s) :
    ∃ q, launch s = some q := by
  obtain ⟨order,perm,valid⟩ := possible
  cases order with
  | nil => exact (nonempty perm.nil_eq.symm).elim
  | cons t ts =>
    obtain ⟨used,fit,onward⟩ := start_move perm valid
    obtain ⟨p,found⟩ := chase_complete fit onward
    have yes : fits (move s t) = true := decide_eq_true fit
    have hit : seed s t = some p := by simp [seed,guarded,yes,found]
    cases h : launch s with
    | some q => exact ⟨q,rfl⟩
    | none =>
      have failed := List.findSome?_eq_none_iff.mp h t used
      rw [hit] at failed
      contradiction

def outer (current : Option State) : Option State :=
  current.bind fun s => if s.2.isEmpty then some s else launch s

theorem outer_sound {s q : State} (found : outer (some s) = some q) : Trace s q := by
  by_cases done : s.2 = []
  · have same : s = q := by simpa [outer,done] using found
    exact same ▸ Trace.same s
  · exact (launch_sound (by simpa [outer,done] using found)).1

def schedule (ts : Network) : Option Network :=
  (((outer^[ts.length]) (some ([],ts))).filter (fun s => s.2.isEmpty)).map (fun s => s.1.reverse)

theorem schedule_sound {ts order : Network} (found : schedule ts = some order) :
    order.Perm ts ∧ Narrow 1 [] order := by
  obtain ⟨q,stopped,rfl⟩ := Option.map_eq_some_iff.mp found
  have ⟨hit,closed⟩ := Option.filter_eq_some_iff.mp stopped
  have done : q.2 = [] := List.isEmpty_iff.mp closed
  have trace := repeated_trace outer rfl outer_sound hit
  obtain ⟨emitted,shape,perm,valid⟩ := trace.replay done
  have same : q.1 = emitted.reverse := by simpa using shape
  simpa [same] using And.intro perm valid

theorem schedule_complete {ts : Network} (possible : Feasible 1 ([],ts)) :
    ∃ order, schedule ts = some order := by
  have settles (n : Nat) (s : State) (enough : s.2.length ≤ n) (possible : Feasible 1 s) :
      ∃ q, (outer^[n]) (some s) = some q ∧ q.2 = [] := by
    induction n generalizing s with
    | zero => exact ⟨s,rfl,List.length_eq_zero_iff.mp (by omega)⟩
    | succ n ih =>
      by_cases closed : s.2 = []
      · exact ⟨s,Function.iterate_fixed (by simp [outer,closed]) _,closed⟩
      · obtain ⟨p,hit⟩ := launch_complete closed possible
        obtain ⟨trace,idle,less⟩ := launch_sound hit
        have next : outer (some s) = some p := by simpa [outer,closed] using hit
        obtain ⟨q,found,done⟩ := ih p (by omega) (trace.closed_preserves idle possible)
        exact ⟨q,by rw [Function.iterate_succ_apply,next,found],done⟩
  obtain ⟨q,found,done⟩ := settles ts.length ([],ts) le_rfl possible
  refine ⟨q.1.reverse,Option.map_eq_some_iff.mpr ⟨q,?_ ,rfl⟩⟩
  exact Option.filter_eq_some_iff.mpr ⟨found,List.isEmpty_iff.mpr done⟩

theorem schedule_iff (ts : Network) :
    (∃ order, schedule ts = some order) ↔ Feasible 1 ([],ts) :=
  ⟨fun ⟨o,h⟩ => ⟨o,schedule_sound h⟩,schedule_complete⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Order
