import ResidualSignedChoiceHallCoverageAnchorDoubleNative

/-! A successful phase-learning round consumes an original wide row. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases

open Cslib.Logic.PL

set_option maxHeartbeats 1650000

def wideRows (f : CNF Nat) : CNF Nat := f.filter (fun r => decide (2 < r.length))

def wideCount (f : CNF Nat) : Nat := (wideRows f).length

theorem wide_count_le (f : CNF Nat) : wideCount f ≤ f.length := List.length_filter_le ..

theorem seeds_count_wide (f : CNF Nat) : (seeds f).length ≤ 3 * wideCount f := by
  have same : f.flatMap rowSeeds = (wideRows f).flatMap rowSeeds := by
    induction f with
    | nil => rfl
    | cons r tail ih =>
      by_cases wide : 2 < r.length
      · simp only [wideRows,List.filter_cons,decide_eq_true wide,ite_true,List.flatMap_cons] at ih ⊢
        exact congrArg (rowSeeds r ++ ·) ih
      · have omitted : rowSeeds r = [] := by
          rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩ <;> simp [rowSeeds] at wide ⊢
        simpa [wideRows,wide,omitted] using ih
  have converted : seeds f = seeds (wideRows f) := by rw [seeds,seeds,same]
  rw [converted]
  exact seeds_count_le _

theorem learned_count_wide (f : CNF Nat) : (learned f).length ≤ 3 * wideCount f := by
  rw [learned,List.length_map]
  exact (List.length_filter_le ..).trans ((reports_count f).trans_le (seeds_count_wide f))

theorem wide_rows_reduce (f : CNF Nat) :
    wideRows (reduce f) = (wideRows f).filter (fun r => !covered (learned f) r) := by
  have none : wideRows (learned f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    simp [learned_binary used]
  change (reduce f).filter _ = _
  rw [reduce,merge,List.filter_append]
  change wideRows (learned f) ++ _ = _
  rw [none]
  simp only [List.nil_append,wideRows,List.filter_filter,Bool.and_comm]

theorem wide_count_nonincrease (f : CNF Nat) : wideCount (reduce f) ≤ wideCount f := by
  rw [wideCount,wide_rows_reduce]
  exact List.length_filter_le ..

theorem wide_count_strict {f : CNF Nat} (progress : learned f ≠ []) :
    wideCount (reduce f) < wideCount f := by
  obtain ⟨l,proved⟩ := List.exists_mem_of_ne_nil _ progress
  obtain ⟨r,used,wide,subset⟩ := learned_origin proved
  have removed := covered_iff.mpr ⟨l,proved,subset⟩
  have marked : r ∈ wideRows f := List.mem_filter.mpr ⟨used,by simp [wide]⟩
  have sub : (wideRows (reduce f)).Sublist (wideRows f) := by
    rw [wide_rows_reduce]
    exact List.filter_sublist
  apply lt_of_le_of_ne sub.length_le
  intro len
  have same := sub.eq_of_length len
  rw [← same,wide_rows_reduce] at marked
  have retained := (List.mem_filter.mp marked).2
  simp [removed] at retained

theorem reduce_count (f : CNF Nat) : (reduce f).length ≤ f.length + 3 * wideCount f := by
  rw [reduce,merge,List.length_append,Nat.add_comm f.length]
  exact Nat.add_le_add (learned_count_wide f) (List.length_filter_le ..)

private theorem reduce_row_origin {f : CNF Nat} {r : Clause Nat} (used : r ∈ reduce f) :
    r ∈ f ∨ (r.length = 2 ∧ ∃ orig ∈ f,r ⊆ orig) := by
  rcases List.mem_append.mp used with learnedNow | retained
  · obtain ⟨orig,source,_,subset⟩ := learned_origin learnedNow
    exact Or.inr ⟨learned_binary learnedNow,orig,source,subset⟩
  · exact Or.inl (List.mem_filter.mp retained).1

theorem iteration_row_origin (f : CNF Nat) (n : Nat) {r : Clause Nat} (used : r ∈ reduce^[n] f) :
    (r ∈ f ∨ r.length = 2) ∧ r ⊆ f.flatten := by
  induction n generalizing r with
  | zero =>
    have here : r ∈ f := used
    exact ⟨Or.inl here,fun l inR => List.mem_flatten.mpr ⟨r,here,inR⟩⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at used
    rcases reduce_row_origin used with original | ⟨small,orig,prior,subset⟩
    · exact ih original
    · exact ⟨Or.inr small,fun _ hit => (ih prior).2 (subset hit)⟩

theorem iteration_wide_count (f : CNF Nat) (n : Nat) :
    wideCount (reduce^[n] f) ≤ wideCount f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (wide_count_nonincrease _).trans ih

theorem iteration_count (f : CNF Nat) (n : Nat) :
    (reduce^[n] f).length ≤ f.length + n * (3 * wideCount f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    have active := Nat.mul_le_mul_left 3 (iteration_wide_count f n)
    exact (reduce_count _).trans ((Nat.add_le_add ih active).trans_eq (Nat.add_assoc ..))

private theorem stable_iterations {f : CNF Nat} (none : learned f = []) (n : Nat) : reduce^[n] f = f := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,reduce_of_no_learning none]

theorem iteration_closed {f : CNF Nat} {fuel : Nat} (enough : wideCount f ≤ fuel) :
    learned (reduce^[fuel] f) = [] := by
  induction fuel generalizing f with
  | zero =>
    by_contra active
    have dec := wide_count_strict (show learned f ≠ [] from active)
    omega
  | succ k ih =>
    by_cases settled : learned f = []
    · rw [stable_iterations settled]
      exact settled
    · rw [Function.iterate_succ_apply]
      have dec := wide_count_strict settled
      exact ih (by omega)

abbrev State := CNF Nat × Bool

def update (p : CNF Nat × CNF Nat) : State :=
  if p.2.isEmpty then (p.1,true) else (merge p,false)

def advance (s : State) : State := if s.2 then s else update (s.1,learned s.1)

def stabilize (f : CNF Nat) : CNF Nat := (advance^[wideCount f] (f,false)).1

theorem advance_spec (s : State) (valid : s.2 = true → learned s.1 = []) :
    (advance s).1 = reduce s.1 ∧ ((advance s).2 = true → learned (advance s).1 = []) := by
  by_cases done : s.2 = true
  · simp only [advance,ite_eq_left done]
    exact ⟨(reduce_of_no_learning (valid done)).symm,valid⟩
  · by_cases stopped : (learned s.1).isEmpty = true
    · have empty := List.isEmpty_iff.mp stopped
      simp only [advance,ite_eq_right done,update,ite_eq_left stopped]
      exact ⟨(reduce_of_no_learning empty).symm,fun _ => empty⟩
    · simp only [advance,ite_eq_right done,update,ite_eq_right stopped,reduce,Bool.false_eq_true,false_implies,
        and_true]

theorem operational_iteration (f : CNF Nat) (n : Nat) :
    let s := advance^[n] (f,false)
    s.1 = reduce^[n] f ∧ (s.2 = true → learned s.1 = []) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    obtain ⟨same,closed⟩ := advance_spec _ ih.2
    exact ⟨same.trans (congrArg reduce ih.1),closed⟩

theorem stabilize_closed (f : CNF Nat) : learned (stabilize f) = [] := by
  change learned ((advance^[wideCount f] (f,false)).1) = []
  rw [(operational_iteration f _).1]
  exact iteration_closed le_rfl

theorem stabilize_of_first_closed {f : CNF Nat} (closed : learned (reduce f) = []) :
    stabilize f = reduce f := by
  change (advance^[wideCount f] (f,false)).1 = _
  rw [(operational_iteration f _).1]
  cases count : wideCount f with
  | zero =>
    have size := learned_count_wide f
    rw [count,Nat.mul_zero,Nat.le_zero] at size
    exact (reduce_of_no_learning (List.length_eq_zero_iff.mp size)).symm
  | succ k =>
    rw [Function.iterate_succ_apply,stable_iterations closed]

theorem stabilize_eval (f : CNF Nat) (a : Nat → Bool) : (stabilize f).eval a = f.eval a := by
  have sound (n : Nat) : (reduce^[n] f).eval a = f.eval a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',reduce_eval,ih]
  change (advance^[wideCount f] (f,false)).1.eval a = f.eval a
  rw [(operational_iteration f _).1]
  exact sound _

theorem stabilize_sat (f : CNF Nat) : (stabilize f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (fun a => by rw [stabilize_eval])

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases
