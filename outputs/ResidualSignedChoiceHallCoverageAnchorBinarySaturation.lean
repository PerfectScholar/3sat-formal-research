import ResidualSignedChoiceHallCoverageAnchorDoubleSaturationNative
import ResidualSignedChoiceHallCoverageAnchorBinaryConflict

/-! Any sound capped batch supported on consumed ternary rows can run to closure. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation

open Cslib.Logic.PL

set_option maxHeartbeats 1850000

structure Correct (emit : CNF Nat → CNF Nat) : Prop where
  origin : ∀ f r, r ∈ emit f → r.length = 2 ∧ ∃ old ∈ f, old.length = 3 ∧ r ⊆ old
  count : ∀ f, (emit f).length ≤ 3 * wideCount f
  eval : ∀ f a, (merge (f,emit f)).eval a = f.eval a

theorem projectedCorrect : Correct BinaryConflict.upgradedLearned where
  origin f r used := by
    obtain ⟨s,scheduled,_,rfl⟩ := BinaryConflict.learned_has_certificate.mp used
    exact ⟨rfl,seed_origin scheduled⟩
  count f := by
    rw [BinaryConflict.upgradedLearned,List.length_map]
    exact (List.length_filter_le ..).trans (by
      simpa only [BinaryConflict.upgradedReports,List.length_map] using seeds_count_wide f)
  eval := BinaryConflict.reduce_eval

variable (emit : CNF Nat → CNF Nat)
variable (laws : Correct emit)

def reduce (f : CNF Nat) : CNF Nat := merge (f,emit f)

theorem reduce_of_no_learning {f : CNF Nat} (stopped : emit f = []) : reduce emit f = f := by
  rw [reduce,merge,stopped,List.nil_append]
  apply List.filter_eq_self.mpr
  intro r _
  rcases h : covered [] r with _ | _
  · rfl
  · obtain ⟨l,absent,_⟩ := covered_iff.mp h
    exact False.elim (List.not_mem_nil absent)

include laws in
theorem wide_rows_reduce (f : CNF Nat) :
    wideRows (reduce emit f) = (wideRows f).filter (fun r => !covered (emit f) r) := by
  have none : wideRows (emit f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    simp [(laws.origin f r used).1]
  change (reduce emit f).filter _ = _
  rw [reduce,merge,List.filter_append]
  change wideRows (emit f) ++ _ = _
  rw [none]
  simp only [List.nil_append,wideRows,List.filter_filter,Bool.and_comm]

include laws in
theorem wide_count_nonincrease (f : CNF Nat) : wideCount (reduce emit f) ≤ wideCount f := by
  rw [wideCount,wide_rows_reduce emit laws]
  exact List.length_filter_le ..

include laws in
theorem wide_count_strict {f : CNF Nat} (progress : emit f ≠ []) :
    wideCount (reduce emit f) < wideCount f := by
  obtain ⟨l,proved⟩ := List.exists_mem_of_ne_nil _ progress
  obtain ⟨r,used,wide,subset⟩ := (laws.origin f l proved).2
  have removed := covered_iff.mpr ⟨l,proved,subset⟩
  have marked : r ∈ wideRows f := List.mem_filter.mpr ⟨used,by simp [wide]⟩
  have sub : (wideRows (reduce emit f)).Sublist (wideRows f) := by
    rw [wide_rows_reduce emit laws]
    exact List.filter_sublist
  apply lt_of_le_of_ne sub.length_le
  intro len
  have same := sub.eq_of_length len
  rw [← same,wide_rows_reduce emit laws] at marked
  have retained := (List.mem_filter.mp marked).2
  simp [removed] at retained

include laws in
theorem reduce_count (f : CNF Nat) : (reduce emit f).length ≤ f.length + 3 * wideCount f := by
  rw [reduce,merge,List.length_append,Nat.add_comm f.length]
  exact Nat.add_le_add (laws.count f) (List.length_filter_le ..)

include laws in
private theorem reduce_row_origin {f : CNF Nat} {r : Clause Nat} (used : r ∈ reduce emit f) :
    r ∈ f ∨ (r.length = 2 ∧ ∃ orig ∈ f,r ⊆ orig) := by
  rcases List.mem_append.mp used with emitNow | retained
  · obtain ⟨orig,source,_,subset⟩ := (laws.origin f r emitNow).2
    exact Or.inr ⟨(laws.origin f r emitNow).1,orig,source,subset⟩
  · exact Or.inl (List.mem_filter.mp retained).1

include laws in
theorem iteration_row_origin (f : CNF Nat) (n : Nat) {r : Clause Nat} (used : r ∈ (reduce emit)^[n] f) :
    (r ∈ f ∨ r.length = 2) ∧ r ⊆ f.flatten := by
  induction n generalizing r with
  | zero =>
    have here : r ∈ f := used
    exact ⟨Or.inl here,fun l inR => List.mem_flatten.mpr ⟨r,here,inR⟩⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at used
    rcases reduce_row_origin emit laws used with original | ⟨small,orig,prior,subset⟩
    · exact ih original
    · exact ⟨Or.inr small,fun _ hit => (ih prior).2 (subset hit)⟩

include laws in
theorem iteration_wide_count (f : CNF Nat) (n : Nat) :
    wideCount ((reduce emit)^[n] f) ≤ wideCount f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (wide_count_nonincrease emit laws _).trans ih

include laws in
theorem iteration_count (f : CNF Nat) (n : Nat) :
    ((reduce emit)^[n] f).length ≤ f.length + n * (3 * wideCount f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    have active := Nat.mul_le_mul_left 3 (iteration_wide_count emit laws f n)
    exact (reduce_count emit laws _).trans ((Nat.add_le_add ih active).trans_eq (Nat.add_assoc ..))

private theorem stable_iterations {f : CNF Nat} (none : emit f = []) (n : Nat) : (reduce emit)^[n] f = f := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,reduce_of_no_learning emit none]

include laws in
theorem iteration_closed {f : CNF Nat} {fuel : Nat} (enough : wideCount f ≤ fuel) :
    emit ((reduce emit)^[fuel] f) = [] := by
  induction fuel generalizing f with
  | zero =>
    by_contra active
    have dec := wide_count_strict emit laws (show emit f ≠ [] from active)
    omega
  | succ k ih =>
    by_cases settled : emit f = []
    · rw [stable_iterations emit settled]
      exact settled
    · rw [Function.iterate_succ_apply]
      have dec := wide_count_strict emit laws settled
      exact ih (by omega)

def advance (s : State) : State := if s.2 then s else update (s.1,emit s.1)

def stabilize (f : CNF Nat) : CNF Nat := ((advance emit)^[wideCount f] (f,false)).1

theorem advance_spec (s : State) (valid : s.2 = true → emit s.1 = []) :
    (advance emit s).1 = reduce emit s.1 ∧ ((advance emit s).2 = true → emit (advance emit s).1 = []) := by
  by_cases done : s.2 = true
  · simp only [advance,ite_eq_left done]
    exact ⟨(reduce_of_no_learning emit (valid done)).symm,valid⟩
  · by_cases stopped : (emit s.1).isEmpty = true
    · have empty := List.isEmpty_iff.mp stopped
      simp only [advance,ite_eq_right done,update,ite_eq_left stopped]
      exact ⟨(reduce_of_no_learning emit empty).symm,fun _ => empty⟩
    · simp only [advance,ite_eq_right done,update,ite_eq_right stopped,reduce,Bool.false_eq_true,false_implies,
        and_true]

theorem operational_iteration (f : CNF Nat) (n : Nat) :
    let s := (advance emit)^[n] (f,false)
    s.1 = (reduce emit)^[n] f ∧ (s.2 = true → emit s.1 = []) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    obtain ⟨same,closed⟩ := advance_spec emit _ ih.2
    exact ⟨same.trans (congrArg (reduce emit) ih.1),closed⟩

include laws in
theorem stabilize_closed (f : CNF Nat) : emit (stabilize emit f) = [] := by
  change emit (((advance emit)^[wideCount f] (f,false)).1) = []
  rw [(operational_iteration emit f _).1]
  exact iteration_closed emit laws le_rfl

include laws in
theorem stabilize_of_first_closed {f : CNF Nat} (closed : emit (reduce emit f) = []) :
    stabilize emit f = reduce emit f := by
  change ((advance emit)^[wideCount f] (f,false)).1 = _
  rw [(operational_iteration emit f _).1]
  cases count : wideCount f with
  | zero =>
    have size := laws.count f
    rw [count,Nat.mul_zero,Nat.le_zero] at size
    exact (reduce_of_no_learning emit (List.length_eq_zero_iff.mp size)).symm
  | succ k =>
    rw [Function.iterate_succ_apply,stable_iterations emit closed]

include laws in
theorem stabilize_eval (f : CNF Nat) (a : Nat → Bool) : (stabilize emit f).eval a = f.eval a := by
  have sound (n : Nat) : ((reduce emit)^[n] f).eval a = f.eval a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',reduce,laws.eval,ih]
  change ((advance emit)^[wideCount f] (f,false)).1.eval a = f.eval a
  rw [(operational_iteration emit f _).1]
  exact sound _

include laws in
theorem stabilize_sat (f : CNF Nat) : (stabilize emit f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (fun a => by rw [stabilize_eval emit laws])

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation
