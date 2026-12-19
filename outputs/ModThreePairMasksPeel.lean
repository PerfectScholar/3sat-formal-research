import ModThreePairMasksContract

/-! An affine inequality forbids only one residue. A private Boolean input
with a nonzero coefficient can always make the inequality hold. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.Peel

open Cslib.Logic.PL

set_option maxHeartbeats 1700000
set_option maxRecDepth 15500

def patch (a : Nat → Bool) (j : Nat) (b : Bool) (i : Nat) : Bool :=
  if i = j then b else a i

def reads (r : Row) (j : Nat) : Bool := r.coeffs.getD j 0 != 0

def owners (rows : System) (j : Nat) : System := rows.filter (fun r => reads r j)

def findPrivate (n : Nat) (rows : System) : Option Nat :=
  (List.range n).find? (fun j => (owners rows j).length == 1)

def erase (rows : System) (j : Nat) : System := rows.filter (fun r => !reads r j)

def step (n : Nat) (rows : System) : System :=
  (findPrivate n rows).elim rows (erase rows)

def matters (r : Row) : Bool := !available r || !(rowsFor r).isEmpty

def live (rows : System) : System := (rows.filter matters).dedup

def trim (n : Nat) (rows : System) : System :=
  let core := live rows
  (step n)^[core.length] core

def Accepts (n : Nat) (rows : System) : Prop :=
  ∃ a : Nat → Bool,∀ r ∈ rows,value r (seed n a) ≠ 2

private theorem seed_succ (n : Nat) (a : Nat → Bool) :
    seed (n+1) a = bit (a 0) :: seed n (fun i => a (i+1)) := by
  simp [seed,List.range_succ_eq_map,List.map_map,Function.comp_def,Nat.succ_eq_add_one]

private theorem dot_delta {n : Nat} (cs : List F) (width : cs.length = n)
    (a : Nat → Bool) (j : Nat) :
    dot cs (seed n (patch a j true)) - dot cs (seed n (patch a j false)) = cs.getD j 0 := by
  induction n generalizing cs a j with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero width
    simp [empty,dot]
  | succ n ih =>
    cases cs with
    | nil => simp at width
    | cons c cs =>
      have tail : cs.length = n := by simpa using width
      cases j with
      | zero =>
        have top : bit true = 1 := rfl
        have bot : bit false = 0 := rfl
        simp only [seed_succ,dot,patch,ite_true,top,bot,mul_one,mul_zero,zero_add,
          Nat.add_one_ne_zero,ite_false,List.getD_cons_zero]
        ring
      | succ j =>
        simp only [seed_succ,dot,patch,Nat.zero_ne_add_one,ite_false,List.getD_cons_succ]
        have delta := ih cs tail (fun i => a (i+1)) j
        change dot cs (seed n (fun i => if i = j then true else a (i+1))) -
          dot cs (seed n (fun i => if i = j then false else a (i+1))) = cs.getD j 0 at delta
        simpa only [patch,Nat.add_right_cancel_iff,add_sub_add_left_eq_sub] using delta

theorem value_delta {n : Nat} {r : Row} (width : r.coeffs.length = n)
    (a : Nat → Bool) (j : Nat) :
    value r (seed n (patch a j true)) - value r (seed n (patch a j false)) =
      r.coeffs.getD j 0 := by
  unfold value
  linear_combination dot_delta r.coeffs width a j

private theorem patch_self (a : Nat → Bool) (j : Nat) : patch a j (a j) = a := by
  funext i
  by_cases same : i = j
  · simp [patch,same]
  · simp [patch,same]

theorem unread_value {n : Nat} {r : Row} (width : r.coeffs.length = n)
    (a : Nat → Bool) (j : Nat) (b : Bool) (off : reads r j = false) :
    value r (seed n (patch a j b)) = value r (seed n a) := by
  have zero : r.coeffs.getD j 0 = 0 := by simpa [reads] using off
  have same := sub_eq_zero.mp ((value_delta width a j).trans zero)
  have self := congrArg (fun u => value r (seed n u)) (patch_self a j)
  cases h : a j <;> cases b <;> rw [h] at self
  · exact self
  · exact same.trans self
  · exact same.symm.trans self
  · exact self

theorem private_value {n : Nat} {r : Row} (width : r.coeffs.length = n)
    (a : Nat → Bool) (j : Nat) (used : reads r j = true) :
    ∃ b,value r (seed n (patch a j b)) ≠ 2 := by
  by_cases good : value r (seed n (patch a j false)) = 2
  · refine ⟨true,?_⟩
    intro bad
    have delta := value_delta width a j
    rw [good,bad,sub_self] at delta
    have nonzero : r.coeffs.getD j 0 ≠ 0 := by simpa [reads] using used
    exact nonzero delta.symm
  · exact ⟨false,good⟩

theorem findPrivate_spec {n : Nat} {rows : System} {j : Nat}
    (found : findPrivate n rows = some j) : j < n ∧ (owners rows j).length = 1 := by
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some found),
    beq_iff_eq.mp (List.find?_some (p := fun i => (owners rows i).length == 1) found)⟩

theorem erase_exact {n j : Nat} {rows : System} (width : Width n rows)
    (unique : (owners rows j).length = 1) : Accepts n (erase rows j) ↔ Accepts n rows := by
  obtain ⟨only,one⟩ := List.length_eq_one_iff.mp unique
  have member : only ∈ rows ∧ reads only j = true := by
    have used : only ∈ owners rows j := by rw [one]; simp
    exact List.mem_filter.mp used
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,kept⟩ := private_value (width only member.1) a j member.2
    refine ⟨patch a j b,fun r hr => ?_⟩
    cases read : reads r j with
    | false =>
      rw [unread_value (width r hr) a j b read]
      exact model r (List.mem_filter.mpr ⟨hr,by simp [read]⟩)
    | true =>
      have hit : r ∈ owners rows j := List.mem_filter.mpr ⟨hr,read⟩
      have same : r = only := by simpa [one] using hit
      simpa only [same] using kept
  · rintro ⟨a,model⟩
    exact ⟨a,fun r hr => model r (List.mem_filter.mp hr).1⟩

theorem step_exact {n : Nat} {rows : System} (width : Width n rows) :
    Accepts n (step n rows) ↔ Accepts n rows := by
  cases h : findPrivate n rows with
  | none => simp [step,h]
  | some j => simpa [step,h] using erase_exact width (findPrivate_spec h).2

theorem step_sublist (n : Nat) (rows : System) : (step n rows).Sublist rows := by
  cases h : findPrivate n rows <;> simp [step,h,erase,List.filter_sublist]

theorem step_decreases {n j : Nat} {rows : System} (found : findPrivate n rows = some j) :
    (step n rows).length < rows.length := by
  obtain ⟨r,one⟩ := List.length_eq_one_iff.mp (findPrivate_spec found).2
  have used : r ∈ owners rows j := by rw [one]; simp
  have old := List.mem_filter.mp used
  have missing : r ∉ step n rows := by simp [step,found,erase,old.2]
  have sub := step_sublist n rows
  by_contra! no
  have same := sub.eq_of_length (Nat.le_antisymm sub.length_le no)
  apply missing
  rw [same]
  exact old.1

private theorem filter_exact {n : Nat} {rows : System} (width : Width n rows) :
    Accepts n (rows.filter matters) ↔ Accepts n rows := by
  constructor
  · rintro ⟨a,model⟩
    refine ⟨a,fun r hr => ?_⟩
    cases h : matters r with
    | true => exact model r (List.mem_filter.mpr ⟨hr,h⟩)
    | false =>
      have conditions : available r = true ∧ rowsFor r = [] := by
        simpa [matters,Bool.or_eq_false_iff] using h
      exact (rowsFor_eval (width r hr) conditions.1 a).mp (by simp [conditions.2])
  · rintro ⟨a,model⟩
    exact ⟨a,fun r hr => model r (List.mem_filter.mp hr).1⟩

theorem iterate_sublist (n fuel : Nat) (rows : System) :
    ((step n)^[fuel] rows).Sublist rows := by
  induction fuel generalizing rows with
  | zero => simp
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (step_sublist n rows)

private theorem iterate_exact {n : Nat} (fuel : Nat) {rows : System} (width : Width n rows) :
    Accepts n ((step n)^[fuel] rows) ↔ Accepts n rows := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (fun r hr => width r ((step_sublist n rows).subset hr))).trans (step_exact width)

theorem iterate_fixed {n fuel : Nat} {rows : System} (bound : rows.length ≤ fuel) :
    findPrivate n ((step n)^[fuel] rows) = none := by
  induction fuel generalizing rows with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)
    simp only [Function.iterate_zero_apply,empty,findPrivate,owners,List.filter_nil,List.length_nil]
    simp
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases found : findPrivate n rows with
    | none =>
      have stable : step n rows = rows := by simp [step,found]
      rw [stable,Function.iterate_fixed stable]
      exact found
    | some j => exact ih (Nat.lt_succ_iff.mp ((step_decreases found).trans_le bound))

theorem trim_sublist (n : Nat) (rows : System) : (trim n rows).Sublist rows :=
  (iterate_sublist _ _ _).trans ((List.dedup_sublist _).trans List.filter_sublist)

theorem trim_exact {n : Nat} {rows : System} (width : Width n rows) :
    Accepts n (trim n rows) ↔ Accepts n rows := by
  have reduced : Accepts n (live rows) ↔ Accepts n (rows.filter matters) := by
    simp [Accepts,live]
  have good : Width n (live rows) := fun r hr => width r (List.mem_filter.mp (List.mem_dedup.mp hr)).1
  exact (iterate_exact _ good).trans (reduced.trans (filter_exact width))

theorem trim_fixed (n : Nat) (rows : System) : findPrivate n (trim n rows) = none :=
  iterate_fixed (Nat.le_refl _)

end CanonicalResidual.ModThreeDense.PairMasks.Peel
