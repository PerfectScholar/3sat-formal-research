import ResidualAffineCertificate
import ResidualCofactorSchedule

/-! Retain projected parity relations as affine equations over the original binary names. -/
namespace CanonicalResidual.PhaseJoin.AffineRows

open Cslib.Logic.PL Cslib.Complexity

abbrev Eqn := AffineEquation Nat
abbrev Equations := XORSAT.System

def Board (names : List Nat) (rows : Equations) : Prop :=
  ∀ e ∈ rows, e.vars.Sublist names

def test (rows : Equations) (a : Nat → Bool) : Bool := rows.all fun e => decide (e.Holds a)

theorem test_exact (rows : Equations) (a : Nat → Bool) : test rows a = true ↔ rows.Holds a := by
  simp only [test,AffineSystem.Holds,List.all_eq_true,decide_eq_true_eq]

private theorem indicator (ns : List Nat) (distinct : ns.Nodup) (v : Nat) (a : Nat → Bool) :
    (ns.map fun w => decide (v = w) * a w).sum = if v ∈ ns then a v else 0 := by
  have point (w : Nat) : decide (v = w) * a w = if w = v then a v else 0 := by
    by_cases eq : w = v
    · subst w
      simp only [decide_true,ite_true]
      rfl
    · simp only [Ne.symm eq,decide_false,eq,ite_false]
      rfl
  simp_rw [point]
  rw [← List.sum_toFinset _ distinct]
  simp

private theorem coefficients (ns vs : List Nat) (distinct : ns.Nodup) (scope : vs ⊆ ns) (a : Nat → Bool) :
    (ns.map fun v => XORSAT.coefficient vs v * a v).sum = (vs.map a).sum := by
  induction vs with
  | nil => simp [XORSAT.coefficient]
  | cons v vs ih =>
    have hit := scope List.mem_cons_self
    have tail : vs ⊆ ns := fun _ h => scope (List.mem_cons_of_mem _ h)
    simp only [XORSAT.coefficient,List.map_cons,List.sum_cons,add_mul]
    rw [List.sum_map_add,indicator ns distinct v a,ite_eq_left hit]
    exact congrArg (a v + ·) (ih tail)

private theorem filter_sum (ns : List Nat) (c a : Nat → Bool) :
    ((ns.filter c).map a).sum = (ns.map fun v => c v * a v).sum := by
  induction ns with
  | nil => rfl
  | cons v vs ih => cases h : c v <;> cases t : a v <;> simp [h,t,ih] <;> rfl

theorem coefficient_mem (vs : List Nat) (unique : vs.Nodup) (v : Nat) :
    XORSAT.coefficient vs v = vs.contains v := by
  have h := indicator vs unique v (fun _ => true)
  have eq : (vs.map fun w => decide (v = w) * true).sum = XORSAT.coefficient vs v := by
    unfold XORSAT.coefficient
    apply congrArg List.sum
    apply List.map_congr_left
    intro w _
    by_cases same : w = v
    · subst w; simp only [decide_true]; rfl
    · simp only [Ne.symm same,same,decide_false]
      rfl
  rw [eq] at h
  by_cases seen : v ∈ vs
  · simpa only [ite_eq_left seen,List.contains_iff_mem.mpr seen] using h
  · have none : vs.contains v = false := Bool.eq_false_iff.mpr (fun hh => seen (List.contains_iff_mem.mp hh))
    simpa only [ite_eq_right seen,none,Bool.zero_eq_false] using h

def canonical (ns : List Nat) (e : Eqn) : Eqn :=
  ⟨ns.filter (XORSAT.coefficient e.vars),e.rhs⟩

def plus (ns : List Nat) (e p : Eqn) : Eqn :=
  ⟨ns.filter (fun v => XORSAT.coefficient e.vars v + XORSAT.coefficient p.vars v),e.rhs+p.rhs⟩

theorem canonical_eval {ns : List Nat} (e : Eqn) (distinct : ns.Nodup) (inside : e.vars ⊆ ns)
    (a : Nat → Bool) : (canonical ns e).Holds a ↔ e.Holds a := by
  simp only [canonical,AffineEquation.Holds,filter_sum,coefficients ns e.vars distinct inside a]

private theorem plus_eval {ns : List Nat} {e p : Eqn} (distinct : ns.Nodup)
    (left : e.vars ⊆ ns) (right : p.vars ⊆ ns) {a : Nat → Bool} (live : p.Holds a) :
    (plus ns e p).Holds a ↔ e.Holds a := by
  unfold plus AffineEquation.Holds at *
  simp only [filter_sum,add_mul,List.sum_map_add,coefficients ns e.vars distinct left,
    coefficients ns p.vars distinct right,live,add_right_cancel_iff]

def nontrivial (e : Eqn) : Bool := !e.vars.isEmpty || e.rhs

def trim (rows : Equations) : Equations := (rows.filter nontrivial).dedup

theorem trim_length (rows : Equations) : (trim rows).length ≤ rows.length :=
  (List.dedup_sublist _).length_le.trans (List.length_filter_le _ _)

theorem trim_eval (rows : Equations) (a : Nat → Bool) : (trim rows).Holds a ↔ rows.Holds a := by
  constructor
  · intro holds e he
    by_cases keep : nontrivial e = true
    · exact holds e (List.mem_dedup.mpr (List.mem_filter.mpr ⟨he,keep⟩))
    · obtain ⟨ns,b⟩ := e
      cases ns <;> cases b <;> simp_all [nontrivial,AffineEquation.Holds,Bool.zero_eq_false]
  · intro holds e he
    exact holds e (List.mem_filter.mp (List.mem_dedup.mp he)).1

private theorem trim_board {ns : List Nat} {rows : Equations} (ok : Board ns rows) : Board ns (trim rows) :=
  fun e he => ok e (List.mem_filter.mp (List.mem_dedup.mp he)).1

def normalize (ns : List Nat) (rows : Equations) : Equations := trim (rows.map (canonical ns))

theorem normalize_length (ns : List Nat) (rows : Equations) : (normalize ns rows).length ≤ rows.length :=
  (trim_length _).trans (List.length_map _).le

theorem normalize_board (ns : List Nat) (rows : Equations) : Board ns (normalize ns rows) := by
  apply trim_board
  intro e he
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
  exact List.filter_sublist

theorem normalize_eval (rows : Equations) (a : Nat → Bool) :
    (normalize (XORSAT.labels rows) rows).Holds a ↔ rows.Holds a := by
  unfold normalize
  rw [trim_eval]
  change (∀ e ∈ rows.map (canonical (XORSAT.labels rows)), e.Holds a) ↔ ∀ e ∈ rows, e.Holds a
  simp only [List.forall_mem_map]
  exact forall_congr' fun e => forall_congr' fun he => canonical_eval e (XORSAT.nodup_labels rows)
    (fun v hv => XORSAT.mem_labels.mpr ⟨e,he,hv⟩) a

def clear (ns : List Nat) (v : Nat) (p e : Eqn) : Eqn :=
  if e.vars.contains v then plus ns e p else e

def step (ns : List Nat) (v : Nat) (rows : Equations) : Equations :=
  (rows.find? fun e => e.vars.contains v).elim rows (fun p => trim (rows.map (clear ns v p)))

theorem step_length (ns : List Nat) (v : Nat) (rows : Equations) : (step ns v rows).length ≤ rows.length := by
  cases chosen : rows.find? (fun e => e.vars.contains v) with
  | none => simp only [step,chosen,Option.elim_none]; exact le_rfl
  | some p =>
    simp only [step,chosen,Option.elim_some]
    exact (trim_length _).trans (List.length_map _).le

theorem step_board {ns : List Nat} (v : Nat) {rows : Equations} (ok : Board ns rows) :
    Board ns (step ns v rows) := by
  cases chosen : rows.find? (fun e => e.vars.contains v) with
  | none => simpa only [step,chosen,Option.elim_none] using ok
  | some p =>
    simp only [step,chosen,Option.elim_some]
    apply trim_board
    intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    unfold clear
    split
    · exact List.filter_sublist
    · exact ok q hq

private theorem holds_congr {e : Eqn} {a b : Nat → Bool} (same : ∀ v ∈ e.vars, a v = b v) :
    e.Holds a ↔ e.Holds b := by
  unfold AffineEquation.Holds
  rw [List.map_congr_left same]

private theorem update_free {e : Eqn} {v : Nat} (absent : v ∉ e.vars) (a : Nat → Bool) (b : Bool) :
    e.Holds (Function.update a v b) ↔ e.Holds a := by
  apply holds_congr
  intro x hx
  have ne : x ≠ v := by intro same; subst x; exact absent hx
  exact Function.update_of_ne ne _ _

theorem witness {e : Eqn} {v : Nat} (unique : e.vars.Nodup) (seen : v ∈ e.vars) (a : Nat → Bool) :
    ∃ b : Bool, e.Holds (Function.update a v b) := by
  obtain ⟨left,right,shape,lFree⟩ := List.eq_append_cons_of_mem seen
  have nd : (left ++ v :: right).Nodup := shape ▸ unique
  have rFree : v ∉ right := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have leftSame : left.map (Function.update a v (e.rhs + (left.map a).sum + (right.map a).sum)) = left.map a := by
    apply List.map_congr_left
    intro x hx
    have ne : x ≠ v := by intro eq; subst x; exact lFree hx
    exact Function.update_of_ne ne _ _
  have rightSame : right.map (Function.update a v (e.rhs + (left.map a).sum + (right.map a).sum)) = right.map a := by
    apply List.map_congr_left
    intro x hx
    have ne : x ≠ v := by intro eq; subst x; exact rFree hx
    exact Function.update_of_ne ne _ _
  refine ⟨e.rhs + (left.map a).sum + (right.map a).sum,?_⟩
  simp only [AffineEquation.Holds,shape,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
    leftSame,rightSame,Function.update_self]
  rw [show (left.map a).sum + (e.rhs + (left.map a).sum + (right.map a).sum + (right.map a).sum) =
    e.rhs + ((left.map a).sum + (left.map a).sum) + ((right.map a).sum + (right.map a).sum) by ac_rfl]
  simp [BooleanRing.add_self]

theorem clear_free {ns : List Nat} {v : Nat} {p e : Eqn}
    (pDistinct : p.vars.Nodup) (eDistinct : e.vars.Nodup) (uses : p.vars.contains v = true) :
    v ∉ (clear ns v p e).vars := by
  by_cases hit : e.vars.contains v = true
  · intro h
    simp only [clear,hit,ite_true,plus,List.mem_filter] at h
    have parity := h.2
    rw [coefficient_mem _ eDistinct,coefficient_mem _ pDistinct,hit,uses] at parity
    cases parity
  · simp only [clear,ite_eq_right hit]
    exact fun he => hit (List.contains_iff_mem.mpr he)

theorem clear_eval {ns : List Nat} {v : Nat} {p e : Eqn} (distinct : ns.Nodup)
    (pInside : p.vars ⊆ ns) (eInside : e.vars ⊆ ns) {a : Nat → Bool} (pin : p.Holds a) :
    (clear ns v p e).Holds a ↔ e.Holds a := by
  unfold clear
  split
  · exact plus_eval distinct eInside pInside pin
  · rfl

theorem step_exact {ns : List Nat} {rows : Equations} (distinct : ns.Nodup) (ok : Board ns rows)
    (v : Nat) (a : Nat → Bool) : (step ns v rows).Holds a ↔ ∃ b : Bool, rows.Holds (Function.update a v b) := by
  cases chosen : rows.find? (fun e => e.vars.contains v) with
  | none =>
    have all (b : Bool) : rows.Holds (Function.update a v b) ↔ rows.Holds a :=
      forall_congr' fun e => forall_congr' fun he => update_free
        (fun no => (List.find?_eq_none.mp chosen e he) (List.contains_iff_mem.mpr no)) a b
    simp only [step,chosen,Option.elim_none]
    exact ⟨fun h => ⟨false,(all false).mpr h⟩,fun ⟨b,h⟩ => (all b).mp h⟩
  | some p =>
    have found : p ∈ rows := List.mem_of_find?_eq_some chosen
    have hit : p.vars.contains v = true := List.find?_some (p := fun e : Eqn => e.vars.contains v) chosen
    have inside := (ok p found).subset
    have agree (e : Eqn) (he : e ∈ rows) (b : Bool) :
        (clear ns v p e).Holds (Function.update a v b) ↔ (clear ns v p e).Holds a :=
      update_free (clear_free ((ok p found).nodup distinct) ((ok e he).nodup distinct) hit) a b
    rw [step,chosen,Option.elim_some,trim_eval]
    simp only [AffineSystem.Holds,List.forall_mem_map]
    constructor
    · intro cleared
      obtain ⟨b,pin⟩ := witness ((ok p found).nodup distinct) (List.contains_iff_mem.mp hit) a
      exact ⟨b,fun e he => (clear_eval distinct inside (ok e he).subset pin).mp ((agree e he b).mpr (cleared e he))⟩
    · rintro ⟨b,model⟩ e he
      exact (agree e he b).mp ((clear_eval distinct inside (ok e he).subset (model p found)).mpr (model e he))

theorem step_omits {ns : List Nat} {rows : Equations} (distinct : ns.Nodup) (ok : Board ns rows)
    (v : Nat) : ∀ e ∈ step ns v rows, v ∉ e.vars := by
  intro e he
  cases chosen : rows.find? (fun e => e.vars.contains v) with
  | none =>
    have present : e ∈ rows := by simpa only [step,chosen,Option.elim_none] using he
    exact fun h => (List.find?_eq_none.mp chosen e present) (List.contains_iff_mem.mpr h)
  | some p =>
    have used : p ∈ rows := List.mem_of_find?_eq_some chosen
    have h : e ∈ trim (rows.map (clear ns v p)) := by simpa only [step,chosen,Option.elim_some] using he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_dedup.mp h)).1
    exact clear_free ((ok p used).nodup distinct) ((ok q hq).nodup distinct)
      (List.find?_some (p := fun e : Eqn => e.vars.contains v) chosen)

theorem step_preserves_absence {ns : List Nat} {rows : Equations} (distinct : ns.Nodup) (ok : Board ns rows)
    {w : Nat} (gone : ∀ e ∈ rows, w ∉ e.vars) (v : Nat) : ∀ e ∈ step ns v rows, w ∉ e.vars := by
  intro e he
  cases chosen : rows.find? (fun e => e.vars.contains v) with
  | none => exact gone e (by simpa only [step,chosen,Option.elim_none] using he)
  | some p =>
    have used : p ∈ rows := List.mem_of_find?_eq_some chosen
    have h : e ∈ trim (rows.map (clear ns v p)) := by simpa only [step,chosen,Option.elim_some] using he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_dedup.mp h)).1
    unfold clear
    split
    · intro hit
      have testW := (List.mem_filter.mp hit).2
      rw [coefficient_mem _ ((ok p used).nodup distinct),coefficient_mem _ ((ok q hq).nodup distinct)] at testW
      have a : p.vars.contains w = false := Bool.eq_false_iff.mpr (fun seen => gone p used (List.contains_iff_mem.mp seen))
      have b : q.vars.contains w = false := Bool.eq_false_iff.mpr (fun seen => gone q hq (List.contains_iff_mem.mp seen))
      rw [a,b] at testW
      cases testW
    · exact gone q hq

def run (ns : List Nat) (rows : Equations) (hidden : List Nat) : Equations :=
  hidden.foldl (fun now v => step ns v now) rows

theorem run_board {ns : List Nat} {rows : Equations} (ok : Board ns rows) (hidden : List Nat) :
    Board ns (run ns rows hidden) := by
  induction hidden generalizing rows with
  | nil => exact ok
  | cons v rest ih => exact ih (step_board v ok)

theorem run_length (ns : List Nat) (rows : Equations) (hidden : List Nat) : (run ns rows hidden).length ≤ rows.length := by
  induction hidden generalizing rows with
  | nil => exact le_rfl
  | cons v rest ih => exact (ih (step ns v rows)).trans (step_length ns v rows)

theorem run_exact {ns : List Nat} {rows : Equations} (distinct : ns.Nodup) (ok : Board ns rows)
    (hidden : List Nat) (a : Nat → Bool) :
    (run ns rows hidden).Holds a ↔ ∃ b, Cofactor.AgreesOutside hidden b a ∧ rows.Holds b := by
  induction hidden using List.reverseRecOn generalizing a with
  | nil =>
    constructor
    · intro h; exact ⟨a,fun _ _ => rfl,h⟩
    · rintro ⟨b,same,h⟩
      have eq : b = a := funext fun v => same v List.not_mem_nil
      exact eq ▸ h
  | append_singleton hidden v ih =>
    have tail : run ns rows (hidden ++ [v]) = step ns v (run ns rows hidden) := by simp [run,List.foldl_append]
    rw [tail,step_exact distinct (run_board ok hidden)]
    simp only [ih]
    have split := Cofactor.split_witness (test rows) v hidden a
    simp only [test_exact] at split
    rw [← split]
    have same (w : Nat) : w ∈ v :: hidden ↔ w ∈ hidden ++ [v] := by simp [or_comm]
    simp only [Cofactor.AgreesOutside,same]

def project (rows : Equations) (hidden : List Nat) : Equations :=
  let ns := XORSAT.labels rows
  run ns (normalize ns rows) hidden

theorem project_exact (rows : Equations) (hidden : List Nat) (a : Nat → Bool) :
    (project rows hidden).Holds a ↔ ∃ b, Cofactor.AgreesOutside hidden b a ∧ rows.Holds b := by
  unfold project
  rw [run_exact (XORSAT.nodup_labels rows) (normalize_board (XORSAT.labels rows) rows)]
  simp only [normalize_eval]

theorem project_length (rows : Equations) (hidden : List Nat) : (project rows hidden).length ≤ rows.length :=
  (run_length ..).trans (normalize_length ..)

theorem project_board (rows : Equations) (hidden : List Nat) : Board (XORSAT.labels rows) (project rows hidden) :=
  run_board (normalize_board (XORSAT.labels rows) rows) hidden

private theorem run_omits {ns : List Nat} (distinct : ns.Nodup) (hidden : List Nat) {rows : Equations}
    (ok : Board ns rows) (w : Nat) (reason : w ∈ hidden ∨ ∀ e ∈ rows, w ∉ e.vars) :
    ∀ e ∈ run ns rows hidden, w ∉ e.vars := by
  induction hidden generalizing rows with
  | nil => exact reason.resolve_left List.not_mem_nil
  | cons v rest ih =>
    apply ih (step_board v ok)
    rcases reason with hidden | gone
    · rcases List.mem_cons.mp hidden with rfl | later
      · exact .inr (step_omits distinct ok _)
      · exact .inl later
    · exact .inr (step_preserves_absence distinct ok gone v)

theorem project_omits (rows : Equations) (hidden : List Nat) {w : Nat} (excluded : w ∈ hidden) :
    ∀ e ∈ project rows hidden, w ∉ e.vars :=
  run_omits (XORSAT.nodup_labels rows) hidden (normalize_board (XORSAT.labels rows) rows) w (.inl excluded)

end CanonicalResidual.PhaseJoin.AffineRows

#print axioms CanonicalResidual.PhaseJoin.AffineRows.project_exact
#print axioms CanonicalResidual.PhaseJoin.AffineRows.project_omits
