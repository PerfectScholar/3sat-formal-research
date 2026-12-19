import ResidualBoundedPivot
import Mathlib.Data.List.Perm.Subperm

/-! Existential elimination when each pivot restriction leaves at most one incident clause. -/
namespace CanonicalResidual.SinglePairPivot

open Cslib.Logic.PL
open BoundedPivot (Input localRows outsideRows phase summary output)

def rowCount (f : CNF Nat) (l : Literal Nat) : Nat := f.countP (·.contains l)

def eligible (p : Input) : Bool :=
  decide ((phase p false).length ≤ 1) && decide ((phase p true).length ≤ 1)

theorem eligible_iff (p : Input) :
    eligible p = true ↔ ∀ b, (phase p b).length ≤ 1 := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h b => match b with | false => h.1 | true => h.2, fun h => ⟨h false,h true⟩⟩

theorem touches_iff (v : Nat) (r : Clause Nat) :
    PairProjection.touches (v,v) r = true ↔ (v,false) ∈ r ∨ (v,true) ∈ r := by
  simp only [PairProjection.touches, Bool.or_self, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨w,b⟩,h,eq⟩
    change w = v at eq
    subst w
    cases b <;> simp_all
  · rintro (h | h)
    · exact ⟨(v,false),h,rfl⟩
    · exact ⟨(v,true),h,rfl⟩

private def eraseName (v : Nat) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => l.1 != v

private theorem phase_eq (p : Input) (b : Bool) :
    phase p b = (((localRows p).filter fun r => decide ((p.2,b) ∉ r)).map (eraseName p.2)) := by
  rw [phase, CNF.restrict]
  apply List.map_congr_left
  intro r hr
  have missing := of_decide_eq_true (List.mem_filter.mp hr).2
  unfold eraseName
  apply List.filter_congr
  rintro ⟨w,s⟩ h
  by_cases same : w = p.2
  · subst w
    cases b <;> cases s <;> simp_all
  · cases b <;> cases s <;> simp_all

private theorem phase_partition (p : Input) :
    (phase p false ++ phase p true).Subperm ((localRows p).map (eraseName p.2)) := by
  let keep (b : Bool) (r : Clause Nat) := decide ((p.2,b) ∉ r)
  have subset : ((localRows p).filter (keep true)).Sublist
      ((localRows p).filter fun r => !keep false r) := by
    have same : (((localRows p).filter fun r => !keep false r).filter (keep true)) =
        (localRows p).filter (keep true) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro r hr
      have touch := (touches_iff p.2 r).mp (List.mem_filter.mp hr).2
      by_cases yes : (p.2,true) ∈ r
      · simp [keep,yes]
      · have left := touch.resolve_right yes
        simp [keep,left,yes]
    rw [← same]
    exact List.filter_sublist
  have part := List.filter_append_perm (keep false) (localRows p)
  have joined := (List.Sublist.refl ((localRows p).filter (keep false))).append subset
  rw [phase_eq, phase_eq, ← List.map_append]
  obtain ⟨rows,order,sub⟩ := joined.subperm.trans part.subperm
  exact ⟨rows.map (eraseName p.2), order.map _, sub.map _⟩

theorem phase_le_rowCount (p : Input) (b : Bool) :
    (phase p b).length ≤ rowCount p.1 (p.2,!b) := by
  rw [phase_eq, List.length_map]
  change ((p.1.filter (PairProjection.touches (p.2,p.2))).filter
      (fun r => decide ((p.2,b) ∉ r))).length ≤ _
  rw [List.filter_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro r _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨missing,touch⟩ := h
  have one := (touches_iff p.2 r).mp touch
  cases b <;> simp_all

private theorem projection_cases (p : Input) (ok : eligible p = true) :
    summary p = [] ∨ ∃ a b : Clause Nat, phase p false = [a] ∧ phase p true = [b] ∧
      summary p = [(a ++ b).dedup] := by
  have small := (eligible_iff p).mp ok
  have row (b : Bool) : phase p b = [] ∨ ∃ a, phase p b = [a] := by
    have bound := small b
    have dec : (phase p b).length = 0 ∨ (phase p b).length = 1 := by omega
    exact dec.imp List.length_eq_zero_iff.mp List.length_eq_one_iff.mp
  rcases row false with left | ⟨a,left⟩ <;> rcases row true with right | ⟨b,right⟩ <;>
    simp [summary, left, right, CrossingProjection.resolve]

private theorem subperm_flatten {f g : CNF Nat} (sub : f.Subperm g) : f.flatten.Subperm g.flatten := by
  obtain ⟨fs,order,inside⟩ := sub
  exact ⟨fs.flatten,order.flatten,inside.flatten⟩

private theorem subperm_countP {f g : CNF Nat} (sub : f.Subperm g) (test : Clause Nat → Bool) :
    f.countP test ≤ g.countP test := by
  obtain ⟨fs,order,inside⟩ := sub
  rw [← order.countP_eq test]
  exact inside.countP_le

private theorem filter_outside (p : Input) :
    ((outsideRows p).map (eraseName p.2)) = outsideRows p := by
  have same : (outsideRows p).map (eraseName p.2) = (outsideRows p).map id := by
    apply List.map_congr_left
    intro r hr
    apply List.filter_eq_self.mpr
    intro l hl
    have out := (List.mem_filter.mp hr).2
    change !PairProjection.touches (p.2,p.2) r = true at out
    by_contra same
    have eq : l.1 = p.2 := by simpa using same
    have hit : PairProjection.touches (p.2,p.2) r = true :=
      List.any_eq_true.mpr ⟨l,hl,by simp [eq]⟩
    simp [hit] at out
  simpa using same

private theorem rows_partition (p : Input) : (outsideRows p ++ localRows p).Perm p.1 := by
  exact List.perm_append_comm.trans (List.filter_append_perm _ _)

theorem output_flatten (p : Input) (ok : eligible p = true) :
    (output p).flatten.Subperm (eraseName p.2 p.1.flatten) := by
  have pack : (summary p).flatten.Sublist (phase p false ++ phase p true).flatten := by
    rcases projection_cases p ok with empty | ⟨a,b,left,right,one⟩
    · simp [empty]
    · simpa [one,left,right] using List.dedup_sublist (a ++ b)
  have packed := pack.subperm.trans (subperm_flatten (phase_partition p))
  have joined := (List.Subperm.refl (outsideRows p).flatten).append packed
  rw [output,List.flatten_append]
  refine joined.trans ?_
  have regroup := (rows_partition p).map (eraseName p.2) |>.flatten
  rw [List.map_append,filter_outside,List.flatten_append] at regroup
  rw [eraseName,List.filter_flatten]
  exact regroup.subperm

theorem output_rowCount (p : Input) (ok : eligible p = true) (l : Literal Nat) :
    rowCount (output p) l ≤ rowCount p.1 l := by
  have pack : rowCount (summary p) l ≤ rowCount (phase p false ++ phase p true) l := by
    rcases projection_cases p ok with empty | ⟨a,b,left,right,one⟩
    · simp [empty,rowCount]
    · simp only [one,left,right,rowCount,List.cons_append,List.nil_append,List.countP_cons,List.countP_nil]
      by_cases ha : l ∈ a <;> by_cases hb : l ∈ b <;> simp [ha,hb]
  have rare := subperm_countP (phase_partition p) (·.contains l)
  have less : rowCount ((localRows p).map (eraseName p.2)) l ≤ rowCount (localRows p) l := by
    rw [rowCount,rowCount,List.countP_map]
    exact List.countP_mono_left (fun r _ hit => List.contains_iff_mem.mpr
      (List.mem_filter.mp (List.contains_iff_mem.mp hit)).1)
  have main := pack.trans (rare.trans less)
  have partition : rowCount p.1 l = rowCount (outsideRows p) l + rowCount (localRows p) l := by
    rw [rowCount, ← (rows_partition p).countP_eq (·.contains l), List.countP_append]
    rfl
  rw [partition]
  simpa only [output,rowCount,List.countP_append] using
    Nat.add_le_add_left main (rowCount (outsideRows p) l)

theorem output_eliminates (p : Input) (ok : eligible p = true) : p.2 ∉ (output p).vars := by
  intro h
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp h
  have occurs := (output_flatten p ok).subset (List.mem_flatten.mpr ⟨r,hr,hb⟩)
  simpa [eraseName] using (List.mem_filter.mp occurs).2

theorem output_decreases (p : Input) (ok : eligible p = true) (present : p.2 ∈ p.1.vars) :
    (output p).length < p.1.length := by
  have partition : p.1.length = (outsideRows p).length + (localRows p).length := by
    rw [← (rows_partition p).length_eq, List.length_append]
  have phases := (phase_partition p).length_le
  rw [List.length_append,List.length_map] at phases
  have small := (eligible_iff p).mp ok
  have positive : 0 < (localRows p).length := by
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp present
    have found : r ∈ localRows p := List.mem_filter.mpr ⟨hr,
      List.any_eq_true.mpr ⟨(p.2,b),hb,by simp [BoundedPivot.endpoints]⟩⟩
    exact List.length_pos_of_mem found
  rw [output,List.length_append,BoundedPivot.summary_length,partition]
  have left := small false
  have right := small true
  interval_cases (phase p false).length <;> interval_cases (phase p true).length <;> omega

theorem output_rows (p : Input) (ok : eligible p = true) : (output p).length ≤ p.1.length := by
  have partition : (outsideRows p).length + (localRows p).length = p.1.length := by
    simpa only [List.length_append] using (rows_partition p).length_eq
  have phases := (phase_partition p).length_le
  rw [List.length_append,List.length_map] at phases
  have left := (eligible_iff p).mp ok false
  have right := (eligible_iff p).mp ok true
  rw [output,List.length_append,BoundedPivot.summary_length]
  interval_cases (phase p false).length <;> interval_cases (phase p true).length <;> omega

def pick (f : CNF Nat) : Option Nat := f.vars.find? fun v => eligible (f,v)

def reduce (f : CNF Nat) : CNF Nat := (pick f).elim f (fun v => output (f,v))

private theorem picked {f : CNF Nat} {v : Nat} (h : pick f = some v) :
    eligible (f,v) = true ∧ v ∈ f.vars :=
  ⟨List.find?_some (p := fun u => eligible (f,u)) h, List.mem_of_find?_eq_some h⟩

theorem reduce_sat (f : CNF Nat) : (reduce f).Satisfiable ↔ f.Satisfiable := by
  cases h : pick f with
  | none => simp [reduce,h]
  | some v => simpa [reduce,h] using BoundedPivot.output_sat (f,v)

theorem reduce_rows (f : CNF Nat) : (reduce f).length ≤ f.length := by
  cases h : pick f with
  | none => simp [reduce,h]
  | some v => simpa [reduce,h] using (output_decreases (f,v) (picked h).1 (picked h).2).le

theorem reduce_flatten (f : CNF Nat) : (reduce f).flatten.Subperm f.flatten := by
  cases h : pick f with
  | none => simpa [reduce,h] using List.Subperm.refl f.flatten
  | some v =>
    simpa [reduce,h] using ((output_flatten (f,v) (picked h).1).trans
      (List.filter_sublist (p := fun l : Literal Nat => l.1 != v)).subperm)

theorem reduce_vars_subset (f : CNF Nat) : (reduce f).vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨s,hs,hit⟩ := List.mem_flatten.mp ((reduce_flatten f).subset (List.mem_flatten.mpr ⟨r,hr,hl⟩))
  exact CNF.mem_vars.mpr ⟨s,hs,b,hit⟩

theorem reduce_exact (f : CNF Nat) (a : Nat → Bool) :
    (reduce f).eval a = true ↔ ∃ w : Nat → Bool, (∀ v ∈ (reduce f).vars, w v = a v) ∧ f.eval w = true := by
  cases h : pick f with
  | none =>
    simp only [reduce,h,Option.elim_none]
    exact ⟨fun model => ⟨a,fun _ _ => rfl,model⟩,fun ⟨_,agree,model⟩ => (CNF.eval_congr agree).symm.trans model⟩
  | some v =>
    simp only [reduce,h,Option.elim_some]
    constructor
    · intro model
      obtain ⟨bit,hbit⟩ := (BoundedPivot.output_exact (f,v) a).mp model
      refine ⟨Function.update a v bit,?_,hbit⟩
      intro u hu
      have off : u ≠ v := fun eq => output_eliminates (f,v) (picked h).1 (eq ▸ hu)
      exact Function.update_of_ne off _ _
    · rintro ⟨w,agree,model⟩
      have good : (output (f,v)).eval w = true :=
        (BoundedPivot.output_exact (f,v) w).mpr ⟨w v,by simpa only [Function.update_eq_self] using model⟩
      exact (CNF.eval_congr agree).symm.trans good

theorem reduce_rowCount (f : CNF Nat) (l : Literal Nat) : rowCount (reduce f) l ≤ rowCount f l := by
  cases h : pick f with
  | none => simp [reduce,h]
  | some v => simpa [reduce,h] using output_rowCount (f,v) (picked h).1 l

private theorem iterate_fixed (n : Nat) (f : CNF Nat) (enough : f.length ≤ n) :
    pick (reduce^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    have empty : f = [] := List.length_eq_zero_iff.mp (by omega)
    subst f
    rfl
  | succ n ih =>
    cases h : pick f with
    | none =>
      have fixed : reduce f = f := by simp [reduce,h]
      exact (congrArg pick (Function.iterate_fixed fixed (n+1))).trans h
    | some v =>
      rw [Function.iterate_succ_apply]
      apply ih
      have smaller := output_decreases (f,v) (picked h).1 (picked h).2
      change (output (f,v)).length < f.length at smaller
      simp [reduce,h]
      omega

def prepare (f : CNF Nat) : CNF Nat := reduce^[f.length] f

theorem prepare_fixed (f : CNF Nat) : pick (prepare f) = none := iterate_fixed _ _ le_rfl

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  unfold prepare
  generalize f.length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', reduce_sat, ih]

theorem prepare_exact (f : CNF Nat) (a : Nat → Bool) :
    (prepare f).eval a = true ↔ ∃ w : Nat → Bool, (∀ v ∈ (prepare f).vars, w v = a v) ∧ f.eval w = true := by
  unfold prepare
  generalize f.length = n
  induction n generalizing a with
  | zero =>
    exact ⟨fun model => ⟨a,fun _ _ => rfl,model⟩,fun ⟨_,agree,model⟩ => (CNF.eval_congr agree).symm.trans model⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let g := reduce^[n] f
    constructor
    · intro model
      obtain ⟨y,ya,hy⟩ := (reduce_exact g a).mp model
      obtain ⟨w,wy,hw⟩ := (ih y).mp hy
      exact ⟨w,fun v hv => (wy v (reduce_vars_subset g hv)).trans (ya v hv),hw⟩
    · rintro ⟨w,agree,model⟩
      have good : g.eval w = true := (ih w).mpr ⟨w,fun _ _ => rfl,model⟩
      exact (reduce_exact g a).mpr ⟨w,agree,good⟩

theorem prepare_rowCount (f : CNF Nat) (l : Literal Nat) : rowCount (prepare f) l ≤ rowCount f l := by
  unfold prepare
  generalize f.length = n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (reduce_rowCount _ _).trans ih

theorem prepare_removes (f : CNF Nat) (v : Nat) (small : ∀ b, rowCount f (v,b) ≤ 1) :
    v ∉ (prepare f).vars := by
  intro found
  have ok : eligible (prepare f,v) = true := (eligible_iff _).mpr fun b =>
    (phase_le_rowCount _ b).trans ((prepare_rowCount f (v,!b)).trans (small (!b)))
  have existsHit := (List.find?_isSome (p := fun u => eligible (prepare f,u))).mpr ⟨v,found,ok⟩
  change (pick (prepare f)).isSome = true at existsHit
  simp [prepare_fixed f] at existsHit

end CanonicalResidual.SinglePairPivot

#print axioms CanonicalResidual.SinglePairPivot.output_flatten
#print axioms CanonicalResidual.SinglePairPivot.output_rowCount
#print axioms CanonicalResidual.SinglePairPivot.prepare_removes
#print axioms CanonicalResidual.SinglePairPivot.prepare_sat
#print axioms CanonicalResidual.SinglePairPivot.prepare_exact
