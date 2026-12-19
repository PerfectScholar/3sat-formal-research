import ResidualColourNeighbourhoodBoundaryNAELowOccurrence
import Mathlib.Data.List.Perm.Subperm

namespace CanonicalResidual.NAE.LowOccurrence

open Cslib.Logic.PL

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

/-- A successful edit replaces just the inspected incident list. -/
def replacement (incident : Formula) (v : Nat) : Option Formula :=
  match incident with
  | [_] => some []
  | [r,s] => some (clean (fused v r s))
  | _ => none

theorem attempt_eq (f : Formula) (v : Nat) :
    attempt f v = (replacement (hitRows f v) v).map (· ++ restRows f v) := by
  unfold attempt
  generalize hitRows f v = g
  rcases g with _ | ⟨r,_ | ⟨s,_ | ⟨t,ts⟩⟩⟩ <;> rfl

theorem vars_append (f g : Formula) : (f ++ g).vars = f.vars ++ g.vars := by
  simp [CNF.vars]

@[simp] theorem vars_nil : CNF.vars ([] : Formula) = [] := rfl

theorem vars_cons (r : Row) (f : Formula) : CNF.vars (r::f) = r.map Prod.fst ++ f.vars := by
  simp [CNF.vars]

theorem vars_perm {f g : Formula} (same : f.Perm g) : f.vars.Perm g.vars :=
  (same.flatten).map Prod.fst

private theorem flipped_names (r : Row) : (r.map opposite).map Prod.fst = r.map Prod.fst := by
  simp [List.map_map,Function.comp_def,opposite]

theorem clean_names (r : Row) : (clean r).vars.Sublist (r.map Prod.fst) := by
  unfold clean
  split
  · exact List.nil_sublist _
  · simpa only [vars_cons,vars_nil,List.append_nil] using
      (List.dedup_sublist r).map Prod.fst

private theorem tail_names (v : Nat) (r : Row) : ((tailAt v r).map Prod.fst).Sublist (r.map Prod.fst) :=
  List.filter_sublist.map Prod.fst

theorem fused_names (v : Nat) (r s : Row) :
    ((fused v r s).map Prod.fst).Sublist (r.map Prod.fst ++ s.map Prod.fst) := by
  unfold fused
  rw [List.map_append]
  apply (tail_names v r).append
  split
  · rw [flipped_names]
    exact tail_names v s
  · exact tail_names v s

theorem fused_omits (v : Nat) (r s : Row) : v ∉ (fused v r s).map Prod.fst := by
  have lacks (r : Row) : v ∉ (tailAt v r).map Prod.fst := by
    intro h
    obtain ⟨l,used,eq⟩ := List.mem_map.mp h
    exact (bne_iff_ne.mp (List.mem_filter.mp used).2) eq
  unfold fused
  rw [List.map_append]
  split
  · simp only [flipped_names,List.mem_append,lacks,or_self,not_false_eq_true]
  · simp only [List.mem_append,lacks,or_self,not_false_eq_true]

theorem replacement_names {incident summary : Formula} {v : Nat}
    (found : replacement incident v = some summary) : summary.vars.Sublist incident.vars := by
  rcases incident with _ | ⟨r,_ | ⟨s,_ | ⟨t,ts⟩⟩⟩
  · contradiction
  · obtain rfl := (Option.some.inj found).symm
    exact List.nil_sublist _
  · obtain rfl := (Option.some.inj found).symm
    simpa only [vars_cons,vars_nil,List.append_nil] using
      (clean_names (fused v r s)).trans (fused_names v r s)
  · contradiction

theorem replacement_omits {incident summary : Formula} {v : Nat}
    (found : replacement incident v = some summary) : v ∉ summary.vars := by
  rcases incident with _ | ⟨r,_ | ⟨s,_ | ⟨t,ts⟩⟩⟩
  · contradiction
  · obtain rfl := (Option.some.inj found).symm
    exact List.not_mem_nil
  · obtain rfl := (Option.some.inj found).symm
    exact fun h => fused_omits v r s ((clean_names _).subset h)
  · contradiction

theorem replacement_distinct {incident summary : Formula} {v : Nat}
    (found : replacement incident v = some summary) : DistinctNames summary := by
  rcases incident with _ | ⟨r,_ | ⟨s,_ | ⟨t,ts⟩⟩⟩
  · contradiction
  · obtain rfl := (Option.some.inj found).symm
    exact fun _ h => (List.not_mem_nil h).elim
  · obtain rfl := (Option.some.inj found).symm
    exact clean_distinct _
  · contradiction

theorem replacement_strict {incident summary : Formula} {v : Nat}
    (found : replacement incident v = some summary) : summary.length < incident.length := by
  rcases incident with _ | ⟨r,_ | ⟨s,_ | ⟨t,ts⟩⟩⟩
  · contradiction
  · obtain rfl := (Option.some.inj found).symm
    simp
  · obtain rfl := (Option.some.inj found).symm
    unfold clean
    split <;> simp
  · contradiction

theorem edit_names {f summary : Formula} {v : Nat}
    (found : replacement (hitRows f v) v = some summary) :
    ((summary ++ restRows f v : Formula).vars).Subperm f.vars := by
  rw [vars_append]
  have original : ((hitRows f v).vars ++ (restRows f v).vars).Subperm f.vars := by
    rw [← vars_append]
    exact (vars_perm (hit_rest_perm f v)).subperm
  exact (((replacement_names found).append (List.Sublist.refl _)).subperm).trans
    original

private theorem rest_omits (f : Formula) (v : Nat) : v ∉ (restRows f v).vars := by
  intro used
  obtain ⟨r,rest,b,hit⟩ := CNF.mem_vars.mp used
  exact Bool.false_ne_true
    (((mem_restRows.mp rest).2).symm.trans (carries_exact.mpr ⟨(v,b),hit,rfl⟩))

theorem edit_omits {f summary : Formula} {v : Nat}
    (found : replacement (hitRows f v) v = some summary) : v ∉ (CNF.vars (summary ++ restRows f v)) := by
  simp only [vars_append,List.mem_append,not_or]
  exact ⟨replacement_omits found,rest_omits f v⟩

theorem edit_counts {f summary : Formula} (v x : Nat) :
    (CNF.vars (summary ++ restRows f v)).count x < f.vars.count x ↔
      summary.vars.count x < (hitRows f v).vars.count x := by
  have same := (vars_perm (hit_rest_perm f v)).count_eq x
  rw [vars_append,List.count_append] at same
  rw [vars_append,List.count_append,← same]
  omega

theorem hit_count (f : Formula) (shape : DistinctNames f) (v : Nat) :
    (hitRows f v).length = f.vars.count v := by
  induction f with
  | nil => rfl
  | cons r rest ih =>
    have tail := ih (fun q used => shape q (List.mem_cons_of_mem _ used))
    have row := shape r List.mem_cons_self
    by_cases yes : carries v r = true
    · have used : v ∈ r.map Prod.fst := List.contains_iff_mem.mp yes
      have one := (List.nodup_iff_count_eq_one.mp row) v used
      rw [vars_cons,List.count_append,one,← tail]
      simp [hitRows,yes,Nat.add_comm]
    · have off : v ∉ r.map Prod.fst := fun used => yes (List.contains_iff_mem.mpr used)
      have zero := List.count_eq_zero_of_not_mem off
      rw [vars_cons,List.count_append,zero,Nat.zero_add,← tail]
      simp [hitRows,yes]

def wake (incident summary : Formula) : List Nat :=
  incident.distinctVars.filter (fun x => decide (summary.vars.count x < incident.vars.count x))

theorem wake_membership {incident summary : Formula} {x : Nat} :
    x ∈ wake incident summary ↔ summary.vars.count x < incident.vars.count x := by
  simp only [wake,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun lost => ⟨CNF.mem_distinctVars.mpr
    (List.count_pos_iff.mp (Nat.zero_lt_of_lt lost)),lost⟩⟩

theorem wake_charged {incident summary : Formula} (sub : summary.vars.Sublist incident.vars) :
    (wake incident summary ++ summary.vars).Subperm incident.vars := by
  apply List.subperm_iff_count.mpr
  intro x
  rw [List.count_append]
  by_cases appeared : x ∈ wake incident summary
  · have unique : (wake incident summary).Nodup :=
      List.filter_sublist.nodup (CNF.nodup_distinctVars _)
    have once := (List.nodup_iff_count_eq_one.mp unique) x appeared
    have lost := wake_membership.mp appeared
    omega
  · have zero := List.count_eq_zero_of_not_mem appeared
    simpa [zero] using sub.count_le x

def NarrowDegree (f : Formula) (v : Nat) : Prop := 0 < f.vars.count v ∧ f.vars.count v ≤ 2

def smallRow (f : Formula) : Bool := f.any (fun r => decide (r.length < 2))

theorem not_small_wide {f : Formula} (h : smallRow f ≠ true) : Wide f := by
  intro r used
  apply Nat.le_of_not_gt
  exact fun small => h (List.any_eq_true.mpr ⟨r,used,decide_eq_true small⟩)

theorem small_unsat {f : Formula} (small : smallRow f = true) : ¬ f.NAESatisfiable := by
  obtain ⟨r,used,len⟩ := List.any_eq_true.mp small
  rintro ⟨a,model⟩
  have hit := (models_iff a f).mp model r used
  have short := of_decide_eq_true len
  rcases r with _ | ⟨l,_ | ⟨m,ms⟩⟩
  · exact Bool.false_ne_true hit.1
  · obtain ⟨x,b⟩ := l
    cases b <;> cases bit : a x <;> simp [Mix,Clause.eval_cons,Clause.eval_nil,Literal.eval,bit] at hit
  · simp at short

abbrev State := Formula × List Nat

def start (f : Formula) : State := (f,f.distinctVars)

def tick (s : State) : State :=
  if smallRow s.1 then s else
    match s.2 with
    | [] => s
    | p::remaining =>
      let incident := hitRows s.1 p
      match replacement incident p with
      | none => (s.1,remaining)
      | some summary => (summary ++ restRows s.1 p,remaining ++ wake incident summary)

def rounds (f : Formula) (n : Nat) : State := tick^[n] (start f)

def fuel (f : Formula) : Nat := f.distinctVars.length + f.vars.length

def core (f : Formula) : Formula := (rounds (normalize f) (fuel (normalize f))).1

def Budgeted (s : State) : Prop := ∀ v, NarrowDegree s.1 v → v ∈ s.2

def mass (s : State) : Nat := s.2.length + s.1.vars.length

def Projects (f g : Formula) : Prop :=
  ∀ a, g.evalNAE a = true ↔ ∃ b, f.evalNAE b = true ∧ ∀ v ∈ g.vars, b v = a v

theorem Projects.refl (f : Formula) : Projects f f := by
  intro a
  exact ⟨fun h => ⟨a,h,fun _ _ => rfl⟩,
    fun ⟨_,yes,agree⟩ => (CNF.evalNAE_congr agree).symm.trans yes⟩

theorem Projects.trans {f g h : Formula} (first : Projects f g) (next : Projects g h)
    (sub : List.Subset h.vars g.vars) : Projects f h := by
  intro a
  constructor
  · intro yes
    obtain ⟨b,live,agrees⟩ := (next a).mp yes
    obtain ⟨c,original,same⟩ := (first b).mp live
    exact ⟨c,original,fun v used => (same v (sub used)).trans (agrees v used)⟩
  · rintro ⟨b,live,agree⟩
    have later := (first b).mpr ⟨b,live,fun _ _ => rfl⟩
    exact (next a).mpr ⟨b,later,agree⟩

theorem Projects.sat {f g : Formula} (h : Projects f g) : g.NAESatisfiable ↔ f.NAESatisfiable :=
  ⟨fun ⟨a,yes⟩ => let ⟨b,original,_⟩ := (h a).mp yes; ⟨b,original⟩,
   fun ⟨a,yes⟩ => ⟨a,(h a).mpr ⟨a,yes,fun _ _ => rfl⟩⟩⟩

theorem edit_projects {f summary : Formula} {v : Nat} (shape : DistinctNames f) (wide : Wide f)
    (found : replacement (hitRows f v) v = some summary) : Projects f (summary ++ restRows f v) := by
  intro a
  have step : attempt f v = some (summary ++ restRows f v) := by rw [attempt_eq,found]; rfl
  constructor
  · intro yes
    obtain ⟨b,original⟩ := (attempt_exact shape wide step a).mpr yes
    refine ⟨assignAt a v b,original,fun x used => ?_⟩
    exact ite_eq_right (fun eq => edit_omits found (by simpa [eq] using used))
  · rintro ⟨b,original,agree⟩
    have kept := (attempt_exact shape wide step b).mp ⟨b v,by
      have idAssign : assignAt b v (b v) = b := by
        funext x
        by_cases same : x = v <;> simp [assignAt,same]
      exact idAssign.symm ▸ original⟩
    exact (CNF.evalNAE_congr agree).symm.trans kept

structure ValidTick (s t : State) : Prop where
  shape : DistinctNames t.1
  candidates : Budgeted t
  projects : Projects s.1 t.1
  rows : t.1.length ≤ s.1.length
  literals : t.1.vars.Subperm s.1.vars
  work : (t.2 ++ t.1.vars).Subperm (s.2 ++ s.1.vars)
  shrinks : smallRow s.1 ≠ true → s.2 ≠ [] → mass t < mass s

theorem tick_valid {s : State} (shape : DistinctNames s.1) (candidates : Budgeted s) :
    ValidTick s (tick s) := by
  rcases s with ⟨f,queue⟩
  by_cases short : smallRow f = true
  · rw [tick,ite_eq_left short]
    exact ⟨shape,candidates,Projects.refl f,le_rfl,.refl _,.refl _,fun off _ => (off short).elim⟩
  have wide := not_small_wide short
  cases queue with
  | nil =>
    rw [tick,ite_eq_right short]
    exact ⟨shape,candidates,Projects.refl f,le_rfl,.refl _,.refl _,fun _ off => (off rfl).elim⟩
  | cons p pending =>
    let hit := hitRows f p
    let rest := restRows f p
    have rowCount : hit.length + rest.length = f.length := by
      simpa [List.length_append] using (hit_rest_perm f p).length_eq
    rw [tick,ite_eq_right short]
    change ValidTick (f,p::pending) (match replacement hit p with
      | none => (f,pending)
      | some summary => (summary ++ rest,pending ++ wake hit summary))
    cases edit : replacement hit p with
    | none =>
      have noEdit : ¬ NarrowDegree f p := by
        rintro ⟨live,small⟩
        have count := hit_count f shape p
        change hit.length = _ at count
        have impossible : hit.length = 1 ∨ hit.length = 2 := by omega
        rcases hit with _ | ⟨r,_ | ⟨s,_ | ⟨t,ts⟩⟩⟩ <;> first
        | solve | simp at impossible
        | simp [replacement] at edit
      change ValidTick (f,p::pending) (f,pending)
      refine ⟨shape,?_,Projects.refl f,le_rfl,.refl _,
        (List.Sublist.cons p (List.Sublist.refl _)).subperm,?_⟩
      · intro x low
        rcases List.mem_cons.mp (candidates x low) with rfl | remains
        · exact (noEdit low).elim
        · exact remains
      · intro _ _
        simp [mass]
    | some summary =>
      let g : Formula := summary ++ rest
      let more := wake hit summary
      change ValidTick (f,p::pending) (g,pending ++ more)
      have literalSub := edit_names edit
      have charge := wake_charged (replacement_names edit)
      have both : (more ++ g.vars).Subperm f.vars := by
        have combine := charge.append (List.Subperm.refl rest.vars)
        have original : (hit.vars ++ rest.vars).Subperm f.vars := by
          rw [← vars_append]
          exact (vars_perm (hit_rest_perm f p)).subperm
        rw [vars_append]
        simpa only [List.append_assoc] using combine.trans original
      refine ⟨?_,?_,edit_projects shape wide edit,?_,literalSub,?_,?_⟩
      · intro r used
        rcases List.mem_append.mp used with added | kept
        · exact replacement_distinct edit r added
        · exact shape r (mem_restRows.mp kept).1
      · intro x low
        by_cases smaller : g.vars.count x < f.vars.count x
        · exact List.mem_append_right _ (wake_membership.mpr ((edit_counts p x).mp smaller))
        · have same : g.vars.count x = f.vars.count x :=
            Nat.le_antisymm ((List.subperm_iff_count.mp literalSub) x) (Nat.le_of_not_gt smaller)
          have was : NarrowDegree f x := by
            simpa only [NarrowDegree,← same] using low
          rcases List.mem_cons.mp (candidates x was) with rfl | remains
          · exact ((edit_omits edit) (List.count_pos_iff.mp low.1)).elim
          · exact List.mem_append_left _ remains
      · have smaller := replacement_strict edit
        simp only [g,List.length_append]
        omega
      · simp only [List.append_assoc]
        exact (List.Subperm.refl pending).append both |>.trans
          (List.Sublist.cons p (List.Sublist.refl _)).subperm
      · intro _ _
        have lt := both.length_le
        simp only [List.length_append] at lt
        simp only [mass,List.length_append,List.length_cons]
        omega

def Halt (s : State) : Prop := smallRow s.1 = true ∨ s.2 = []

private theorem halt_fixed {s : State} (halted : Halt s) : tick s = s := by
  rcases halted with short | empty
  · simp only [tick,short,ite_true]
  · simp only [tick,empty,ite_self]

structure ValidRun (f : Formula) (i : Nat) (s : State) : Prop where
  shape : DistinctNames s.1
  candidates : Budgeted s
  projects : Projects f s.1
  rows : s.1.length ≤ f.length
  literals : s.1.vars.Subperm f.vars
  work : (s.2 ++ s.1.vars).Subperm (f.distinctVars ++ f.vars)
  budget : ¬ Halt s → mass s + i ≤ fuel f

theorem rounds_valid (f : Formula) (shape : DistinctNames f) (i : Nat) :
    ValidRun f i (rounds f i) := by
  induction i with
  | zero =>
    refine ⟨shape,?_,Projects.refl f,le_rfl,.refl _,.refl _,fun _ => ?_⟩
    · intro v low
      exact CNF.mem_distinctVars.mpr (List.count_pos_iff.mp low.1)
    · exact (Nat.add_zero _).le
  | succ i ih =>
    rw [rounds,Function.iterate_succ_apply']
    change ValidRun f (i+1) (tick (rounds f i))
    have next := tick_valid ih.shape ih.candidates
    refine ⟨next.shape,next.candidates,ih.projects.trans next.projects next.literals.subset,
      next.rows.trans ih.rows,next.literals.trans ih.literals,next.work.trans ih.work,?_⟩
    intro live
    have active : ¬ Halt (rounds f i) := fun stop => live ((halt_fixed stop).symm ▸ stop)
    have smaller := next.shrinks (fun short => active (Or.inl short)) (fun empty => active (Or.inr empty))
    have budget := ih.budget active
    omega

theorem reaches_halt (f : Formula) (shape : DistinctNames f) : Halt (rounds f (fuel f)) := by
  classical
  by_contra live
  have budget := (rounds_valid f shape (fuel f)).budget live
  have positive : 0 < (rounds f (fuel f)).2.length :=
    Nat.pos_of_ne_zero (fun zero => live (Or.inr (List.eq_nil_of_length_eq_zero zero)))
  unfold mass at budget
  omega

theorem normalize_names (f : Formula) : (normalize f).vars.Sublist f.vars := by
  induction f with
  | nil => exact List.Sublist.refl _
  | cons r rest ih =>
    rw [normalize,List.flatMap_cons,vars_append,vars_cons]
    exact (clean_names r).append ih

theorem core_names (f : Formula) : (core f).vars.Subperm f.vars :=
  (rounds_valid (normalize f) (normalize_distinct f) _).literals.trans (normalize_names f).subperm

theorem core_projects (f : Formula) : Projects f (core f) := by
  have normalized : Projects f (normalize f) := by
    intro a
    constructor
    · exact fun yes => ⟨a,(normalize_exact a f).mp yes,fun _ _ => rfl⟩
    · rintro ⟨b,live,agrees⟩
      exact (CNF.evalNAE_congr agrees).symm.trans ((normalize_exact b f).mpr live)
  have invariant := rounds_valid (normalize f) (normalize_distinct f) (fuel (normalize f))
  exact normalized.trans invariant.projects invariant.literals.subset

theorem surviving_degree {f : Formula} (wide : smallRow (core f) ≠ true)
    {x : Nat} (live : x ∈ (core f).vars) : 3 ≤ (core f).vars.count x := by
  have invariant := rounds_valid (normalize f) (normalize_distinct f) (fuel (normalize f))
  have halted := reaches_halt (normalize f) (normalize_distinct f)
  have empty := halted.resolve_left wide
  by_contra h
  have low : NarrowDegree (core f) x := ⟨List.count_pos_iff.mpr live,by omega⟩
  have queued := invariant.candidates x low
  rw [empty] at queued
  exact List.not_mem_nil queued

theorem degree_two_reaches_terminal {f : Formula} (degree : ∀ x, f.vars.count x ≤ 2) :
    smallRow (core f) = true ∨ core f = [] := by
  by_cases short : smallRow (core f) = true
  · exact Or.inl short
  · refine Or.inr (List.eq_nil_iff_forall_not_mem.mpr fun r used => ?_)
    have width := not_small_wide short r used
    have nonempty : r ≠ [] := fun empty => by simp [empty] at width
    obtain ⟨l,member⟩ := List.exists_mem_of_ne_nil _ nonempty
    have live : l.1 ∈ (core f).vars := CNF.mem_vars.mpr ⟨r,used,l.2,member⟩
    have large := surviving_degree short live
    have cap := (List.subperm_iff_count.mp (core_names f) l.1).trans (degree l.1)
    omega

#print axioms wake_charged
#print axioms edit_projects
#print axioms tick_valid
#print axioms reaches_halt
#print axioms core_projects
#print axioms surviving_degree
#print axioms degree_two_reaches_terminal

end CanonicalResidual.NAE.LowOccurrence
