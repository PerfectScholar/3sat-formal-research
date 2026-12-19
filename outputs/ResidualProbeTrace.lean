import CslibFrontier.Logics.Propositional.CNF.UnitPropagation

/-! Refutations with a bound on the number of decisions on each path. -/
namespace CanonicalResidual.Probe

open Cslib.Logic.PL

inductive Trace : Nat → CNF Nat → Prop
  | empty {k f} : [] ∈ f → Trace k f
  | unit {k f} (l : Literal Nat) : [l] ∈ f → Trace k (f.restrict l.1 l.2) → Trace k f
  | split {k f} (v : Nat) :
      Trace k (f.restrict v false) → Trace k (f.restrict v true) → Trace (k+1) f

theorem restrict_mono {f g : CNF Nat} (sub : f ⊆ g) (v : Nat) (b : Bool) :
    f.restrict v b ⊆ g.restrict v b := by
  rintro r hr
  obtain ⟨q,hq,miss,same⟩ := CNF.mem_restrict.mp hr
  exact CNF.mem_restrict.mpr ⟨q,sub hq,miss,same⟩

theorem restrict_comm (f : CNF Nat) {v w : Nat} (different : v ≠ w) (b c : Bool) :
    (f.restrict v b).restrict w c = (f.restrict w c).restrict v b := by
  have pass (r : Clause Nat) : (w,c) ∉ r.filter (· ≠ (v,!b)) ↔ (w,c) ∉ r := by
    simp [different.symm]
  have pass' (r : Clause Nat) : (v,b) ∉ r.filter (· ≠ (w,!c)) ↔ (v,b) ∉ r := by
    simp [different]
  simp only [CNF.restrict,List.filter_map,List.map_map,List.filter_filter,Function.comp_def,
    pass,pass',Bool.and_comm]

theorem Trace.mono {k : Nat} {f g : CNF Nat} (h : Trace k f) (sub : f ⊆ g) : Trace k g := by
  induction h generalizing g with
  | empty found => exact .empty (sub found)
  | unit l found _ ih => exact .unit l (sub found) (ih (restrict_mono sub _ _))
  | split v _ _ ih0 ih1 => exact .split v (ih0 (restrict_mono sub _ _)) (ih1 (restrict_mono sub _ _))

theorem Trace.more {k : Nat} {f : CNF Nat} (h : Trace k f) : Trace (k+1) f := by
  induction h with
  | empty found => exact .empty found
  | unit l found _ ih => exact .unit l found ih
  | split v _ _ ih0 ih1 => exact .split v ih0 ih1

theorem Trace.unsat {k : Nat} {f : CNF Nat} (h : Trace k f) : ¬ f.Satisfiable := by
  induction h with
  | empty found =>
    rintro ⟨a,model⟩
    have impossible := (CNF.eval_eq_true_iff ..).mp model [] found
    simp at impossible
  | unit l found _ ih => exact fun sat => ih ((CNF.satisfiable_restrict_of_mem_singleton found).mpr sat)
  | split v _ _ ih0 ih1 =>
    intro sat
    rcases (CNF.satisfiable_iff_restrict _ v).mp sat with yes | yes
    · exact ih0 yes
    · exact ih1 yes

theorem Trace.restrict {k : Nat} {f : CNF Nat} (h : Trace k f) (v : Nat) (b : Bool) :
    Trace k (f.restrict v b) := by
  induction h with
  | empty found => exact .empty (CNF.mem_restrict.mpr ⟨[],found,by simp,rfl⟩)
  | @unit k f l found rest ih =>
    by_cases eq : l.1 = v
    · obtain ⟨w,c⟩ := l
      change w = v at eq
      subst w
      cases c <;> cases b
      · exact rest
      · exact .empty (CNF.mem_restrict.mpr ⟨_,found,by simp,by simp⟩)
      · exact .empty (CNF.mem_restrict.mpr ⟨_,found,by simp,by simp⟩)
      · exact rest
    · have live : [l] ∈ f.restrict v b := by
        have miss (c : Bool) : l ≠ (v,c) := fun same => eq (congrArg Prod.fst same)
        exact CNF.mem_restrict.mpr ⟨_,found,by simp [Ne.symm (miss b)],by simp [miss]⟩
      apply Trace.unit l live
      rw [restrict_comm f (Ne.symm eq)]
      exact ih
  | @split k f w no yes ih0 ih1 =>
    by_cases eq : w = v
    · subst w
      cases b
      · exact no.more
      · exact yes.more
    · apply Trace.split w
      · rw [restrict_comm f (Ne.symm eq)]
        exact ih0
      · rw [restrict_comm f (Ne.symm eq)]
        exact ih1

theorem Trace.restrictList {k : Nat} {f : CNF Nat} (h : Trace k f) (path : List (Literal Nat)) :
    Trace k (f.restrictList path) := by
  induction path generalizing f with
  | nil => exact h
  | cons l rest ih => exact ih (h.restrict l.1 l.2)

def emptyRow (f : CNF Nat) : Bool := f.any List.isEmpty

theorem emptyRow_iff (f : CNF Nat) : emptyRow f = true ↔ [] ∈ f := by
  simp [emptyRow,List.any_eq_true]

def scan : Nat → CNF Nat → Bool
  | 0, f => emptyRow f.unitPropagate
  | k+1, f =>
    let g := f.unitPropagate
    emptyRow g || g.distinctVars.any (fun v =>
      scan k (g.restrict v false) && scan k (g.restrict v true))

private theorem Trace.of_iterations {k : Nat} (fuel : Nat) (f : CNF Nat)
    (h : Trace k (CNF.unitPropagateWithTrailAux fuel f).2) : Trace k f := by
  induction fuel generalizing f with
  | zero => exact h
  | succ n ih =>
    cases found : f.findUnit? with
    | none => simpa only [CNF.unitPropagateWithTrailAux,found] using h
    | some l =>
      apply Trace.unit l (CNF.mem_of_findUnit?_eq_some found)
      exact ih _ (by simpa only [CNF.unitPropagateWithTrailAux,found] using h)

private theorem Trace.of_units {k : Nat} (f : CNF Nat) (h : Trace k f.unitPropagate) : Trace k f :=
  Trace.of_iterations f.length f h

theorem scan_trace (k : Nat) (f : CNF Nat) (h : scan k f = true) : Trace k f := by
  induction k generalizing f with
  | zero => exact Trace.of_units f (.empty ((emptyRow_iff _).mp h))
  | succ k ih =>
    apply Trace.of_units
    simp only [scan,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
    rcases h with empty | ⟨v,_,left,right⟩
    · exact .empty ((emptyRow_iff _).mp empty)
    · exact .split v (ih _ left) (ih _ right)

private theorem hasName_of_unsat {f : CNF Nat} (no : ¬ f.Satisfiable)
    (nonemptyRows : [] ∉ f) : ∃ v, v ∈ f.distinctVars := by
  by_contra bad
  apply no
  refine ⟨fun _ => false,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨⟨v,b⟩,hl⟩ := List.exists_mem_of_ne_nil _ (fun same => nonemptyRows (same ▸ hr))
  exact (bad ⟨v,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩)⟩).elim

theorem trace_scan (k : Nat) (f : CNF Nat) (h : Trace k f) : scan k f = true := by
  induction k generalizing f with
  | zero =>
    have r : Trace 0 f.unitPropagate := (CNF.unitPropagate_eq_restrictList f).symm ▸ h.restrictList f.unitTrail
    cases r with
    | empty found => exact (emptyRow_iff _).mpr found
    | unit l found next =>
      exact ((CNF.findUnit?_eq_none_iff.mp (CNF.findUnit?_unitPropagate f)) [l] found (by simp)).elim
  | succ k ih =>
    let g := f.unitPropagate
    have r : Trace (k+1) g := by
      dsimp only [g]
      rw [CNF.unitPropagate_eq_restrictList]
      exact h.restrictList f.unitTrail
    simp only [scan,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true]
    by_cases empty : [] ∈ g
    · exact Or.inl ((emptyRow_iff _).mpr empty)
    · right
      have live := hasName_of_unsat r.unsat empty
      cases r with
      | empty found => exact (empty found).elim
      | unit l found next =>
        exact ((CNF.findUnit?_eq_none_iff.mp (CNF.findUnit?_unitPropagate f)) [l] found (by simp)).elim
      | split v no yes =>
        by_cases used : v ∈ g.vars
        · exact ⟨v,CNF.mem_distinctVars.mpr used,ih _ no,ih _ yes⟩
        · obtain ⟨w,hw⟩ := live
          rw [CNF.restrict_eq_self_of_notMem_vars used] at no
          exact ⟨w,hw,ih _ (no.restrict w false),ih _ (no.restrict w true)⟩

theorem scan_iff (k : Nat) (f : CNF Nat) : scan k f = true ↔ Trace k f :=
  ⟨scan_trace k f,trace_scan k f⟩

theorem scan_sound {k : Nat} {f : CNF Nat} (h : scan k f = true) : ¬ f.Satisfiable :=
  ((scan_iff k f).mp h).unsat

theorem Trace.increase {k cap : Nat} {f : CNF Nat} (h : Trace k f) (within : k ≤ cap) :
    Trace cap f := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le within
  clear within
  induction extra with
  | zero => exact h
  | succ _ ih => exact ih.more

theorem trace_of_unsat (f : CNF Nat) (no : ¬ f.Satisfiable) : Trace f.numVars f := by
  induction count : f.numVars using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases empty : [] ∈ f
    · exact .empty empty
    obtain ⟨v,live⟩ := hasName_of_unsat no empty
    have lt (b : Bool) : (f.restrict v b).numVars < n :=
      count ▸ CNF.numVars_restrict_lt (CNF.mem_distinctVars.mp live)
    have next (b : Bool) : ¬ (f.restrict v b).Satisfiable := by
      intro yes
      apply no
      apply (CNF.satisfiable_iff_restrict f v).mpr
      cases b
      · exact Or.inl yes
      · exact Or.inr yes
    cases n with
    | zero => exact (Nat.not_lt_zero _ (lt false)).elim
    | succ k =>
      apply Trace.split v
      · exact (ih _ (lt false) _ (next false) rfl).increase (Nat.le_of_lt_succ (lt false))
      · exact (ih _ (lt true) _ (next true) rfl).increase (Nat.le_of_lt_succ (lt true))

/-- A depth equal to the number of occurring variables suffices for every rejection. -/
theorem scan_numVars_iff (f : CNF Nat) : scan f.numVars f = true ↔ ¬ f.Satisfiable :=
  ⟨scan_sound,fun no => trace_scan _ _ (trace_of_unsat f no)⟩

end CanonicalResidual.Probe

#print axioms CanonicalResidual.Probe.Trace.restrict
#print axioms CanonicalResidual.Probe.scan_iff
#print axioms CanonicalResidual.Probe.scan_numVars_iff
