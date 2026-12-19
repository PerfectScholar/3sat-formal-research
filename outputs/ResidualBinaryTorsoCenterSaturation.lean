import ResidualBinaryTorsoCenterBinaryGuardNative

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation

open Cslib.Logic.PL Cslib.Complexity
open CenterContraction (hasGuard)

def merge (q : Query) : CNF Nat := q.1.flatMap (output q.2 q.2.1)

theorem merge_names (q : Query) (live : q.2.1 ∈ q.1.vars) (sep : q.2.1 ≠ q.2.2)
    {v : Nat} (h : v ∈ (merge q).vars) : v ∈ q.1.vars ∧ v ≠ q.2.2 := by
  obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp h
  obtain ⟨r,hr,emit⟩ := List.mem_flatMap.mp hc
  rcases output_literal emit hl with atRoot | ⟨hit,_,off⟩
  · change v = q.2.1 at atRoot
    exact ⟨atRoot ▸ live,atRoot ▸ sep⟩
  · exact ⟨CNF.mem_vars.mpr ⟨r,hr,b,hit⟩,off⟩

theorem merge_decreases (q : Query) (live : q.2.1 ∈ q.1.vars) (gone : q.2.2 ∈ q.1.vars)
    (sep : q.2.1 ≠ q.2.2) : (merge q).numVars < q.1.numVars := by
  have sub : (merge q).vars.toFinset ⊆ q.1.vars.toFinset :=
    fun _ h => List.mem_toFinset.mpr (merge_names q live sep (List.mem_toFinset.mp h)).1
  have strict : (merge q).vars.toFinset ⊂ q.1.vars.toFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => ?_⟩
    have before : q.2.2 ∈ q.1.vars.toFinset := List.mem_toFinset.mpr gone
    exact (merge_names q live sep (List.mem_toFinset.mp (e.symm ▸ before))).2 rfl
  exact Finset.card_lt_card strict

theorem merge_width (q : Query) {k : Nat} (wide : ∀ r ∈ q.1,r.length ≤ k) :
    ∀ r ∈ merge q,r.length ≤ k := by
  intro r hr
  obtain ⟨c,hc,emit⟩ := List.mem_flatMap.mp hr
  exact (output_width q.2 q.2.1 emit).trans (wide c hc)

theorem merge_rows (q : Query) : (merge q).length ≤ q.1.length := by
  have go (f : CNF Nat) : (f.flatMap (output q.2 q.2.1)).length ≤ f.length := by
    induction f with
    | nil => rfl
    | cons r rs ih =>
      simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_comm] using
        Nat.add_le_add ih (one_output q.2 q.2.1 r)
  exact go q.1

theorem merge_exact (q : Query) (live : q.2.1 ∈ q.1.vars) (sep : q.2.1 ≠ q.2.2)
    (opposite : ∀ a, q.1.eval a = true → a q.2.1 ≠ a q.2.2) (a : Nat → Bool) :
    (merge q).eval a = true ↔ ∃ b, (∀ v ∈ (merge q).vars,b v = a v) ∧ q.1.eval b = true := by
  have same (b : Nat → Bool) := flatMap_output_eval q q.2.1 sep b
  constructor
  · intro model
    refine ⟨assign q.2 (a q.2.1) a,?_,(same a).symm.trans model⟩
    intro v hv
    have outside := (merge_names q live sep hv).2
    by_cases x : v = q.2.1
    · simp [assign,x]
    · simp [assign,x,outside]
  · rintro ⟨b,agrees,model⟩
    have sign : b q.2.2 = !b q.2.1 := by
      have ne := opposite b model
      cases x : b q.2.1 <;> cases y : b q.2.2 <;> simp_all
    have fixed (v : Nat) (_ : v ∈ q.1.vars) : assign q.2 (b q.2.1) b v = b v := by
      by_cases x : v = q.2.1
      · simp [assign,x]
      · by_cases y : v = q.2.2
        · simp [assign,y,Ne.symm sep,sign]
        · simp [assign,x,y]
    exact (CNF.eval_congr agrees).symm.trans ((same b).trans ((CNF.eval_congr fixed).trans model))

def certified (d : BinaryGuard.Prepared) (p : Pins) : Bool :=
  decide (p.1 < p.2) && (BinaryGuard.excludesEqual d.2 p || hasGuard (d.1,p) || hasGuard (d.1,(p.2,p.1)))

def scan (d : BinaryGuard.Prepared) : Option Pins := (candidates d.1).find? (certified d)

def pick (f : CNF Nat) : Option Pins := scan (BinaryGuard.prepare f)

theorem certified_exact (f : CNF Nat) (p : Pins) (h : certified (BinaryGuard.prepare f) p = true) :
    p.1 < p.2 ∧ ∀ a, f.eval a = true → a p.1 ≠ a p.2 := by
  obtain ⟨order,binaryOrGuard⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true order,?_⟩
  rcases Bool.or_eq_true_iff.mp binaryOrGuard with forward | backward
  · rcases Bool.or_eq_true_iff.mp forward with binary | raw
    · exact BinaryGuard.excludes_equal_sound (f := f) (p := p) binary
    · exact guard_forces_opposite (q := (f,p)) raw
  · exact fun a model => Ne.symm (guard_forces_opposite (q := (f,(p.2,p.1))) backward a model)

theorem pick_spec {f : CNF Nat} {p : Pins} (h : pick f = some p) :
    (p.1 ∈ f.vars ∧ p.2 ∈ f.vars) ∧ p.1 < p.2 ∧ ∀ a, f.eval a = true → a p.1 ≠ a p.2 := by
  change (candidates f).find? (certified (BinaryGuard.prepare f)) = some p at h
  obtain ⟨left,right⟩ := mem_candidates.mp (List.mem_of_find?_eq_some h)
  exact ⟨⟨CNF.mem_distinctVars.mp left,CNF.mem_distinctVars.mp right⟩,
    certified_exact f p (List.find?_some h)⟩

theorem pick_none_iff (f : CNF Nat) : pick f = none ↔
    ∀ p ∈ candidates f, certified (BinaryGuard.prepare f) p = false := by
  change (candidates f).find? (certified (BinaryGuard.prepare f)) = none ↔ _
  simp only [List.find?_eq_none,Bool.eq_false_iff]

def step (f : CNF Nat) : CNF Nat := (pick f).elim f (fun p => merge (f,p))

theorem step_fixed {f : CNF Nat} (h : pick f = none) : step f = f := by simp [step,h]

theorem step_decreases {f : CNF Nat} {p : Pins} (h : pick f = some p) : (step f).numVars < f.numVars := by
  obtain ⟨⟨left,right⟩,order,_⟩ := pick_spec h
  simpa [step,h] using merge_decreases (f,p) left right (Nat.ne_of_lt order)

theorem step_vars (f : CNF Nat) : (step f).vars ⊆ f.vars := by
  cases found : pick f with
  | none => rw [step_fixed found]
  | some p =>
    obtain ⟨⟨live,_⟩,order,_⟩ := pick_spec found
    rw [step,found,Option.elim_some]
    exact fun _ h => (merge_names (f,p) live (Nat.ne_of_lt order) h).1

theorem step_width {f : CNF Nat} {k : Nat} (wide : ∀ r ∈ f,r.length ≤ k) :
    ∀ r ∈ step f,r.length ≤ k := by
  cases h : pick f with
  | none => simpa [step,h] using wide
  | some p => simpa [step,h] using merge_width (f,p) wide

theorem step_exact (f : CNF Nat) (a : Nat → Bool) :
    (step f).eval a = true ↔ ∃ b, (∀ v ∈ (step f).vars,b v = a v) ∧ f.eval b = true := by
  cases h : pick f with
  | none =>
    rw [step_fixed h]
    exact ⟨fun yes => ⟨a,fun _ _ => rfl,yes⟩,fun ⟨b,agree,model⟩ => (CNF.eval_congr agree).symm.trans model⟩
  | some p =>
    obtain ⟨⟨live,_⟩,order,opposite⟩ := pick_spec h
    simpa [step,h] using merge_exact (f,p) live (Nat.ne_of_lt order) opposite a

abbrev State := Bool × CNF Nat

def tick (s : State) : State :=
  if s.1 then s else (pick s.2).elim (true,s.2) (fun p => (false,merge (s.2,p)))

def run (f : CNF Nat) : CNF Nat := (tick^[f.distinctVars.length] (false,f)).2

theorem tick_projection (s : State) (stop : s.1 = true → pick s.2 = none) :
    (tick s).2 = step s.2 ∧ ((tick s).1 = true → pick (tick s).2 = none) := by
  rcases s with ⟨done,f⟩
  cases done
  · cases h : pick f <;> simp [tick,step,h]
  · have h := stop rfl
    simp [tick,step,h]

theorem iterate_projection (f : CNF Nat) (k : Nat) :
    (tick^[k] (false,f)).2 = step^[k] f ∧
      ((tick^[k] (false,f)).1 = true → pick (tick^[k] (false,f)).2 = none) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have next := tick_projection _ ih.2
    exact ⟨next.1.trans (congrArg step ih.1),next.2⟩

theorem run_projection (f : CNF Nat) : run f = step^[f.distinctVars.length] f :=
  (iterate_projection f f.distinctVars.length).1

theorem run_fixed (f : CNF Nat) : pick (run f) = none := by
  have bound (n : Nat) (g : CNF Nat) (size : g.numVars ≤ n) : pick (step^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      cases h : pick g with
      | none => exact h
      | some p => have drop := step_decreases h; omega
    | succ n ih =>
      cases h : pick g with
      | none => simpa only [Function.iterate_fixed (step_fixed h)] using h
      | some p =>
        have drop := step_decreases h
        rw [Function.iterate_succ_apply]
        exact ih (step g) (by omega)
  rw [run_projection]
  exact bound f.distinctVars.length f (by rw [CNF.length_distinctVars])

theorem iterate_exact (k : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (step^[k] f).eval a = true ↔ ∃ b, (∀ v ∈ (step^[k] f).vars,b v = a v) ∧ f.eval b = true := by
  induction k generalizing a with
  | zero =>
    exact ⟨fun yes => ⟨a,fun _ _ => rfl,yes⟩,fun ⟨b,agrees,model⟩ => (CNF.eval_congr agrees).symm.trans model⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro yes
      obtain ⟨b,ab,model⟩ := (step_exact _ a).mp yes
      obtain ⟨c,bc,source⟩ := (ih b).mp model
      exact ⟨c,fun v used => (bc v (step_vars _ used)).trans (ab v used),source⟩
    · rintro ⟨b,eq,model⟩
      exact (step_exact _ a).mpr ⟨b,eq,(ih b).mpr ⟨b,fun _ _ => rfl,model⟩⟩

theorem run_exact (f : CNF Nat) (a : Nat → Bool) :
    (run f).eval a = true ↔ ∃ b, (∀ v ∈ (run f).vars,b v = a v) ∧ f.eval b = true := by
  rw [run_projection]
  exact iterate_exact _ f a

theorem run_sat (f : CNF Nat) : (run f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (run_exact f a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(run_exact f a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem run_width {f : CNF Nat} {k : Nat} (wide : ∀ r ∈ f,r.length ≤ k) :
    ∀ r ∈ run f,r.length ≤ k := by
  rw [run_projection]
  generalize f.distinctVars.length = n
  induction n with
  | zero => exact wide
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_width ih

def solve (f : CNF Nat) : Option Bool :=
  (Articulation.Contraction.Sweep.solve (run f)).orElse (fun _ => BinaryGuard.solve f)

theorem solve_exact {f : CNF Nat} {b : Bool} (h : solve f = some b) : b = true ↔ f.Satisfiable :=
  Mixed.orElse_sound (fun _ hit => (Articulation.Contraction.Sweep.solve_exact hit).trans (run_sat f))
    (fun _ => BinaryGuard.solve_exact) h

theorem solve_retains {f : CNF Nat} {b : Bool} (h : BinaryGuard.solve f = some b) : solve f = some b := by
  cases new : Articulation.Contraction.Sweep.solve (run f) with
  | none => simpa [solve,new] using h
  | some a =>
    have same := Bool.eq_iff_iff.mpr (((Articulation.Contraction.Sweep.solve_exact new).trans (run_sat f)).trans
      (BinaryGuard.solve_exact h).symm)
    simp [solve,new,same]

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation
