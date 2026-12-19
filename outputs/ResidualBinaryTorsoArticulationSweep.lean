import ResidualBinaryTorsoArticulationContractionNative

/-! Find a productive shared name and contract its certified regions.
The loop skips discovery once a scan reports a fixed point. -/
namespace CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep

open Cslib.Logic.PL Cslib.Complexity

abbrev Selection := Nat × List Entry
abbrev State := Bool × CNF Nat

def offer (f : CNF Nat) (v : Nat) : Option Selection :=
  let groups := selected (f,v)
  if groups.isEmpty then none else some (v,groups)

def priority (f : CNF Nat) (v : Nat) : Nat := (TwoTerminal.localRows f [v]).length

def candidates (f : CNF Nat) : List Nat :=
  f.distinctVars.insertionSort (fun a b => priority f b ≤ priority f a)

def pick (f : CNF Nat) : Option Selection := (candidates f).findSome? (offer f)

def step (f : CNF Nat) : CNF Nat :=
  (pick f).elim f (fun chosen => replace ((f,chosen.1),chosen.2))

def tick (s : State) : State :=
  if s.1 then s
  else (pick s.2).elim (true,s.2) (fun chosen => (false,replace ((s.2,chosen.1),chosen.2)))

def run (f : CNF Nat) : CNF Nat := (tick^[f.distinctVars.length] (false,f)).2

theorem mem_candidates (f : CNF Nat) (v : Nat) :
    v ∈ candidates f ↔ v ∈ f.distinctVars :=
  (List.perm_insertionSort (fun a b => priority f b ≤ priority f a) f.distinctVars).mem_iff

theorem pick_none_iff (f : CNF Nat) :
    pick f = none ↔ ∀ v ∈ f.distinctVars,selected (f,v) = [] := by
  rw [pick,List.findSome?_eq_none_iff]
  simp only [mem_candidates]
  constructor <;> intro all v used
  · have no := all v used
    by_cases h : (selected (f,v)).isEmpty = true
    · exact List.isEmpty_iff.mp h
    · simp [offer,h] at no
  · have h := all v used
    simp [offer,h]

theorem pick_spec {f : CNF Nat} {p : Selection} (h : pick f = some p) :
    p.1 ∈ f.distinctVars ∧ p.2 = selected (f,p.1) ∧ p.2 ≠ [] := by
  obtain ⟨v,used,found⟩ := List.exists_of_findSome?_eq_some h
  by_cases null : (selected (f,v)).isEmpty = true
  · simp [offer,null] at found
  · have eq : (v,selected (f,v)) = p := by simpa [offer,null] using found
    subst p
    exact ⟨(mem_candidates f v).mp used,rfl,fun h => null (List.isEmpty_iff.mpr h)⟩

theorem step_of_pick {f : CNF Nat} {p : Selection} (h : pick f = some p) :
    step f = contract (f,p.1) := by
  have eq := (pick_spec h).2.1
  simp [step,h,contract,eq]

theorem step_fixed {f : CNF Nat} (h : pick f = none) : step f = f := by
  simp [step,h]

theorem step_decreases {f : CNF Nat} {p : Selection} (h : pick f = some p) :
    (step f).numVars < f.numVars := by
  obtain ⟨used,eq,work⟩ := pick_spec h
  rw [step_of_pick h]
  exact contract_decreases (CNF.mem_distinctVars.mp used) (eq ▸ work)

theorem step_vars (f : CNF Nat) : (step f).vars ⊆ f.vars := by
  cases h : pick f with
  | none => rw [step_fixed h]
  | some p =>
    rw [step_of_pick h]
    exact contract_vars (CNF.mem_distinctVars.mp (pick_spec h).1)

theorem step_rows (f : CNF Nat) : (step f).length ≤ f.length := by
  cases h : pick f with
  | none => rw [step_fixed h]
  | some p =>
    rw [step_of_pick h]
    exact contract_rows (f,p.1)

theorem step_width {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ step f,r.length ≤ 3 := by
  cases h : pick f with
  | none =>
    rw [step_fixed h]
    exact wide
  | some p =>
    rw [step_of_pick h]
    exact contract_width wide

theorem step_exact (f : CNF Nat) (a : Nat → Bool) :
    (step f).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∈ (step f).vars,b v = a v) ∧ f.eval b = true := by
  cases h : pick f with
  | none =>
    rw [step_fixed h]
    exact ⟨fun model => ⟨a,fun _ _ => rfl,model⟩,
      fun ⟨b,eq,model⟩ => (CNF.eval_congr eq).symm.trans model⟩
  | some p =>
    rw [step_of_pick h]
    constructor
    · intro model
      obtain ⟨b,eq,yes⟩ := (contract_exact (f,p.1) a).mp model
      exact ⟨b,fun v used => eq v (fun removed => contract_absent removed used),yes⟩
    · rintro ⟨b,eq,model⟩
      exact (CNF.eval_congr eq).symm.trans
        ((contract_exact (f,p.1) b).mpr ⟨b,fun _ _ => rfl,model⟩)

theorem tick_flag (s : State) (valid : s.1 = true → pick s.2 = none) :
    (tick s).1 = true → pick (tick s).2 = none := by
  rcases s with ⟨done,f⟩
  cases done
  · cases h : pick f <;> simp [tick,h]
  · simpa [tick] using valid

theorem tick_step (s : State) (valid : s.1 = true → pick s.2 = none) :
    (tick s).2 = step s.2 := by
  rcases s with ⟨done,f⟩
  cases done
  · cases h : pick f <;> simp [tick,step,h]
  · have h := valid rfl
    simp [tick,step,h]

theorem iterate_projection (f : CNF Nat) (k : Nat) :
    (tick^[k] (false,f)).2 = step^[k] f ∧
      ((tick^[k] (false,f)).1 = true → pick (tick^[k] (false,f)).2 = none) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨(tick_step _ ih.2).trans (congrArg step ih.1),tick_flag _ ih.2⟩

theorem run_projection (f : CNF Nat) : run f = step^[f.distinctVars.length] f :=
  (iterate_projection f f.distinctVars.length).1

theorem run_fixed (f : CNF Nat) : pick (run f) = none := by
  have bounded (n : Nat) (g : CNF Nat) (key : g.numVars ≤ n) : pick (step^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      cases h : pick g with
      | none => exact h
      | some p => have strict := step_decreases h; omega
    | succ n ih =>
      cases h : pick g with
      | none =>
        simpa only [Function.iterate_fixed (step_fixed h)] using h
      | some p =>
        have smaller := step_decreases h
        rw [Function.iterate_succ_apply]
        exact ih (step g) (by omega)
  rw [run_projection]
  exact bounded f.distinctVars.length f (by rw [CNF.length_distinctVars])

theorem iterate_exact (k : Nat) (f : CNF Nat) (a : Nat → Bool) :
    ((step^[k]) f).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∈ ((step^[k]) f).vars,b v = a v) ∧ f.eval b = true := by
  induction k generalizing f a with
  | zero =>
    exact ⟨fun yes => ⟨a,fun _ _ => rfl,yes⟩,
      fun ⟨b,eq,yes⟩ => (CNF.eval_congr eq).symm.trans yes⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro model
      obtain ⟨b,eq,yes⟩ := (step_exact ((step^[k]) f) a).mp model
      obtain ⟨c,agrees,witness⟩ := (ih f b).mp yes
      exact ⟨c,fun v used => (agrees v (step_vars _ used)).trans (eq v used),witness⟩
    · rintro ⟨b,eq,yes⟩
      have before := (ih f b).mpr ⟨b,fun _ _ => rfl,yes⟩
      exact (step_exact ((step^[k]) f) a).mpr ⟨b,eq,before⟩

theorem run_exact (f : CNF Nat) (a : Nat → Bool) :
    (run f).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∈ (run f).vars,b v = a v) ∧ f.eval b = true := by
  rw [run_projection]
  exact iterate_exact _ f a

theorem run_sat (f : CNF Nat) : (run f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (run_exact f a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨b,model⟩
    exact ⟨b,(run_exact f b).mpr ⟨b,fun _ _ => rfl,model⟩⟩

theorem run_width {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ run f,r.length ≤ 3 := by
  rw [run_projection]
  generalize f.distinctVars.length = k
  induction k with
  | zero => exact wide
  | succ k ih => rw [Function.iterate_succ_apply']; exact step_width ih

end CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep
