import ResidualImplicationDiscovery

/-! Interleave automatic implication factoring with the mixed pivot scan. -/
namespace CanonicalResidual.ImplicationDiscovery.Sweep

open Cslib.Logic.PL SharedImplication

abbrev State := Nat × CNF Nat

def tryGroup (s : State) : Option (CNF Nat) :=
  (pick s.2).elim none fun u =>
    (findCenter s).map fun z => output (plan (s.2,u) z)

def step (s : State) : CNF Nat :=
  match tryGroup s with
  | some g => g
  | none => JointPhaseSelection.step s.2

def advance (s : State) : State := (s.1,step s)

def stopped (s : State) : Prop := tryGroup s = none ∧ JointPhaseSelection.fixed s.2

private theorem chosen_plan {s : State} {u z : Nat} (group : pick s.2 = some u)
    (center : findCenter s = some z) :
    tryFactor (plan (s.2,u) z) = some (output (plan (s.2,u) z)) := by
  have unused : z ∉ s.2.vars := by
    have test := List.find?_some (p := fun v => !(s.2.vars.contains v)) center
    simpa using test
  have notIn : z ∉ (original (plan (s.2,u) z)).vars := by
    intro hz
    have mem : z ∈ (original (plan (s.2,u) z)).vars.toFinset := List.mem_toFinset.mpr hz
    rw [original_vars] at mem
    exact unused (List.mem_toFinset.mp mem)
  have free := (fresh_iff_original (plan (s.2,u) z)).mpr notIn
  obtain ⟨shape,gain⟩ := pick_spec group
  have c : complete (plan (s.2,u) z).2.1 = true := shape
  have g : saves (plan (s.2,u) z).2.1 = true := gain
  simp only [tryFactor,c,free,g,Bool.and_self,ite_true]

theorem tryGroup_spec {s : State} {g : CNF Nat} (h : tryGroup s = some g) :
    ∃ u z, pick s.2 = some u ∧ findCenter s = some z ∧ tryFactor (plan (s.2,u) z) = some g := by
  cases group : pick s.2 with
  | none => simp [tryGroup,group] at h
  | some u =>
    cases center : findCenter s with
    | none => simp [tryGroup,group,center] at h
    | some z =>
      have result : some (output (plan (s.2,u) z)) = some g := by simpa only [tryGroup,group,center,
        Option.elim_some,Option.map_some] using h
      exact ⟨u,z,rfl,rfl,(chosen_plan group center).trans result⟩

theorem tryGroup_projection {s : State} {g : CNF Nat} (h : tryGroup s = some g) :
    ∃ z, ∀ a : Nat → Bool, s.2.eval a = true ↔
      ∃ b : Bool, g.eval (Function.update a z b) = true := by
  obtain ⟨u,z,_,_,hit⟩ := tryGroup_spec h
  refine ⟨z,fun a => ?_⟩
  have exactResult := accepted_projection hit a
  rw [original_eval] at exactResult
  exact exactResult

theorem tryGroup_none {f current : CNF Nat} (bound : potential current ≤ potential f) :
    tryGroup (potential f,current) = none ↔ pick current = none := by
  cases group : pick current with
  | none => simp [tryGroup,group]
  | some u =>
    obtain ⟨z,center,_,_,_⟩ := findCenter_reserved f current bound
    simp [tryGroup,group,center]

theorem stopped_iff {f current : CNF Nat} (bound : potential current ≤ potential f) :
    stopped (potential f,current) ↔ pick current = none ∧ JointPhaseSelection.fixed current := by
  rw [stopped,tryGroup_none bound]

theorem stopped_advance {s : State} (h : stopped s) : advance s = s := by
  simp [advance,step,h.1,JointPhaseSelection.step_stops h.2]

theorem step_decreases {s : State} (h : ¬ stopped s) : potential (step s) < potential s.2 := by
  cases got : tryGroup s with
  | none =>
    have active : ¬ JointPhaseSelection.fixed s.2 := fun done => h ⟨got,done⟩
    simpa [step,got] using move_decreases (Or.inl ⟨active,rfl⟩ : Move s.2 (JointPhaseSelection.step s.2))
  | some g =>
    obtain ⟨u,z,_,_,hit⟩ := tryGroup_spec got
    have falls := (accepted_decreases hit).trans_eq (original_potential (s.2,u) z)
    simpa [step,got] using falls

theorem step_sat (s : State) : (step s).Satisfiable ↔ s.2.Satisfiable := by
  cases got : tryGroup s with
  | none =>
    have eq : step s = JointPhaseSelection.step s.2 := by simp [step,got]
    rw [eq]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨b,_,hb⟩ := (JointPhaseSelection.step_exact _ a).mp ha
      exact ⟨b,hb⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,(JointPhaseSelection.step_exact _ a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩
  | some g =>
    obtain ⟨z,project⟩ := tryGroup_projection got
    have eq : step s = g := by simp [step,got]
    rw [eq]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,(project a).mpr ⟨a z,by simpa only [Function.update_eq_self] using ha⟩⟩
    · rintro ⟨a,ha⟩
      obtain ⟨b,hb⟩ := (project a).mp ha
      exact ⟨_,hb⟩

theorem step_rows (s : State) : (step s).length ≤ s.2.length := by
  cases got : tryGroup s with
  | none => simpa [step,got] using JointPhaseSelection.step_rows s.2
  | some g =>
    obtain ⟨u,z,_,_,hit⟩ := tryGroup_spec got
    have less := (accepted_length hit).trans_eq (original_length (s.2,u) z)
    simpa [step,got] using less.le

theorem step_ancestry (f current : CNF Nat)
    (old : ∀ r ∈ current, r.Subperm (reserve f).flatten) :
    ∀ r ∈ step (potential f,current), r.Subperm (reserve f).flatten := by
  cases got : tryGroup (potential f,current) with
  | none => simpa [step,got] using JointPhaseSelection.step_row_subperm old
  | some g =>
    obtain ⟨u,z,_,freshName,hit⟩ := tryGroup_spec got
    have within : z ≤ potential f := Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some freshName))
    have new := accepted_ancestry hit (original_ancestry (current,u) z old)
      (reserve_contains within true) (reserve_contains within false)
    simpa [step,got] using new

def stateAt (f : CNF Nat) (k : Nat) : State := advance^[k] (potential f,f)

def prepare (f : CNF Nat) : CNF Nat := (stateAt f (potential f)).2

theorem state_succ (f : CNF Nat) (k : Nat) : stateAt f (k+1) = advance (stateAt f k) := by
  rw [stateAt,Function.iterate_succ_apply',stateAt]

theorem state_budget (f : CNF Nat) (k : Nat) : (stateAt f k).1 = potential f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state_succ]; exact ih

theorem state_rank (f : CNF Nat) (k : Nat) : potential (stateAt f k).2 ≤ potential f := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [state_succ]
    by_cases fixedAt : stopped (stateAt f k)
    · rw [stopped_advance fixedAt]
      exact ih
    · exact (step_decreases fixedAt).le.trans ih

theorem state_sat (f : CNF Nat) (k : Nat) : (stateAt f k).2.Satisfiable ↔ f.Satisfiable := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state_succ]; exact (step_sat (stateAt f k)).trans ih

private theorem iterate_stopped (n : Nat) (s : State) (fuel : potential s.2 ≤ n) :
    stopped (advance^[n] s) := by
  induction n generalizing s with
  | zero =>
    change stopped s
    by_contra anyStep
    have decrease := step_decreases anyStep
    omega
  | succ n ih =>
    by_cases done : stopped s
    · rwa [Function.iterate_fixed (stopped_advance done) (n+1)]
    · rw [Function.iterate_succ_apply]
      apply ih
      have less := step_decreases done
      change potential (step s) ≤ n
      omega

theorem prepare_fixed (f : CNF Nat) :
    pick (prepare f) = none ∧ JointPhaseSelection.fixed (prepare f) := by
  have halt := iterate_stopped (potential f) (potential f,f) le_rfl
  change stopped (stateAt f (potential f)) at halt
  have rebundle : stateAt f (potential f) = (potential f,prepare f) :=
    Prod.ext (state_budget f _) rfl
  rw [rebundle] at halt
  exact (stopped_iff (state_rank f _)).mp halt

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  state_sat f (potential f)

end CanonicalResidual.ImplicationDiscovery.Sweep

#print axioms CanonicalResidual.ImplicationDiscovery.Sweep.tryGroup_projection
#print axioms CanonicalResidual.ImplicationDiscovery.Sweep.prepare_fixed
#print axioms CanonicalResidual.ImplicationDiscovery.Sweep.prepare_sat
