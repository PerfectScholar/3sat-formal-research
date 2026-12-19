import ResidualJointPivotResources
import ResidualWidthFreePivot
import ResidualTwoTerminalEquality

/-! At each round prefer a single pivot, and search all active pairs if there is none. -/
namespace CanonicalResidual.MixedPivot

open Cslib.Logic.PL

abbrev Ends := Nat × Nat

def pairTest (p : PairProjection.Input) : Bool :=
  (p.2.1 != p.2.2) && JointPivot.eligible p

def pickPair (f : CNF Nat) : Option Ends :=
  (TwoTerminal.endpointPairs f.distinctVars).find? fun b => pairTest (f,b)

def pairStep (f : CNF Nat) : CNF Nat :=
  (pickPair f).elim f (fun ends => JointPivot.output (f,ends))

def step (f : CNF Nat) : CNF Nat :=
  if (WidthFreePivot.pick f).isSome then WidthFreePivot.reduce f else pairStep f

def fixed (f : CNF Nat) : Prop := WidthFreePivot.pick f = none ∧ pickPair f = none

theorem pair_none (f : CNF Nat) : pickPair f = none ↔
    ∀ x ∈ f.vars, ∀ y ∈ f.vars, x ≠ y → JointPivot.eligible (f,(x,y)) = false := by
  rw [pickPair,List.find?_eq_none]
  constructor
  · intro stopped x hx y hy apart
    have found : (x,y) ∈ TwoTerminal.endpointPairs f.distinctVars := by
      simp [TwoTerminal.endpointPairs,List.mem_flatMap,CNF.mem_distinctVars,hx,hy]
    simpa [pairTest,apart] using stopped (x,y) found
  · intro stopped ends seen
    obtain ⟨x,y⟩ := ends
    have active : x ∈ f.vars ∧ y ∈ f.vars := by
      simpa [TwoTerminal.endpointPairs,List.mem_flatMap,CNF.mem_distinctVars] using seen
    by_cases eq : x = y
    · simp [pairTest,eq]
    · simp [pairTest,stopped x active.1 y active.2 eq]

theorem picked_pair {f : CNF Nat} {b : Ends} (hit : pickPair f = some b) :
    b.1 ∈ f.vars ∧ b.2 ∈ f.vars ∧ b.1 ≠ b.2 ∧ JointPivot.eligible (f,b) = true := by
  have seen := List.mem_of_find?_eq_some hit
  have tested := List.find?_some (p := fun b => pairTest (f,b)) hit
  rcases b with ⟨x,y⟩
  have active : x ∈ f.vars ∧ y ∈ f.vars := by
    simpa [TwoTerminal.endpointPairs,List.mem_flatMap,CNF.mem_distinctVars] using seen
  have good : x ≠ y ∧ JointPivot.eligible (f,(x,y)) = true := by
    simpa [pairTest,Bool.and_eq_true] using tested
  exact ⟨active.1,active.2,good.1,good.2⟩

theorem step_stops {f : CNF Nat} (done : fixed f) : step f = f := by
  simp [step,pairStep,done.1,done.2]

theorem step_rows (f : CNF Nat) : (step f).length ≤ f.length := by
  cases hs : WidthFreePivot.pick f with
  | some v => simpa [step,hs] using WidthFreePivot.reduce_rows f
  | none =>
    cases hp : pickPair f with
    | none => simp [step,hs,pairStep,hp]
    | some b => simpa [step,hs,pairStep,hp] using JointPivot.output_rows (p := (f,b)) (picked_pair hp).2.2.2

theorem step_row_subperm {initial f : CNF Nat} (rows : ∀ r ∈ f, r.Subperm initial.flatten) :
    ∀ r ∈ step f, r.Subperm initial.flatten := by
  cases hs : WidthFreePivot.pick f with
  | some v => simpa [step,hs] using WidthFreePivot.reduce_row_subperm rows
  | none =>
    cases hp : pickPair f with
    | none => simpa [step,hs,pairStep,hp] using rows
    | some b => simpa [step,hs,pairStep,hp] using fun _ hr => JointPivot.output_row_subperm (p := (f,b)) rows hr

private theorem pair_vars {p : PairProjection.Input} {v : Nat} (hv : v ∈ (JointPivot.output p).vars) :
    v ∈ p.1.vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨source,left,right⟩ := JointPivot.output_literals p (List.mem_flatten.mpr ⟨r,hr,hl⟩)
  obtain ⟨s,hs,hit⟩ := List.mem_flatten.mp source
  exact ⟨CNF.mem_vars.mpr ⟨s,hs,b,hit⟩,left,right⟩

theorem step_vars (f : CNF Nat) : (step f).vars ⊆ f.vars := by
  cases hs : WidthFreePivot.pick f with
  | some v => simpa [step,hs] using WidthFreePivot.reduce_vars f
  | none =>
    cases hp : pickPair f with
    | none => simp [step,hs,pairStep,hp]
    | some b =>
      rw [step,hs]
      change (pairStep f).vars ⊆ f.vars
      rw [pairStep,hp,Option.elim_some]
      exact fun _ hv => (pair_vars hv).1

theorem step_decreases {f : CNF Nat} (running : ¬ fixed f) :
    (step f).vars.toFinset.card < f.vars.toFinset.card := by
  cases hs : WidthFreePivot.pick f with
  | some v => simpa [step,hs] using WidthFreePivot.reduce_name_count hs
  | none =>
    cases hp : pickPair f with
    | none => exact (running ⟨hs,hp⟩).elim
    | some b =>
      obtain ⟨left,right,apart,_⟩ := picked_pair hp
      have drop := JointPivot.removes_two_active (f,b) apart left right
      simp only [step,hs,Option.isSome_none,Bool.false_eq_true,ite_false,pairStep,hp,Option.elim_some]
      change (JointPivot.output (f,b)).vars.toFinset.card + 2 ≤ f.vars.toFinset.card at drop
      omega

theorem step_exact (f : CNF Nat) (a : Nat → Bool) :
    (step f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∈ (step f).vars, b v = a v) ∧ f.eval b = true := by
  cases hs : WidthFreePivot.pick f with
  | some v => simpa [step,hs] using WidthFreePivot.reduce_exact f a
  | none =>
    cases hp : pickPair f with
    | none =>
      rw [step_stops ⟨hs,hp⟩]
      exact ⟨fun model => ⟨a,fun _ _ => rfl,model⟩,
        fun ⟨_,agree,model⟩ => (CNF.eval_congr agree).symm.trans model⟩
    | some ends =>
      simp only [step,hs,Option.isSome_none,Bool.false_eq_true,ite_false,pairStep,hp,Option.elim_some]
      constructor
      · intro good
        obtain ⟨b,agrees,model⟩ := (JointPivot.output_exact (f,ends) a).mp good
        exact ⟨b,fun v hv => agrees v (pair_vars hv).2.1 (pair_vars hv).2.2,model⟩
      · rintro ⟨b,agrees,model⟩
        have good := (JointPivot.output_exact (f,ends) b).mpr ⟨b,fun _ _ _ => rfl,model⟩
        exact (CNF.eval_congr agrees).symm.trans good

def prepare (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

private theorem iterate_fixed (n : Nat) (f : CNF Nat) (enough : f.vars.toFinset.card ≤ n) :
    fixed (step^[n] f) := by
  induction n generalizing f with
  | zero =>
    change fixed f
    by_contra notFixed
    have := step_decreases notFixed
    omega
  | succ n ih =>
    by_cases isFixed : fixed f
    · rw [Function.iterate_fixed (step_stops isFixed) (n+1)]
      exact isFixed
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have := step_decreases isFixed; omega)

theorem prepare_fixed (f : CNF Nat) : fixed (prepare f) := by
  apply iterate_fixed
  exact (CNF.length_distinctVars f).ge

theorem prepare_vars (f : CNF Nat) : (prepare f).vars ⊆ f.vars := by
  unfold prepare
  generalize f.distinctVars.length = n
  induction n with
  | zero => exact fun _ hv => hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hv => ih (step_vars _ hv)

theorem prepare_exact (f : CNF Nat) (a : Nat → Bool) :
    (prepare f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∈ (prepare f).vars, b v = a v) ∧ f.eval b = true := by
  unfold prepare
  generalize f.distinctVars.length = n
  induction n generalizing a with
  | zero =>
    exact ⟨fun model => ⟨a,fun _ _ => rfl,model⟩,fun ⟨_,agree,model⟩ => (CNF.eval_congr agree).symm.trans model⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let g := step^[n] f
    constructor
    · intro model
      obtain ⟨y,ya,hy⟩ := (step_exact g a).mp model
      obtain ⟨w,wy,hw⟩ := (ih y).mp hy
      exact ⟨w,fun v hv => (wy v (step_vars g hv)).trans (ya v hv),hw⟩
    · rintro ⟨w,agree,model⟩
      have good : g.eval w = true := (ih w).mpr ⟨w,fun _ _ => rfl,model⟩
      exact (step_exact g a).mpr ⟨w,agree,good⟩

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨w,_,good⟩ := (prepare_exact f a).mp model
    exact ⟨w,good⟩
  · rintro ⟨w,good⟩
    exact ⟨w,(prepare_exact f w).mpr ⟨w,fun _ _ => rfl,good⟩⟩

end CanonicalResidual.MixedPivot

#print axioms CanonicalResidual.MixedPivot.prepare_fixed
#print axioms CanonicalResidual.MixedPivot.prepare_exact
