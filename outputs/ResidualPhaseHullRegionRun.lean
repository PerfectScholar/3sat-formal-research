import ResidualPhaseHullRegion

namespace CanonicalResidual.ProjectionWidth.HullRegion

open Cslib.Logic.PL Cslib.Complexity

def offers (f : CNF Nat) : List (Option (CNF Nat)) :=
  (TwoTerminal.candidates f.distinctVars.length f).map (attempt f)

def detect (f : CNF Nat) : Option (CNF Nat) :=
  ((offers f).find? Option.isSome).join

theorem offers_count (f : CNF Nat) : (offers f).length = f.numVars ^ 3 := by
  rw [offers,List.length_map,TwoTerminal.candidates_length]

theorem detect_spec {f out : CNF Nat} (hit : detect f = some out) :
    ∃ q ∈ TwoTerminal.candidates f.distinctVars.length f, attempt f q = some out := by
  unfold detect at hit
  cases h : (offers f).find? Option.isSome with
  | none => simp [h] at hit
  | some a =>
    have entry : a ∈ offers f := List.mem_of_find?_eq_some h
    have eq : a = some out := by simpa [h] using hit
    exact List.mem_map.mp (eq ▸ entry)

theorem detect_complete {f out : CNF Nat} {q : TwoTerminal.Region}
    (listed : q ∈ TwoTerminal.candidates f.distinctVars.length f) (hit : attempt f q = some out) :
    (detect f).isSome = true := by
  unfold detect
  cases h : (offers f).find? Option.isSome with
  | none =>
    have used : some out ∈ offers f := hit ▸ List.mem_map_of_mem (f := attempt f) listed
    exact ((List.find?_eq_none.mp h) _ used rfl).elim
  | some a =>
    have ok : a.isSome = true := List.find?_some (p := Option.isSome) h
    simpa only [h,Option.join_some] using ok

def step (f : CNF Nat) : CNF Nat := (detect f).getD f

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases h : detect f with
  | none => simp [step,h]
  | some g =>
    obtain ⟨_,_,accepted⟩ := detect_spec h
    simpa only [step,h,Option.getD_some] using attempt_sat accepted

theorem step_bits (f : CNF Nat) : (encCNF (step f)).length ≤ (encCNF f).length := by
  cases h : detect f with
  | none => simp [step,h]
  | some g =>
    obtain ⟨_,_,accepted⟩ := detect_spec h
    simpa only [step,h,Option.getD_some] using attempt_bits accepted

theorem step_vars (f : CNF Nat) : (step f).distinctVars ⊆ f.distinctVars := by
  cases h : detect f with
  | none => simp [step,h]
  | some g =>
    obtain ⟨_,_,accepted⟩ := detect_spec h
    intro v hv
    exact (attempt_vars accepted v (by simpa only [step,h,Option.getD_some] using hv)).1

theorem step_width {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3) : ∀ r ∈ step f, r.length ≤ 3 := by
  cases h : detect f with
  | none => simpa only [step,h,Option.getD_none] using wide
  | some g =>
    obtain ⟨_,_,accepted⟩ := detect_spec h
    intro r hr
    exact (attempt_rows accepted r (by simpa only [step,h,Option.getD_some] using hr)).elim
      (wide r) (fun h => h.trans (by decide))

theorem step_descends {f out : CNF Nat} (hit : detect f = some out) : (step f).numVars < f.numVars := by
  obtain ⟨_,_,accepted⟩ := detect_spec hit
  simpa only [step,hit,Option.getD_some] using attempt_descent accepted

def run (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

private theorem iterate_invariants (k : Nat) (f : CNF Nat) :
    ((step^[k] f).Satisfiable ↔ f.Satisfiable) ∧
    (encCNF (step^[k] f)).length ≤ (encCNF f).length ∧
    (step^[k] f).distinctVars ⊆ f.distinctVars ∧
    ((∀ r ∈ f, r.length ≤ 3) → ∀ r ∈ step^[k] f, r.length ≤ 3) := by
  induction k generalizing f with
  | zero => exact ⟨Iff.rfl,le_rfl,fun _ hr => hr,id⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨sat,bits,sub,width⟩ := ih (step f)
    exact ⟨sat.trans (step_sat _),bits.trans (step_bits _),
      fun _ h => step_vars _ (sub h),fun w => width (step_width w)⟩

theorem run_invariants (f : CNF Nat) :
    ((run f).Satisfiable ↔ f.Satisfiable) ∧
    (encCNF (run f)).length ≤ (encCNF f).length ∧
    (run f).distinctVars ⊆ f.distinctVars ∧
    ((∀ r ∈ f, r.length ≤ 3) → ∀ r ∈ run f, r.length ≤ 3) :=
  iterate_invariants _ _

private theorem stable_iterate (k : Nat) {f : CNF Nat} (stable : detect f = none) : step^[k] f = f := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply,step,stable,Option.getD_none] using ih

private theorem fixed_of_fuel (k : Nat) (f : CNF Nat) (enough : f.numVars ≤ k) :
    detect (step^[k] f) = none := by
  induction k generalizing f with
  | zero =>
    cases h : detect f with
    | none => exact h
    | some g => have smaller := step_descends h; omega
  | succ k ih =>
    cases h : detect f with
    | none => rw [stable_iterate _ h,h]
    | some g =>
      have smaller := step_descends h
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem run_fixed (f : CNF Nat) : detect (run f) = none :=
  fixed_of_fuel f.distinctVars.length f (by rw [CNF.length_distinctVars])

def solve (f : CNF Nat) : Option Bool := HullSplit.solve (run f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := (HullSplit.solve_exact hit).trans (run_invariants f).1

theorem solve_total_of_progress {f : CNF Nat}
    (progress : ∀ g : CNF Nat, (encCNF g).length ≤ (encCNF f).length → g.distinctVars ⊆ f.distinctVars →
      (∃ r ∈ g, 2 < r.length) → (detect g).isSome = true) : (solve f).isSome = true := by
  have narrow : ∀ r ∈ run f, r.length ≤ 2 := by
    intro r hr
    by_contra! wide
    have move := progress (run f) (run_invariants f).2.1 (run_invariants f).2.2.1 ⟨r,hr,wide⟩
    rw [run_fixed] at move
    contradiction
  apply HullSplit.solve_total_of_hits (fun r hr => (narrow r hr).trans (by decide))
  intro p hp
  obtain ⟨names,hs,rfl⟩ := List.mem_map.mp hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  exact ⟨v,Component.zone_seed hv,fun r hr size => False.elim
    ((Nat.not_lt_of_ge (narrow r (TwoTerminal.mem_local.mp hr).1)) size)⟩

end CanonicalResidual.ProjectionWidth.HullRegion
