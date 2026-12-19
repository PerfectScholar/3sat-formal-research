import ResidualScopeGuardDistributedPivot

/-! A partial decision on a supplied grouping with automatically discovered interfaces. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Distributed

open Cslib.Logic.PL Cslib.Complexity
open GuardedCoreProjection (Projects)

def reports (p : Network) : List (Option (CNF Nat)) :=
  p.2.map fun f => projectOne (f,boundary p f)

def resultCNF (p : Network) : CNF Nat :=
  p.1 ++ (reports p).flatMap (fun o => o.getD [])

def compile (p : Network) : Option (CNF Nat) :=
  if p.1.all LocalBinary.isBinary && (reports p).all Option.isSome then some (resultCNF p) else none

private theorem report_exact {p : Network} (all : (reports p).all Option.isSome = true) (a : Nat → Bool) :
    CNF.eval a ((reports p).flatMap (fun o => o.getD [])) = true ↔
      ∀ f ∈ p.2, Projects f (boundary p f) a := by
  rw [CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro every f hf
    have found : projectOne (f,boundary p f) ∈ reports p := List.mem_map_of_mem hf
    have someReport := List.all_eq_true.mp all _ found
    cases h : projectOne (f,boundary p f) with
    | none => simp [h] at someReport
    | some g =>
      apply ((projectOne_sound h).2 a).mp
      simpa [h] using every _ found
  · intro every o used
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp used
    have someReport := List.all_eq_true.mp all _ used
    cases h : projectOne (f,boundary p f) with
    | none => simp [h] at someReport
    | some g =>
      simpa only [h,Option.getD_some] using ((projectOne_sound h).2 a).mpr (every f hf)

theorem compile_sound {p : Network} {g : CNF Nat} (check : compile p = some g) :
    LocalBinary.Binary g ∧ ∀ a, g.eval a = true ↔
      ∃ b, (formula p).eval b = true ∧ ∀ v, Public p v → b v = a v := by
  unfold compile at check
  split at check
  · rename_i guard
    simp only [Bool.and_eq_true] at guard
    obtain ⟨base,all⟩ := guard
    cases check
    constructor
    · intro r used
      rcases List.mem_append.mp used with hr | hr
      · exact of_decide_eq_true (List.all_eq_true.mp base r hr)
      · obtain ⟨o,listed,fromReport⟩ := List.mem_flatMap.mp hr
        obtain ⟨f,seen,rfl⟩ := List.mem_map.mp listed
        have found := List.all_eq_true.mp all _ listed
        cases h : projectOne (f,boundary p f) with
        | none => simp [h] at found
        | some g => exact ((projectOne_sound h).1 r (by simpa [h] using fromReport)).1
    · intro a
      rw [resultCNF,CNF.eval_append,Bool.and_eq_true,report_exact all]
      exact glue a
  · contradiction

theorem compile_sat {p : Network} {g : CNF Nat} (check : compile p = some g) :
    g.Satisfiable ↔ (formula p).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,sat,_⟩ := ((compile_sound check).2 a).mp model
    exact ⟨b,sat⟩
  · rintro ⟨a,model⟩
    exact ⟨a,((compile_sound check).2 a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

theorem compile_complete {p : Network} (core : LocalBinary.Binary p.1)
    (localCoverage : ∀ f ∈ p.2, (projectOne (f,boundary p f)).isSome = true) :
    (compile p).isSome = true := by
  have head : p.1.all LocalBinary.isBinary = true := List.all_eq_true.mpr fun r h => decide_eq_true (core r h)
  have all : (reports p).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro o ho
    obtain ⟨f,used,rfl⟩ := List.mem_map.mp ho
    exact localCoverage f used
  simp [compile,head,all]

def solve (p : Network) : Option Bool := (compile p).map TwoSAT.solve

theorem solve_exact {p : Network} {answer : Bool} (yes : solve p = some answer) :
    answer = true ↔ (formula p).Satisfiable := by
  cases h : compile p with
  | none => simp [solve,h] at yes
  | some g =>
    have eq : TwoSAT.solve g = answer := by simpa [solve,h] using yes
    rw [← eq,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    change (LocalBinary.Binary g ∧ g.Satisfiable) ↔ _
    rw [and_iff_right (compile_sound h).1,compile_sat h]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Distributed
