import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsComponents

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports

open SignedSharing (Form)

def report (results : List (Option Bool)) : Option Bool :=
  if results.contains (some false) then some false
  else if results.all (fun x => x == some true) then some true else none

theorem report_false (results : List (Option Bool)) :
    report results = some false ↔ some false ∈ results := by
  by_cases member : some false ∈ results
  · simp [report,member]
  · simp [report,member]

theorem report_true (results : List (Option Bool)) :
    report results = some true ↔ ∀ b ∈ results,b = some true := by
  constructor
  · intro yes
    unfold report at yes
    split at yes
    · contradiction
    · split at yes
      · rename_i all
        exact fun b used => beq_iff_eq.mp (List.all_eq_true.mp all b used)
      · contradiction
  · intro all
    have noneFalse : some false ∉ results := fun hit => by have rejected := all _ hit; contradiction
    have yes : results.all (fun b => b == some true) = true := List.all_eq_true.mpr
      (fun b used => beq_iff_eq.mpr (all b used))
    simp [report,noneFalse,yes]

def reports (q : Query) : List (Option Bool) :=
  (parts q.1 q.2).map fun inside => Branch.solve (body q.1 inside,q.2)

def componentSolve (q : Query) : Option Bool :=
  if q.2.1 == q.2.2 || !groundCheck q.1 q.2 then some false else report (reports q)

theorem componentSound {q : Query} {value : Bool} (answer : componentSolve q = some value) :
    value = true ↔ Pinned q := by
  by_cases eq : q.2.1 = q.2.2
  · have no : ¬ Pinned q := fun h => ((components_exact q).mp h).1 eq
    have val : value = false := by simpa [componentSolve,eq] using answer.symm
    simp [val,no]
  by_cases check : groundCheck q.1 q.2 = true
  · have localAnswer : report (reports q) = some value := by simpa [componentSolve,eq,check] using answer
    cases value
    · obtain ⟨set,used,bad⟩ := List.mem_map.mp ((report_false _).mp localAnswer)
      have no : ¬ Pinned q := fun h => by
        have covered := ((components_exact q).mp h).2.2 set used
        have falseTrue := (Branch.solve_sound bad).mpr covered
        contradiction
      simp [no]
    · have every := (report_true _).mp localAnswer
      have solved (inside : Names) (used : inside ∈ parts q.1 q.2) : Pinned (body q.1 inside,q.2) := by
        have yes := every _ (List.mem_map_of_mem used)
        exact (Branch.solve_sound yes).mp rfl
      exact ⟨fun _ => (components_exact q).mpr ⟨eq,check,solved⟩,fun _ => rfl⟩
  · have no : ¬ Pinned q := fun h => check ((components_exact q).mp h).2.1
    have val : value = false := by simpa [componentSolve,eq,Bool.eq_false_iff.mpr check] using answer.symm
    simp [val,no]

theorem componentTotal {q : Query}
    (all : ∀ inside ∈ parts q.1 q.2,∃ v,Branch.solve (body q.1 inside,q.2) = some v) :
    ∃ value,componentSolve q = some value := by
  by_cases bad : (q.2.1 == q.2.2 || !groundCheck q.1 q.2) = true
  · exact ⟨false,by simp [componentSolve,bad]⟩
  rw [componentSolve,ite_eq_right bad]
  by_cases no : some false ∈ reports q
  · exact ⟨false,(report_false _).mpr no⟩
  · refine ⟨true,(report_true _).mpr ?_⟩
    intro b inResults
    obtain ⟨part,used,rfl⟩ := List.mem_map.mp inResults
    obtain ⟨v,eq⟩ := all part used
    cases v
    · exact (no (List.mem_map.mpr ⟨part,used,eq⟩)).elim
    · exact eq

def solve (q : Query) : Option Bool := (componentSolve q).or (Branch.solve q)

theorem solve_sound {q : Query} {value : Bool} (answer : solve q = some value) :
    value = true ↔ Pinned q := by
  cases h : componentSolve q with
  | none => exact Branch.solve_sound (by simpa [solve,h] using answer)
  | some b => exact componentSound (by simpa [solve,h] using answer)

theorem solve_retains {q : Query} {b : Bool} (answer : Branch.solve q = some b) : solve q = some b := by
  cases h : componentSolve q with
  | none => simpa [solve,h] using answer
  | some c =>
    have equal : c = b := Bool.eq_iff_iff.mpr ((componentSound h).trans (Branch.solve_sound answer).symm)
    simp [solve,h,equal]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports
