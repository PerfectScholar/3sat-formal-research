import ResidualGuardedLayerBankBranchNative

/-! Removing names from the cut bank commutes with dropping their incident
clauses from the binary orientation board. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock

def apart (xs : Names) (r : Clause Nat) : Bool := r.all fun l => !xs.contains l.1

def exclude (f : CNF Nat) (xs : Names) : CNF Nat := f.filter (apart xs)

theorem apart_exact (xs : Names) (r : Clause Nat) : apart xs r = true ↔ ∀ l ∈ r,l.1 ∉ xs := by
  simp [apart,List.all_eq_true]

theorem exclude_mem {f : CNF Nat} {xs : Names} {r : Clause Nat} :
    r ∈ exclude f xs ↔ r ∈ f ∧ ∀ l ∈ r,l.1 ∉ xs := by
  rw [exclude,List.mem_filter,apart_exact]

theorem exclude_subset (f : CNF Nat) (xs : Names) : exclude f xs ⊆ f :=
  fun _ h => (exclude_mem.mp h).1

theorem exclude_nil (f : CNF Nat) : exclude f [] = f :=
  List.filter_eq_self.mpr fun r _ => (apart_exact [] r).mpr (by simp)

theorem exclude_same (f : CNF Nat) {xs ys : Names} (same : ∀ v,v ∈ xs ↔ v ∈ ys) :
    exclude f xs = exclude f ys := by
  unfold exclude
  congr 1
  funext r
  apply Bool.eq_iff_iff.mpr
  simp only [apart_exact,same]

theorem exclude_append (f : CNF Nat) (xs ys : Names) :
    exclude (exclude f xs) ys = exclude f (xs++ys) := by
  simp only [exclude,List.filter_filter]
  congr 1
  funext r
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,apart_exact,apart_exact,apart_exact]
  simp only [List.mem_append,not_or]
  constructor
  · rintro ⟨right,left⟩ l used
    exact ⟨left l used,right l used⟩
  · intro all
    exact ⟨fun l used => (all l used).2,fun l used => (all l used).1⟩

theorem row_checks_erase (r : Clause Nat) (xs : Names) :
    Orientation.rowChecks (eraseRow xs r) = exclude (Orientation.rowChecks r) xs := by
  induction r with
  | nil => rfl
  | cons l tail ih =>
    by_cases erased : l.1 ∈ xs
    · have noPairs : ((tail.map fun t => [l,t]).filter (apart xs)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c used
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp used
        simp [apart,erased]
      simp [eraseRow,erased,Orientation.rowChecks_cons,exclude,List.filter_append,noPairs] at ih ⊢
      exact ih
    · have partners : ((tail.map fun t => [l,t]).filter (apart xs)) = (eraseRow xs tail).map (fun t => [l,t]) := by
        rw [List.filter_map]
        simp [eraseRow,Function.comp_def,apart,erased]
      have continued : eraseRow xs (l::tail) = l :: eraseRow xs tail := by
        simp [eraseRow,erased]
      rw [continued,Orientation.rowChecks_cons,Orientation.rowChecks_cons,exclude,List.filter_append,partners,ih]
      rfl

theorem checks_erase (f : CNF Nat) (xs : Names) :
    Orientation.checks (f.map (eraseRow xs)) = exclude (Orientation.checks f) xs := by
  induction f with
  | nil => rfl
  | cons c tail ih =>
    simp only [Orientation.checks,List.map_cons,List.flatMap_cons,exclude,List.filter_append] at ih ⊢
    rw [row_checks_erase,ih]
    rfl

private theorem flatten_erase (p : Plan) (xs : Names) : (p.map (eraseRow xs)).flatten = eraseRow xs p.flatten := by
  induction p with
  | nil => rfl
  | cons r tail ih => simpa [eraseRow,List.filter_append] using congrArg ((eraseRow xs r) ++ ·) ih

private theorem guards_erase (q : Query) (xs : Names) : guardList (erase q xs).2 = eraseRow xs (guardList q.2) := by
  rcases q with ⟨f,ps⟩
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [erase,guardList,List.map_cons,List.flatMap_cons] at ih ⊢
    rw [flatten_erase,ih]
    simp [eraseRow,List.filter_append]

private theorem units_erase (r : Clause Nat) (xs : Names) : unitRows (eraseRow xs r) = exclude (unitRows r) xs := by
  simp [unitRows,exclude,List.filter_map,Function.comp_def,eraseRow,apart]

theorem board_erase (q : Query) (xs : Names) : board (erase q xs) = exclude (board q) xs := by
  unfold board
  rw [guards_erase,units_erase]
  change Orientation.checks (q.1.map (eraseRow xs)) ++ _ = _
  rw [checks_erase]
  simp [exclude,List.filter_append]

theorem possible_iff (q : Query) (xs : Names) :
    (exclude (board q) xs).Satisfiable ↔ ∃ m, Compatible (erase q xs) m := by
  rw [← board_erase]
  exact exists_congr (board_exact (erase q xs))

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board
