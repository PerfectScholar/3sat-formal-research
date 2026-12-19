import ResidualGuardedLayerBankBranchCore

/-! Only names in the current conflict are candidates for the next deletion.
The returned orientation is computed on the terminal board and reused. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board

open Cslib.Logic.PL Cslib.Complexity

abbrev Repair := Names × Names

def extend (v : Nat) (out : Repair) : Repair := (v :: out.1,out.2)

def discover : Nat → CNF Nat → Option Repair
  | 0,f => if TwoSAT.solve f then some ([],BinaryFrameMonomials.center f) else none
  | k+1,f =>
    if TwoSAT.solve f then some ([],BinaryFrameMonomials.center f)
    else (core f).distinctVars.findSome? (fun v => (discover k (exclude f [v])).map (extend v))

private theorem center_valid {f : CNF Nat} (ready : TwoSAT.solve f = true) :
    f.eval (BinaryFrameMonomials.center f).contains = true := by
  obtain ⟨width,sat⟩ := (TwoSAT.solve_eq_true_iff f).mp ready
  rw [BinaryFrameMonomials.center_reads]
  exact TwoSAT.eval_assignment_of_satisfiable width sat

theorem discover_sound {k : Nat} {f : CNF Nat} {out : Repair} (hit : discover k f = some out) :
    out.1.length ≤ k ∧ (exclude f out.1).eval out.2.contains = true := by
  induction k generalizing f out with
  | zero =>
    by_cases ready : TwoSAT.solve f = true
    · have same : ([],BinaryFrameMonomials.center f) = out := Option.some.inj (by simpa only [discover,ready,ite_true] using hit)
      subst out
      exact ⟨Nat.le_refl _,by simpa only [exclude_nil] using center_valid ready⟩
    · simp [discover,ready] at hit
  | succ k ih =>
    by_cases ready : TwoSAT.solve f = true
    · have same : ([],BinaryFrameMonomials.center f) = out := Option.some.inj (by simpa only [discover,ready,ite_true] using hit)
      subst out
      exact ⟨Nat.zero_le _,by simpa only [exclude_nil] using center_valid ready⟩
    · simp only [discover,ready] at hit
      obtain ⟨v,_,pick⟩ := List.exists_of_findSome?_eq_some hit
      cases next : discover k (exclude f [v]) with
      | none => simp [next] at pick
      | some found =>
        have same : extend v found = out := Option.some.inj (by simpa only [next,Option.map_some] using pick)
        subst out
        obtain ⟨few,valid⟩ := ih next
        exact ⟨Nat.succ_le_succ few,by simpa only [exclude_append,List.singleton_append,extend] using valid⟩

theorem discover_complete {k : Nat} {f : CNF Nat} {xs : Names} (width : Binary f) (few : xs.length ≤ k)
    (fixed : (exclude f xs).Satisfiable) : ∃ out, discover k f = some out := by
  induction k generalizing f xs with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero few)
    subst xs
    rw [exclude_nil] at fixed
    have ready := (TwoSAT.solve_eq_true_iff f).mpr ⟨width,fixed⟩
    exact ⟨([],BinaryFrameMonomials.center f),by simp [discover,ready]⟩
  | succ k ih =>
    by_cases ready : TwoSAT.solve f = true
    · exact ⟨([],BinaryFrameMonomials.center f),by simp [discover,ready]⟩
    · have conflict : ¬ f.Satisfiable := fun h => ready ((TwoSAT.solve_eq_true_iff f).mpr ⟨width,h⟩)
      obtain ⟨v,inCore,inSet⟩ := core_must_hit width conflict fixed
      have narrow : Binary (exclude f [v]) := fun r used => width r (exclude_subset f [v] used)
      have fewer : (remaining xs [v]).length ≤ k :=
        Nat.le_of_lt_succ ((remaining_shorter inSet (List.mem_singleton.mpr rfl)).trans_le few)
      obtain ⟨out,picked⟩ := ih narrow fewer (leftover_possible f xs [v] fixed)
      cases result : discover (k+1) f with
      | some answer => exact ⟨answer,rfl⟩
      | none =>
        simp only [discover,ready] at result
        have none := List.findSome?_eq_none_iff.mp result v inCore
        simp [picked] at none

def recover (k : Nat) (f : CNF Nat) : Option Repair :=
  if packed (k+1) f then none else discover k f

theorem recover_sound {k : Nat} {f : CNF Nat} {out : Repair} (hit : recover k f = some out) :
    out.1.length ≤ k ∧ (exclude f out.1).eval out.2.contains = true := by
  by_cases stop : packed (k+1) f = true
  · simp [recover,stop] at hit
  · exact discover_sound (by simpa [recover,stop] using hit)

theorem recover_complete {k : Nat} {f : CNF Nat} {xs : Names} (width : Binary f) (few : xs.length ≤ k)
    (fixed : (exclude f xs).Satisfiable) : ∃ out, recover k f = some out := by
  have overflow : ¬ packed (k+1) f = true := fun yes => by have bound := packed_lower width yes fixed; omega
  simpa [recover,overflow] using discover_complete width few fixed

theorem recover_iff (k : Nat) {f : CNF Nat} (width : Binary f) :
    (∃ out, recover k f = some out) ↔ ∃ xs : Names, xs.length ≤ k ∧ (exclude f xs).Satisfiable := by
  constructor
  · rintro ⟨out,found⟩
    obtain ⟨few,valid⟩ := recover_sound found
    exact ⟨out.1,few,out.2.contains,valid⟩
  · rintro ⟨xs,few,valid⟩
    exact recover_complete width few valid

def run (k : Nat) (q : Query) : Option Bool :=
  (recover k (board q)).map (fun out => search k q out.1 out.2)

def solve (k : Nat) (q : Query) : Option Bool := run k (normalize q)

def checked (k : Nat) (p : CNF Nat × Query) : Option Bool :=
  if p.1 == source p.2 then solve k p.2 else none

theorem run_exact {k : Nat} {q : Query} {b : Bool} (found : run k q = some b) :
    b = true ↔ ∃ a,Holds q a := by
  cases hit : recover k (board q) with
  | none => simp [run,hit] at found
  | some out =>
    have eq : search k q out.1 out.2 = b := Option.some.inj (by simpa only [run,hit,Option.map_some] using found)
    obtain ⟨few,valid⟩ := recover_sound hit
    rw [← board_erase] at valid
    rw [← eq]
    exact search_exact few ((board_exact ..).mp valid)

theorem solve_exact {k : Nat} {q : Query} {b : Bool} (found : solve k q = some b) :
    b = true ↔ (source q).Satisfiable :=
  (run_exact found).trans ((exists_congr (normalize_exact q)).trans (source_sat q).symm)

theorem solve_iff (k : Nat) (q : Query) :
    (∃ b, solve k q = some b) ↔ ∃ xs : Names, xs.length ≤ k ∧ ∃ m, Compatible (erase (normalize q) xs) m := by
  let p := normalize q
  have dispatch : (∃ b, run k p = some b) ↔ ∃ out, recover k (board p) = some out := by
    cases h : recover k (board p) <;> simp [run,h]
  exact dispatch.trans ((recover_iff k (board_width p)).trans
    (exists_congr (fun xs => and_congr_right (fun _ => possible_iff p xs))))

theorem checked_exact {k : Nat} {p : CNF Nat × Query} {b : Bool} (found : checked k p = some b) :
    b = true ↔ p.1.Satisfiable := by
  unfold checked at found
  split at found
  · rename_i layout
    rw [beq_iff_eq.mp layout]
    exact solve_exact found
  · contradiction

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board
