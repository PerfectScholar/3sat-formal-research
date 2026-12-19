import ResidualNAEGuardClosure

namespace CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure

open Cslib.Logic.PL

abbrev Progress := Bool × Bank

def tick (s : Setup) (p : Progress) : Progress :=
  if p.1 then p else
    let next := grow s p.2
    (next == p.2,next)

def fastRun (s : Setup) (k : Nat) : Progress := (tick s)^[k] (false,[])

theorem fastRun_spec (s : Setup) (k : Nat) :
    (fastRun s k).2 = rounds s k ∧ ((fastRun s k).1 = true → grow s (rounds s k) = rounds s k) := by
  induction k with
  | zero => simp [fastRun,rounds]
  | succ k ih =>
    rw [fastRun,Function.iterate_succ_apply']
    change (tick s (fastRun s k)).2 = rounds s (k+1) ∧ _
    rw [rounds,Function.iterate_succ_apply']
    change (tick s (fastRun s k)).2 = grow s (rounds s k) ∧
      ((tick s (fastRun s k)).1 = true → grow s (grow s (rounds s k)) = grow s (rounds s k))
    by_cases closed : (fastRun s k).1 = true
    · have stays : tick s (fastRun s k) = fastRun s k := by simp [tick,closed]
      rw [stays,ih.1,ih.2 closed]
      exact ⟨rfl,fun _ => ih.2 closed⟩
    · have next : tick s (fastRun s k) =
          (grow s (rounds s k) == rounds s k,grow s (rounds s k)) := by
        simp [tick,closed,ih.1]
      rw [next]
      exact ⟨rfl,fun h => congrArg (grow s) (beq_iff_eq.mp h)⟩

def fastClosure (f : CNF Nat) : Bank := (fastRun (setup f) (catalog f).length).2

theorem fastClosure_exact (f : CNF Nat) : fastClosure f = closure f :=
  (fastRun_spec (setup f) (catalog f).length).1

def prepare (f : CNF Nat) : CNF Nat := f ++ materialize (fastClosure f)

theorem prepare_eval (f : CNF Nat) (a : Nat → Bool) : (prepare f).eval a = f.eval a := by
  rw [prepare,fastClosure_exact]
  exact augment_eval f a

def solve (f : CNF Nat) : Option Bool := NAEGuardQuotient.solve (prepare f)

theorem solve_exact {f : CNF Nat} {b : Bool} (found : solve f = some b) : b = true ↔ f.Satisfiable := by
  have exactAnswer := NAEGuardQuotient.solve_exact found
  exact exactAnswer.trans (exists_congr (fun a => by rw [prepare_eval]))

end CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure
