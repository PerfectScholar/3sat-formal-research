import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessSearch

/-! Certify simultaneous exchanges using homogeneous kernel tests. -/
namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4700

def Kills (es : Equations) (d : Assignment) : Prop :=
  ∀ e ∈ es, parity e d = false

theorem blocked_iff (h es : Equations) (e : Eqn) :
    free h es e = false ↔ ∀ d, Kills h d → Kills es d → parity e d = false := by
  constructor
  · intro no d ambient zero
    cases bit : parity e d
    · rfl
    · exact (Bool.false_ne_true (no.symm.trans ((free_exact h es e).mpr
        ⟨d,bit,ambient,zero⟩))).elim
  · intro block
    cases hit : free h es e
    · rfl
    · obtain ⟨d,bit,ambient,zero⟩ := (free_exact h es e).mp hit
      exact (Bool.false_ne_true ((block d ambient zero).symm.trans bit)).elim

theorem transfer_free {h base seen : Equations} {e : Eqn}
    (pivot : free h base e = true)
    (blocked : ∀ r ∈ seen,free h base r = false) :
    free h seen e = true := by
  obtain ⟨d,bit,ambient,zero⟩ := (free_exact h base e).mp pivot
  exact (free_exact h seen e).mpr ⟨d,bit,ambient,fun r hr =>
    (blocked_iff h base r).mp (blocked r hr) d ambient zero⟩

abbrev Moves := List (Eqn × Eqn)

def result (choices : Equations) (moves : Moves) : Equations :=
  moves.foldl (fun seen move => move.2 :: seen) choices

/-- Each internal step can replace its assigned old row in the original selection.
    Earlier steps have no shortcut to that row. The terminal extends the original
    selection and all earlier entrants fail to extend it. -/
def Admissible (h retained old new : Equations) (terminal : Eqn) : Moves → Prop
  | [] => free h (retained ++ old) terminal = true ∧
      ∀ e ∈ new,free h (retained ++ old) e = false
  | (remove,enter) :: rest =>
      let base := retained ++ old ++ rest.map Prod.fst
      free h base enter = true ∧ (∀ e ∈ new,free h base e = false) ∧
        Admissible h retained (remove :: old) (enter :: new) terminal rest

private theorem step_free {h retained prior base : Equations} {enter : Eqn}
    (pivot : free h base enter = true)
    (blocks : ∀ e ∈ prior,free h base e = false)
    (kept : ∀ e ∈ retained,e ∈ base) : free h (prior ++ retained) enter = true := by
  obtain ⟨d,bit,ambient,zero⟩ := (free_exact h base enter).mp pivot
  refine (free_exact h (prior ++ retained) enter).mpr ⟨d,bit,ambient,?_⟩
  intro r hr
  rcases List.mem_append.mp hr with earlier | stays
  · exact (blocked_iff h base r).mp (blocks r earlier) d ambient zero
  · exact zero r (kept r stays)

/-- The entire chain preserves independence. An individual edge only tests a
    deletion against the original selection. The missing shortcuts certify all
    of the simultaneous changes. -/
theorem exchange_universal (h retained old new : Equations) (terminal : Eqn) (moves : Moves)
    (valid : Admissible h retained old new terminal moves)
    (base : Universal h (new ++ retained)) :
    Universal h (terminal :: (result new moves ++ retained)) := by
  induction moves generalizing old new with
  | nil =>
    obtain ⟨pivot,blocks⟩ := valid
    exact (universal_cons ..).mpr ⟨base,step_free pivot blocks
      (fun e he => List.mem_append_left _ he)⟩
  | cons move later ih =>
    obtain ⟨remove,enter⟩ := move
    obtain ⟨pivot,blocks,rest⟩ := valid
    have next : Universal h ((enter :: new) ++ retained) :=
      (universal_cons ..).mpr ⟨base,step_free pivot blocks
        (fun e he => List.mem_append_left _ (List.mem_append_left _ he))⟩
    exact ih (remove :: old) (enter :: new) rest next

theorem exchange_independent (h retained : Equations) (terminal : Eqn) (moves : Moves)
    (ambient : XORSAT.Satisfiable h) (base : independent h retained = true)
    (valid : Admissible h retained [] [] terminal moves) :
    independent h (terminal :: (result [] moves ++ retained)) = true := by
  have initial : Universal h ([] ++ retained) := (independence_exact ..).mpr ⟨ambient,base⟩
  exact ((independence_exact ..).mp (exchange_universal h retained [] [] terminal moves valid initial)).2

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
