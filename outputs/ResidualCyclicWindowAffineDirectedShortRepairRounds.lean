import ResidualCyclicWindowAffineDirectedShortRepair

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ShortRepair

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names)

set_option maxHeartbeats 3200000
set_option maxRecDepth 17800

abbrev Work := State × Bool

def candidates (ns : Names) : List Move :=
  (BinaryCoreSummary.literals ns).flatMap fun l => ns.map (l,·)

def choose (bank : List Move) (s : State) : Option Move :=
  let q := prepare s
  bank.find? (eligible q)

def step (bank : List Move) (w : Work) : Work :=
  if w.2 then w else
    (choose bank w.1).elim (w.1,true) fun p => (fix w.1 p.1,false)

def close (s : State) : State :=
  let ns := s.2.distinctVars
  ((step (candidates ns))^[ns.length] (s,false)).1

theorem candidate_count (ns : Names) : (candidates ns).length = 2 * ns.length * ns.length := by
  have many (ls : Clause Nat) :
      (ls.flatMap fun l => ns.map (l,·)).length = ls.length * ns.length := by
    induction ls with
    | nil => simp
    | cons l ls ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]
  have signed (xs : Names) : (BinaryCoreSummary.literals xs).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      change (([(v,false),(v,true)] : Clause Nat) ++ BinaryCoreSummary.literals vs).length =
        2 * (v :: vs).length
      rw [List.length_append,ih]
      simp only [List.length_cons,List.length_nil]
      omega
  rw [candidates,many,signed]

theorem choose_mem {bank : List Move} {s : State} {p : Move} (hit : choose bank s = some p) :
    p ∈ bank ∧ p.1.1 ∈ s.2.vars ∧ eligible (prepare s) p = true := by
  have tested : eligible (prepare s) p = true := List.find?_some hit
  have named := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tested).1).1).1
  exact ⟨List.mem_of_find?_eq_some hit,CNF.mem_distinctVars.mp (List.contains_iff_mem.mp named),tested⟩

theorem step_exact {bank : List Move} {w : Work} (thin : ∀ r ∈ w.1.2,r.length ≤ 2) :
    (∀ r ∈ (step bank w).1.2,r.length ≤ 2) ∧
      (Satisfiable (step bank w).1 ↔ Satisfiable w.1) := by
  unfold step
  split
  · exact ⟨thin,Iff.rfl⟩
  · cases hit : choose bank w.1
    · exact ⟨thin,Iff.rfl⟩
    · exact ⟨fix_width thin,fix_exact thin (choose_mem hit).2.2⟩

theorem step_progress (bank : List Move) (w : Work) (active : w.2 = false) :
    (step bank w).2 = true ∨ (step bank w).1.2.numVars < w.1.2.numVars := by
  simp only [step,active,Bool.false_eq_true,ite_false]
  cases hit : choose bank w.1 with
  | none => exact Or.inl rfl
  | some p => exact Or.inr (CNF.numVars_restrict_lt (choose_mem hit).2.1)

theorem terminal (bank : List Move) (n : Nat) (w : Work) (bound : w.1.2.numVars ≤ n) :
    let out := (step bank)^[n] w
    out.2 = true ∨ out.1.2.numVars = 0 := by
  have stays {w : Work} (done_ : w.2 = true) (i : Nat) : (step bank)^[i] w = w := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply,show step bank w = w by simp [step,done_],ih]
  dsimp only
  induction n generalizing w with
  | zero => exact Or.inr (Nat.eq_zero_of_le_zero bound)
  | succ n ih =>
    cases ready : w.2
    · rw [Function.iterate_succ_apply]
      rcases step_progress bank w ready with done_ | shrinks
      · rw [stays done_]
        exact Or.inl done_
      · exact ih _ (by omega)
    · rw [stays ready]
      exact Or.inl ready

theorem close_exact {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2) :
    (∀ r ∈ (close s).2,r.length ≤ 2) ∧ (Satisfiable (close s) ↔ Satisfiable s) := by
  let bank := candidates s.2.distinctVars
  let start : Work := (s,false)
  have invariant (n : Nat) : let out := (step bank)^[n] start
      (∀ r ∈ out.1.2,r.length ≤ 2) ∧ (Satisfiable out.1 ↔ Satisfiable s) := by
    induction n with
    | zero => exact ⟨thin,Iff.rfl⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      have one := step_exact (bank := bank) ih.1
      exact ⟨one.1,one.2.trans ih.2⟩
  exact invariant s.2.distinctVars.length

def decideState (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then DirectedPortMask.inspect (close s) else none

theorem decideState_exact {s : State} {b : Bool} (hit : decideState s = some b) :
    b = true ↔ Satisfiable s := by
  unfold decideState at hit
  split at hit
  · rename_i thin
    have width : ∀ r ∈ s.2,r.length ≤ 2 := fun r hr =>
      decide_eq_true_eq.mp (List.all_eq_true.mp thin r hr)
    exact (DirectedPortMask.inspect_exact hit).trans (close_exact width).2
  · contradiction

def tryMask (s : State) (l : Literal Nat) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then decideState (DirectedPortMask.compile s l) else none

theorem tryMask_exact {s : State} {l : Literal Nat} {b : Bool} (hit : tryMask s l = some b) :
    b = true ↔ Uniform s l := by
  unfold tryMask at hit
  split at hit
  · rename_i thin
    have width : ∀ r ∈ s.2,r.length ≤ 2 := fun r hr =>
      decide_eq_true_eq.mp (List.all_eq_true.mp thin r hr)
    exact (decideState_exact hit).trans (DirectedPortMask.compile_exact width l)
  · contradiction

#print axioms candidate_count
#print axioms step_progress
#print axioms terminal
#print axioms close_exact
#print axioms tryMask_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ShortRepair
