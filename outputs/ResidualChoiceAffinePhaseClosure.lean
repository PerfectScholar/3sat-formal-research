import ResidualPhaseNarrowAffineNative
import ResidualConsequenceClosureNative

/-! Learn a literal when its opposing cofactor has a visible affine contradiction
after unit propagation and one round of width-three resolution. -/
namespace CanonicalResidual.ProjectionWidth.AffinePhaseClosure

open Cslib.Logic.PL Cslib.Complexity

abbrev Lit := Literal Nat

def refutes (f : CNF Nat) : Bool :=
  let g := f.unitPropagate
  Probe.emptyRow g || NarrowAffine.reject g

theorem refutes_sound {f : CNF Nat} (hit : refutes f = true) : ¬ f.Satisfiable := by
  intro sat
  have reduced := (CNF.satisfiable_unitPropagate_iff f).mpr sat
  rcases (Bool.or_eq_true _ _).mp hit with empty | affine
  · exact (Probe.Trace.empty (k := 0) ((Probe.emptyRow_iff f.unitPropagate).mp empty)).unsat reduced
  · exact NarrowAffine.reject_sound affine reduced

def cofactor (f : CNF Nat) (l : Lit) : CNF Nat := f.restrict l.1 l.2

def failed (f : CNF Nat) (l : Lit) : Bool := refutes (cofactor f l)

theorem forced {f : CNF Nat} {l : Lit} (bad : failed f l = true) {a : Nat → Bool}
    (model : f.eval a = true) : a l.1 = !l.2 := by
  have different : a l.1 ≠ l.2 := by
    intro eq
    apply refutes_sound bad
    refine ⟨a,?_⟩
    exact (CNF.eval_restrict_of_eq eq).trans model
  cases p : l.2 <;> cases b : a l.1 <;> simp_all

def findFailed (f : CNF Nat) : Option Lit :=
  (ConsequenceClosure.signedNames f.distinctVars).find? (failed f)

def step (f : CNF Nat) : CNF Nat :=
  if refutes f then f
  else match findFailed f with
    | none => f
    | some l => cofactor f (Unate.flip l)

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  unfold step
  split
  · rfl
  split
  · rfl
  · rename_i l found
    have no := refutes_sound (List.find?_some (p := failed f) found)
    rcases h : l.2 with _ | _
    · have sides := CNF.satisfiable_iff_restrict f l.1
      have rejectSide : ¬ (f.restrict l.1 false).Satisfiable := by simpa [cofactor,h] using no
      simpa [cofactor,Unate.flip,h,rejectSide] using sides.symm
    · have sides := CNF.satisfiable_iff_restrict f l.1
      have rejectSide : ¬ (f.restrict l.1 true).Satisfiable := by simpa [cofactor,h] using no
      simpa [cofactor,Unate.flip,h,rejectSide] using sides.symm

private theorem variable_removed (f : CNF Nat) (l : Lit) (root : refutes f = false)
    (found : findFailed f = some l) :
    (step f).distinctVars.length < f.distinctVars.length := by
  have hit := List.mem_of_find?_eq_some (show (ConsequenceClosure.signedNames f.distinctVars).find? _ =
    some l from found)
  have had : l.1 ∈ f.distinctVars := by
    rcases l with ⟨v,b⟩
    exact ConsequenceClosure.signedNames_mem.mp hit
  simp only [step,root,Bool.false_eq_true,ite_false,found]
  have key : (Unate.flip l).1 = l.1 := by cases l; rfl
  simpa only [cofactor,CNF.length_distinctVars,key] using
    (CNF.numVars_restrict_lt (b := (Unate.flip l).2) (CNF.mem_distinctVars.mp had))

theorem step_progress {f : CNF Nat} (changing : step f ≠ f) :
    (step f).distinctVars.length < f.distinctVars.length := by
  cases root : refutes f with
  | true => exact (changing (by simp [step,root])).elim
  | false =>
    cases h : findFailed f with
    | none => exact (changing (by simp [step,root,h])).elim
    | some l => exact variable_removed f l root h

abbrev State := Bool × CNF Nat

def advance (s : State) : State :=
  if s.1 then s
  else if refutes s.2 then (true,s.2)
  else match findFailed s.2 with
    | none => (true,s.2)
    | some l => (false,cofactor s.2 (Unate.flip l))

private theorem advance_tracks {s : State} (fixed : s.1 = true → step s.2 = s.2) :
    (advance s).2 = step s.2 ∧ ((advance s).1 = true → step (advance s).2 = (advance s).2) := by
  cases h : s.1
  · cases root : refutes s.2 <;> cases use : findFailed s.2 <;> simp [advance,h,root,use,step]
  · simp [advance,h,fixed h]

theorem advance_iteration (f : CNF Nat) (n : Nat) :
    (advance^[n] (false,f)).2 = step^[n] f ∧
      ((advance^[n] (false,f)).1 = true →
        step (advance^[n] (false,f)).2 = (advance^[n] (false,f)).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have facts := advance_tracks ih.2
    exact ⟨facts.1.trans (congrArg step ih.1),facts.2⟩

def close (f : CNF Nat) : CNF Nat := (advance^[f.distinctVars.length] (false,f)).2

theorem close_iterate (f : CNF Nat) : close f = step^[f.distinctVars.length] f :=
  (advance_iteration f _).1

theorem iterate_sat (n : Nat) (f : CNF Nat) :
    (step^[n] f).Satisfiable ↔ f.Satisfiable := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',step_sat,ih]

theorem close_sat (f : CNF Nat) : (close f).Satisfiable ↔ f.Satisfiable :=
  (close_iterate f).symm ▸ iterate_sat _ _

theorem fixed_with_fuel (n : Nat) (f : CNF Nat) (fuel : f.distinctVars.length ≤ n) :
    step (step^[n] f) = step^[n] f := by
  induction n generalizing f with
  | zero =>
    by_contra move
    have drop := step_progress (f := f) move
    omega
  | succ n ih =>
    by_cases same : step f = f
    · rw [Function.iterate_fixed same]
      exact same
    · rw [Function.iterate_succ_apply]
      exact ih _ (Nat.le_of_lt_succ ((step_progress same).trans_le fuel))

theorem close_fixed (f : CNF Nat) : step (close f) = close f :=
  (close_iterate f).symm ▸ fixed_with_fuel _ _ le_rfl

theorem close_settled (f : CNF Nat) : refutes (close f) = true ∨ findFailed (close f) = none := by
  cases root : refutes (close f)
  · right
    cases h : findFailed (close f) with
    | none => rfl
    | some l =>
      have drop := variable_removed (close f) l root h
      rw [close_fixed] at drop
      exact (Nat.lt_irrefl _ drop).elim
  · exact Or.inl rfl

def reject (f : CNF Nat) : Bool := refutes (close f)

theorem reject_sound {f : CNF Nat} (hit : reject f = true) : ¬ f.Satisfiable :=
  fun model => refutes_sound hit ((close_sat f).mpr model)

theorem reject_retains_root {f : CNF Nat} (hit : refutes f = true) : reject f = true := by
  have fixed : step f = f := by simp [step,hit]
  rw [reject,close_iterate,Function.iterate_fixed fixed]
  exact hit

end CanonicalResidual.ProjectionWidth.AffinePhaseClosure
