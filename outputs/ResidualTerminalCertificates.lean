import ResidualJointPhaseHullPivot
import BinaryCoreBarrier

/-! Countermodel certificates for the two gates on a paired pivot. -/
namespace CanonicalResidual.TerminalCertificate

open Cslib.Logic.PL
open JointPhaseCover (Phases)
open SemanticJointPivot (phaseProduct)

def phaseSat (fs : Phases) (a : Nat → Bool) : Bool := fs.any fun f => f.eval a

theorem phaseSat_spec (fs : Phases) (a : Nat → Bool) :
    phaseSat fs a = true ↔ ∃ f ∈ fs, f.eval a = true :=
  List.any_eq_true

def majorityOf (a b c : Nat → Bool) (v : Nat) : Bool :=
  BoundaryStates.majority (a v) (b v) (c v)

def majorityCheck (fs : Phases) (a b c : Nat → Bool) : Bool :=
  phaseSat fs a && (phaseSat fs b && (phaseSat fs c && !(phaseSat fs (majorityOf a b c))))

theorem no_binary_representation {fs : Phases} {a b c : Nat → Bool} (check : majorityCheck fs a b c = true) :
    ¬ ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 2) ∧
      ∀ x : Nat → Bool, g.eval x = true ↔ ∃ f ∈ fs, f.eval x = true := by
  simp only [majorityCheck,Bool.and_eq_true] at check
  rintro ⟨g,width,exactForm⟩
  have model (x : Nat → Bool) (yes : phaseSat fs x = true) : g.eval x = true :=
    (exactForm x).mpr ((phaseSat_spec _ _).mp yes)
  have yesA := model a check.1
  have yesB := model b check.2.1
  have yesC := model c check.2.2.1
  have yes : g.eval (majorityOf a b c) = true :=
    BinaryCoreSummary.widthTwo_majority g width a b c yesA yesB yesC
  have existsIn := (phaseSat_spec fs _).mpr ((exactForm _).mp yes)
  have no := check.2.2.2
  simp [existsIn] at no

theorem checked_none {fs : Phases} {a b c : Nat → Bool} (check : majorityCheck fs a b c = true) :
    JointPhaseHull.checked fs = none := by
  cases result : JointPhaseHull.checked fs with
  | none => rfl
  | some g =>
    have empty := no_binary_representation check
    have wide : ∀ r ∈ g, r.length ≤ 2 := fun r hr =>
      JointPhaseHull.hull_binary r ((JointPhaseHull.checked_sublist result).subset hr)
    exact (empty ⟨g,wide,JointPhaseHull.checked_exact result⟩).elim

def missesCheck (p : PairProjection.Input) (gap : Nat) (ws : List (Nat → Bool)) : Bool :=
  (JointPhaseSelection.subchoices 4 (JointPivot.pool p)).all fun gs =>
    decide ((PairProjection.localRows p).length + gap ≤ phaseProduct gs) ||
      ws.any fun a => phaseSat (JointPivot.pool p) a && !(phaseSat gs a)

/-- Every sublist below the requested budget has a countermodel to coverage. -/
theorem phase_cost_lower {p : PairProjection.Input} {gap : Nat} {ws : List (Nat → Bool)}
    (check : missesCheck p gap ws = true) :
    (PairProjection.localRows p).length + gap ≤ JointPhaseSelection.cost p := by
  have belongs : JointPhaseSelection.select p ∈ JointPhaseSelection.subchoices 4 (JointPivot.pool p) :=
    JointPhaseSelection.subchoices_complete 4 (by rfl) (JointPhaseSelection.select_sublist p)
  have checked := List.all_eq_true.mp check _ belongs
  rw [Bool.or_eq_true] at checked
  rcases checked with high | missed
  · exact of_decide_eq_true high
  · obtain ⟨a,_,test⟩ := List.any_eq_true.mp missed
    simp only [Bool.and_eq_true] at test
    have whole := (phaseSat_spec _ _).mp test.1
    have picked := (JointPhaseSelection.select_eval p a).mpr whole
    have accepted := (phaseSat_spec _ _).mpr picked
    have no := test.2
    simp [accepted] at no

theorem actual_cost_lower {p : PairProjection.Input} {gap : Nat} {ws : List (Nat → Bool)}
    {a b c : Nat → Bool} (nonbinary : majorityCheck (JointPivot.pool p) a b c = true)
    (budget : missesCheck p gap ws = true) :
    (PairProjection.localRows p).length + gap ≤ JointPhaseHullPivot.cost p := by
  simpa only [JointPhaseHullPivot.cost,JointPhaseHullPivot.choice,checked_none nonbinary,
    Option.elim_none] using phase_cost_lower budget

end CanonicalResidual.TerminalCertificate

#print axioms CanonicalResidual.TerminalCertificate.no_binary_representation
#print axioms CanonicalResidual.TerminalCertificate.actual_cost_lower
