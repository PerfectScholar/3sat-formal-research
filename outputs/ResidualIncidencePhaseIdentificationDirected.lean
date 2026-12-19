import ResidualIncidencePhaseIdentificationContextualNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs (sharedRows partition_eval shared_update)
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 19500
set_option maxHeartbeats 2050000

abbrev Rule := Nat × (Nat × Bool)

def move (e : Rule) (a : Nat → Bool) : Nat → Bool :=
  Function.update a e.2.1 (signedValue (a e.1) e.2.2)

def Safe (f : Rows) (e : Rule) : Prop :=
  ∀ a, f.eval a = true → f.eval (move e a) = true

/-- Fix the anchor, then test whether changing only its partner is safe. -/
def allows (out : Rows) (data : Sheet) (flip : Bool) : Bool :=
  Contextual.covers (data.1 ++ phase false (!flip) data.2) out (phase false flip data.2) [[]] &&
    Contextual.covers (data.1 ++ phase true flip data.2) out (phase true (!flip) data.2) [[]]

def certifies (f : Rows) (e : Rule) : Bool :=
  let (out,data) := Contextual.context f e.1 e.2.1
  allows out data e.2.2

theorem phase_model (f : Rows) (x y : Nat) (a : Nat → Bool) (p q : Bool) :
    f.eval (Function.update (Function.update a y q) x p) = true ↔
      (sharedRows f x y).eval a = true ∧ (phase p q (prepare f x y).2).eval a = true := by
  rw [partition_eval,shared_update]
  change _ ↔ (sharedRows f x y).eval a = true ∧
    (phase p q (banks _ x y)).eval a = true
  rw [bank_exact]

private theorem keeps_anchor {out frame : Rows} {data : Banks} {flip : Bool}
    (width : ∀ p q r, r ∈ frame ++ phase p q data → r.length ≤ 2)
    (hit : allows out (frame,data) flip = true)
    (a : Nat → Bool) (p q : Bool) (outside : out.eval a = true) (base : frame.eval a = true)
    (cell : (phase p q data).eval a = true) :
    (phase p (signedValue p flip) data).eval a = true := by
  have rejectEmpty (r : Rows) (h : r.eval a = true ∨ CNF.eval a ([[]] : Rows) = true) :
      r.eval a = true := by simpa using h
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp hit
  cases p
  · by_cases same : q = flip
    · cases flip <;> simpa [signedValue,same] using cell
    · have other : q = !flip := by cases q <;> cases flip <;> simp_all
      have denied := Contextual.covers_sound (width false (!flip)) first
        (by simp [CNF.eval_append,base,← other,cell]) outside
      have yes := rejectEmpty _ denied
      cases flip <;> simpa [signedValue] using yes
  · by_cases same : q = !flip
    · cases flip <;> simpa [signedValue,same] using cell
    · have other : q = flip := by cases q <;> cases flip <;> simp_all
      have denied := Contextual.covers_sound (width true flip) second
        (by simp [CNF.eval_append,base,← other,cell]) outside
      have yes := rejectEmpty _ denied
      cases flip <;> simpa [signedValue] using yes

theorem certifies_safe {f : Rows} {e : Rule}
    (width : ∀ r ∈ f,r.length ≤ 3) (apart : e.1 ≠ e.2.1) (hit : certifies f e = true) :
    Safe f e := by
  obtain ⟨x,y,flip⟩ := e
  change x ≠ y at apart
  intro a holds
  have witness : f.eval (Function.update (Function.update a y (a y)) x (a x)) = true := by
    simpa only [Function.update_eq_self] using holds
  obtain ⟨outside,cell⟩ := (phase_model f x y a (a x) (a y)).mp witness
  have base : (prepare f x y).1.eval a = true := (CNF.eval_eq_true_iff ..).mpr
    fun r hr => (CNF.eval_eq_true_iff ..).mp outside r (List.mem_filter.mp hr).1
  have thin (p q : Bool) (r : Clause') (hr : r ∈ (prepare f x y).1 ++ phase p q (prepare f x y).2) :
      r.length ≤ 2 :=
    (List.mem_append.mp hr).elim (binary_frame_width _ _) (banks_binary width x y p q _)
  have yes := (phase_model f x y a (a x) (signedValue (a x) flip)).mpr
    ⟨outside,keeps_anchor thin hit a (a x) (a y) outside base cell⟩
  have same : Function.update a y (signedValue (a x) flip) x = a x :=
    Function.update_of_ne apart _ _
  have shift : Function.update (Function.update a y (signedValue (a x) flip)) x (a x) =
      Function.update a y (signedValue (a x) flip) := by
    generalize Function.update a y (signedValue (a x) flip) = b at same ⊢
    rw [← same,Function.update_eq_self]
  rw [shift] at yes
  exact yes

#print axioms phase_model
#print axioms certifies_safe

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed
