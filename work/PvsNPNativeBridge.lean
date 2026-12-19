import SearchTrajectory
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
This adapter uses cslib-frontier revision 418d34d5ef7e7ddf0fa21d6caba9b4fe30057c18.
A local reducer and native polynomial-time initialization, transition and
readout are explicit hypotheses. The potential is used only for the proof.
-/

namespace PvsNPNativeBridge

open AmortizedBitSearch Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

abbrev EncodedState := Option (Bool ⊕ List Packet)

def asOption : Control Packet ≃ EncodedState where
  toFun
    | .off => none
    | .halted b => some (.inl b)
    | .running tasks => some (.inr tasks)
  invFun
    | none => .off
    | some (.inl b) => .halted b
    | some (.inr tasks) => .running tasks
  left_inv := by intro s; cases s <;> rfl
  right_inv := by
    intro s
    cases s with
    | none => rfl
    | some v => cases v <;> rfl

def encQueue : List Packet ↪ List Bool := encList encBits
def encChoice : Bool ⊕ List Packet ↪ List Bool := encSum encBool encQueue
def encState : EncodedState ↪ List Bool := encOption encChoice

def encControl : Control Packet ↪ List Bool := asOption.toEmbedding.trans encState

private theorem frameEquiv (bits : Packet) :
    Turing.MultiTapeTM.frame bits = AmortizedBitSearch.frame bits := by
  induction bits with
  | nil => rfl
  | cons b rest ih => simp [Turing.MultiTapeTM.frame_cons, AmortizedBitSearch.frame, ih]

private theorem encQueue_equiv (queue : List Packet) :
    encQueue queue = encodeStack queue := by
  induction queue with
  | nil => rfl
  | cons q qs ih =>
    change Turing.MultiTapeTM.frame q ++ encQueue qs = AmortizedBitSearch.frame q ++ encodeStack qs
    rw [frameEquiv, ih]

private theorem encControl_length (s : Control Packet) :
    (encControl s).length ≤ (controlBits s).length + 1 := by
  cases s with
  | off => decide
  | halted b => change 3 ≤ 2 + 1; decide
  | running pending =>
    change (true :: true :: encQueue pending).length ≤ (true :: encodeStack pending).length + 1
    rw [encQueue_equiv]
    simp

private theorem encControl_empty (s : Control Packet) :
    encControl s = [] ↔ controlBits s = [] := by
  cases s with
  | off => rfl
  | halted b =>
    change (true :: false :: encBool b) = [] ↔ [false, b] = []
    simp
  | running qs =>
    change (true :: true :: encQueue qs) = [] ↔ (true :: encodeStack qs) = []
    simp

def startSearch {Input : Type} (makeTask : Input → Packet) (a : Input) : Control Packet :=
  .running [makeTask a]

def outputBit : Control Packet → Bool
  | .halted b => b
  | _ => false

private theorem advance_eq_iterate {A : Type} (f : A → A) (n : Nat) (a : A) :
    advance f n a = (f^[n]) a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [advance, Function.iterate_succ_apply', ih]

/-- Native search with explicit time and space bounds. The loop is implemented
    by the library's multitape Turing-machine iterator. The root potential and
    the stopping round are mathematical bounds and are never computed by the
    machine. -/
theorem compileSearchWithBounds {Input : Type} (encIn : Input ↪ List Bool)
    (makeTask : Input → Packet) (reduce : Packet → Action Packet) (steps : Packet → Nat)
    (satisfies : Packet → Prop) (potential : Packet → Nat) (budget : Nat → Nat)
    (cert : LocalCertificate (packetReducer reduce steps) satisfies potential)
    (rootBound : ∀ a, potential (makeTask a) ≤ budget (encIn a).length)
    (hInit : ComputableInPolyTime (startSearch makeTask) encIn encControl)
    (hStep : ComputableInPolyTime (Control.next (packetReducer reduce steps)) encControl encControl)
    (hOutput : ComputableInPolyTime outputBit encControl encBool) :
    ∃ (f : Input → Bool) (c d : Nat),
      ComputableInTimeAndSpace f encIn encBool
        (fun a => c * (budget (encIn a).length + 2) * (budget (encIn a).length + (encIn a).length + 4) ^ d)
        (fun a => c * (budget (encIn a).length + (encIn a).length + 4) ^ d) ∧
      ∀ a, f a = true ↔ satisfies (makeTask a) := by
  classical
  let step := Control.next (packetReducer reduce steps)
  let initial := startSearch makeTask
  let rounds (a : Input) := Classical.choose (packetTraceInterface cert (makeTask a))
  have trace (a : Input) : ∃ answer,
      rounds a ≤ potential (makeTask a) + 1 ∧
      (answer = true ↔ satisfies (makeTask a)) ∧
      advance step (rounds a) (initial a) = .halted answer ∧
      (∀ i ≤ rounds a, (controlBits (advance step i (initial a))).length ≤
        potential (makeTask a) + 2) ∧
      (∀ i < rounds a, controlBits (advance step (i + 1) (initial a)) ≠ []) ∧
      controlBits (advance step (rounds a + 1) (initial a)) = [] :=
    Classical.choose_spec (packetTraceInterface cert (makeTask a))
  have boundedLength (a : Input) (n : Nat) (hn : n ≤ rounds a) :
      (encControl ((step^[n]) (initial a))).length ≤ potential (makeTask a) + 3 := by
    obtain ⟨_, _, _, _, lengths, _, _⟩ := trace a
    rw [← advance_eq_iterate]
    exact le_trans (encControl_length _) (Nat.add_le_add_right (lengths n hn) 1)
  have nonempty (a : Input) (n : Nat) (hn : n < rounds a) :
      encControl ((step^[n + 1]) (initial a)) ≠ [] := by
    obtain ⟨_, _, _, _, _, live, _⟩ := trace a
    rw [← advance_eq_iterate]
    exact fun empty => live n hn ((encControl_empty _).mp empty)
  have ends (a : Input) : encControl ((step^[rounds a + 1]) (initial a)) = [] := by
    obtain ⟨_, _, _, _, _, _, ending⟩ := trace a
    rw [← advance_eq_iterate]
    exact (encControl_empty _).mpr ending
  obtain ⟨c, d, code⟩ := exists_computableInTimeAndSpace_iterateWhile
    (init := initial) (step := step) (fin := outputBit) (r := rounds)
    (l := fun a => potential (makeTask a) + 3)
    hInit hStep hOutput boundedLength nonempty ends
  have statePower (a : Input) :
      (potential (makeTask a) + 3 + (encIn a).length + 1) ^ d ≤
        (budget (encIn a).length + (encIn a).length + 4) ^ d := by
    have initialBudget := rootBound a
    exact Nat.pow_le_pow_left (by omega) d
  refine ⟨fun a => outputBit ((step^[rounds a]) (initial a)), c, d, ?_, ?_⟩
  · apply ComputableInTimeAndSpace.mono code
    · intro a
      obtain ⟨_, count, _, _, _, _, _⟩ := trace a
      have initialBudget := rootBound a
      exact Nat.mul_le_mul (Nat.mul_le_mul_left c (by omega)) (statePower a)
    · intro a
      exact Nat.mul_le_mul_left c (statePower a)
  · intro a
    obtain ⟨answer, _, correct, halted, _, _, _⟩ := trace a
    change outputBit ((step^[rounds a]) (initial a)) = true ↔ satisfies (makeTask a)
    rw [← advance_eq_iterate, halted]
    exact correct

/-- A polynomial root budget makes the compiled native search polynomial. -/
theorem compileSearch {Input : Type} (encIn : Input ↪ List Bool)
    (makeTask : Input → Packet) (reduce : Packet → Action Packet) (steps : Packet → Nat)
    (satisfies : Packet → Prop) (potential : Packet → Nat) (budget : Nat → Nat)
    (cert : LocalCertificate (packetReducer reduce steps) satisfies potential)
    (hBudget : PolynomiallyBounded budget)
    (rootBound : ∀ a, potential (makeTask a) ≤ budget (encIn a).length)
    (hInit : ComputableInPolyTime (startSearch makeTask) encIn encControl)
    (hStep : ComputableInPolyTime (Control.next (packetReducer reduce steps)) encControl encControl)
    (hOutput : ComputableInPolyTime outputBit encControl encBool) :
    ∃ f : Input → Bool, ComputableInPolyTime f encIn encBool ∧
      ∀ a, f a = true ↔ satisfies (makeTask a) := by
  obtain ⟨f, c, d, native, correct⟩ := compileSearchWithBounds encIn makeTask reduce steps
    satisfies potential budget cert rootBound hInit hStep hOutput
  have timeBound : PolynomiallyBounded (fun n => c * (budget n + 2) * (budget n + n + 4) ^ d) :=
    ((PolynomiallyBounded.const c).mul (hBudget.add (PolynomiallyBounded.const 2))).mul
      (((hBudget.add PolynomiallyBounded.id).add (PolynomiallyBounded.const 4)).pow d)
  exact ⟨f, native.computableInPolyTime timeBound, correct⟩

/-- This is the exact 3-SAT completion criterion on the library's encoding. -/
theorem P_eq_NP_of_threeSAT_decider (f : CNF Nat → Bool)
    (native : ComputableInPolyTime f encCNF encBool)
    (correct : ∀ a, f a = true ↔ a ∈ ThreeSAT)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  ThreeSAT_npComplete.P_eq_NP_of_mem_P
    (mem_P.mpr ⟨f, native, fun a => (correct a).symm⟩) enc

/-- Combine the two halves, retaining the still-open assumptions on a genuine
    uniform 3-SAT reducer and on its machine implementation. -/
theorem P_eq_NP_if_certified_threeSAT_reducer
    (makeTask : CNF Nat → Packet) (reduce : Packet → Action Packet)
    (steps : Packet → Nat) (satisfies : Packet → Prop)
    (potential : Packet → Nat) (budget : Nat → Nat)
    (cert : LocalCertificate (packetReducer reduce steps) satisfies potential)
    (hBudget : PolynomiallyBounded budget)
    (rootBound : ∀ formula, potential (makeTask formula) ≤ budget (encCNF formula).length)
    (hInit : ComputableInPolyTime (startSearch makeTask) encCNF encControl)
    (hStep : ComputableInPolyTime (Control.next (packetReducer reduce steps)) encControl encControl)
    (hOutput : ComputableInPolyTime outputBit encControl encBool)
    (means : ∀ formula, satisfies (makeTask formula) ↔ formula ∈ ThreeSAT)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  obtain ⟨decideFormula, native, correct⟩ := compileSearch encCNF makeTask reduce steps satisfies
    potential budget cert hBudget rootBound hInit hStep hOutput
  exact P_eq_NP_of_threeSAT_decider decideFormula native (fun a => (correct a).trans (means a)) enc
end PvsNPNativeBridge

#print axioms PvsNPNativeBridge.compileSearchWithBounds
#print axioms PvsNPNativeBridge.compileSearch
#print axioms PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider

#print axioms PvsNPNativeBridge.P_eq_NP_if_certified_threeSAT_reducer

