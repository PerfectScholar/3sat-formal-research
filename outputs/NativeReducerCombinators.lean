import PvsNPNativeBridge

/-! Compile the worklist's option tags, stack operations and readout from
    established native-machine combinators. -/

namespace PvsNPNativeBridge

open AmortizedBitSearch Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

def viewAction : Action Packet → Bool ⊕ List Packet
  | .answer b => .inl b
  | .branch tasks => .inr tasks

def markedAnswer (b : Bool) : EncodedState := some (.inl b)
def markedPending (tasks : List Packet) : EncodedState := some (.inr tasks)

private theorem polyMarkedAnswer : ComputableInPolyTime markedAnswer encBool encState :=
  (ComputableInPolyTime.optionSome encChoice).comp (ComputableInPolyTime.sumInl encBool encQueue)

private theorem polyMarkedPending : ComputableInPolyTime markedPending encQueue encState :=
  (ComputableInPolyTime.optionSome encChoice).comp (ComputableInPolyTime.sumInr encBool encQueue)

private def onPending (reduce : Packet → Action Packet) (qs : List Packet) : EncodedState :=
  if qs.isEmpty then markedAnswer false
  else (viewAction (reduce (qs.headD []))).elim
    (fun b => if b then markedAnswer true else markedPending qs.tail)
    (fun children => markedPending (children ++ qs.tail))

private def onActive (reduce : Packet → Action Packet) : Bool ⊕ List Packet → EncodedState :=
  Sum.elim (fun _ => none) (onPending reduce)

def nativeTick (reduce : Packet → Action Packet) (state : EncodedState) : EncodedState :=
  state.elim none (onActive reduce)

theorem nativeTickCorresponds (reduce : Packet → Action Packet) (steps : Packet → Nat)
    (s : Control Packet) : nativeTick reduce (asOption s) =
      asOption (Control.next (packetReducer reduce steps) s) := by
  cases s with
  | off => rfl
  | halted _ => rfl
  | running pending =>
    cases pending with
    | nil => rfl
    | cons q qs =>
      cases h : reduce q with
      | answer b => cases b <;> simp [nativeTick, onActive, onPending, asOption, Control.next, tick, packetReducer,
          viewAction, markedAnswer, markedPending, h]
      | branch children => simp [nativeTick, onActive, onPending, asOption, Control.next, tick, packetReducer,
          viewAction, markedAnswer, markedPending, h]

theorem nativeTickPolynomial (reduce : Packet → Action Packet)
    (hReduce : ComputableInPolyTime (fun word => viewAction (reduce word)) encBits encChoice) :
    ComputableInPolyTime (nativeTick reduce) encState encState := by
  have branch : ComputableInPolyTime
      (fun qs : List Packet => (viewAction (reduce (qs.headD []))).elim
        (fun b => if b then markedAnswer true else markedPending qs.tail)
        (fun children => markedPending (children ++ qs.tail))) encQueue encState := by
    apply ComputableInPolyTime.sumElimWithInput
    · exact hReduce.comp (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) [])
    · have b := ComputableInPolyTime.snd encQueue encBool
      have tail := (ComputableInPolyTime.listTail encBits).comp (ComputableInPolyTime.fst encQueue encBool)
      exact b.ite (ComputableInPolyTime.const (markedAnswer true)) (polyMarkedPending.comp tail)
    · have kids := ComputableInPolyTime.snd encQueue encQueue
      have tail := (ComputableInPolyTime.listTail encBits).comp (ComputableInPolyTime.fst encQueue encQueue)
      exact polyMarkedPending.comp (ComputableInPolyTime.listAppend' kids tail)
  have pending : ComputableInPolyTime (onPending reduce) encQueue encState :=
    (ComputableInPolyTime.listIsEmpty' encBits).ite
      (ComputableInPolyTime.const (markedAnswer false)) branch
  have someBranch : ComputableInPolyTime (onActive reduce) encChoice encState :=
    ComputableInPolyTime.sumElim (ComputableInPolyTime.const none (encIn := encBool)) pending
  exact ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : EncodedState) (x : Bool ⊕ List Packet) => onActive reduce x)
    (ComputableInPolyTime.id' (encIn := encState))
    (ComputableInPolyTime.const none)
    (someBranch.comp (ComputableInPolyTime.snd encState encChoice))

private theorem viewPolynomial : ComputableInPolyTime asOption encControl encState :=
  ComputableInPolyTime.of_eq (fun _ => rfl)

theorem controlStepPolynomial (reduce : Packet → Action Packet) (steps : Packet → Nat)
    (hReduce : ComputableInPolyTime (fun word => viewAction (reduce word)) encBits encChoice) :
    ComputableInPolyTime (Control.next (packetReducer reduce steps)) encControl encControl :=
  ((nativeTickPolynomial reduce hReduce).comp viewPolynomial).of_enc_eq
    (fun s => congrArg encState (nativeTickCorresponds reduce steps s).symm)

theorem initializePolynomial {Input : Type} (encIn : Input ↪ List Bool)
    (makeTask : Input → Packet) (hTask : ComputableInPolyTime makeTask encIn encBits) :
    ComputableInPolyTime (startSearch makeTask) encIn encControl :=
  (polyMarkedPending.comp (ComputableInPolyTime.cons' hTask
      (ComputableInPolyTime.const []))).of_enc_eq (fun _ => rfl)

theorem finishPolynomial : ComputableInPolyTime outputBit encControl encBool := by
  have someBranch := ComputableInPolyTime.sumElim
    (ComputableInPolyTime.id' (encIn := encBool))
    (ComputableInPolyTime.const false (encIn := encQueue))
  have encoded := ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : EncodedState) x => Sum.elim (fun b => b) (fun _ => false) x)
    (ComputableInPolyTime.id' (encIn := encState))
    (ComputableInPolyTime.const false)
    (someBranch.comp (ComputableInPolyTime.snd encState encChoice))
  exact (encoded.comp viewPolynomial).of_enc_eq (by intro s; cases s <;> rfl)

/-- Only the genuine local reducer, task creation and mathematical budget
    certificate remain. No native dispatcher proof is assumed here. -/
theorem P_eq_NP_if_native_reducer
    (makeTask : CNF Nat → Packet) (reduce : Packet → Action Packet)
    (steps : Packet → Nat) (satisfies : Packet → Prop)
    (potential : Packet → Nat) (budget : Nat → Nat)
    (cert : LocalCertificate (packetReducer reduce steps) satisfies potential)
    (hBudget : PolynomiallyBounded budget)
    (rootBound : ∀ formula, potential (makeTask formula) ≤ budget (encCNF formula).length)
    (hTask : ComputableInPolyTime makeTask encCNF encBits)
    (hReduce : ComputableInPolyTime (fun word => viewAction (reduce word)) encBits encChoice)
    (means : ∀ formula, satisfies (makeTask formula) ↔ formula ∈ ThreeSAT)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_if_certified_threeSAT_reducer makeTask reduce steps satisfies potential budget
    cert hBudget rootBound (initializePolynomial encCNF makeTask hTask)
    (controlStepPolynomial reduce steps hReduce) finishPolynomial means enc

end PvsNPNativeBridge

#print axioms PvsNPNativeBridge.P_eq_NP_if_native_reducer

