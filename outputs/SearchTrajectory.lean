import AmortizedBitSearch

/-! A queue trajectory and length bound for attaching the guarded search to a native loop.
    Check with Lean 4.19.0 and AmortizedBitSearch.olean on LEAN_PATH. -/

namespace AmortizedBitSearch

inductive Control (Q : Type) where
  | running (pending : List Q)
  | halted (answer : Bool)
  | off

def advance {A : Type} (f : A → A) : Nat → A → A
  | 0, start => start
  | n + 1, start => f (advance f n start)

theorem advanceFront {A : Type} (f : A → A) (n : Nat) (start : A) :
    advance f (n + 1) start = advance f n (f start) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (advance f (n + 1) start) = f (advance f n (f start))
    rw [ih]

def Control.next {Q : Type} (r : Reducer Q) : Control Q → Control Q
  | .off => .off
  | .halted _ => .off
  | .running pending =>
    match (tick r pending).2 with
    | .inl answer => .halted answer
    | .inr next => .running next

theorem positiveTick {Q : Type} {r : Reducer Q} {satisfies : Q → Prop} {potential : Q → Nat}
    (cert : LocalCertificate r satisfies potential) (pending : List Q) :
    0 < (tick r pending).1 := by
  cases pending with
  | nil => simp [tick]
  | cons q qs => exact cert.positive q

/-- Every successful audit witnesses a live deterministic trajectory. The work
    bound also bounds its number of rounds and the mass held by the queue. -/
theorem runGivesTrajectory {Q : Type} {r : Reducer Q}
    {satisfies : Q → Prop} {potential : Q → Nat}
    (cert : LocalCertificate r satisfies potential) (fuel : Nat) (pending : List Q)
    (answer : Bool) (spent : Nat) (success : run r fuel pending = some (answer, spent)) :
    ∃ rounds, rounds ≤ spent ∧
      advance (Control.next r) rounds (.running pending) = .halted answer ∧
      ∀ i < rounds, ∃ tasks,
        advance (Control.next r) i (.running pending) = .running tasks ∧
        mass potential tasks ≤ mass potential pending := by
  induction fuel generalizing pending answer spent with
  | zero => simp [run] at success
  | succ fuel ih =>
    cases paidStep : tick r pending with
    | mk charge outcome =>
      cases outcome with
      | inl terminal =>
        have eq : (terminal, charge) = (answer, spent) := by
          exact Option.some.inj (by simpa [run, paidStep] using success)
        have answerEq : terminal = answer := congrArg Prod.fst eq
        have costEq : charge = spent := congrArg Prod.snd eq
        subst answer
        subst spent
        have charged : 0 < charge := by simpa [paidStep] using positiveTick cert pending
        refine ⟨1, by omega, ?_, ?_⟩
        · simp [advance, Control.next, paidStep]
        · intro i hi
          have zero : i = 0 := by omega
          subst i
          exact ⟨pending, rfl, Nat.le_refl _⟩
      | inr next =>
        cases tailRun : run r fuel next with
        | none => simp [run, paidStep, tailRun] at success
        | some recorded =>
          obtain ⟨a, t⟩ := recorded
          have eq : (a, charge + t) = (answer, spent) := by
            exact Option.some.inj (by simpa [run, paidStep, tailRun] using success)
          have answerEq : a = answer := congrArg Prod.fst eq
          have costEq : charge + t = spent := congrArg Prod.snd eq
          subst answer
          subst spent
          have specification := tickContract cert pending
          rw [paidStep] at specification
          obtain ⟨positive, budget, _⟩ := specification
          obtain ⟨rounds, roundBound, finish, live⟩ := ih next a t tailRun
          have move : Control.next r (.running pending) = .running next := by
            simp [Control.next, paidStep]
          refine ⟨rounds + 1, by omega, ?_, ?_⟩
          · rw [advanceFront, move]; exact finish
          · intro i hi
            cases i with
            | zero => exact ⟨pending, rfl, Nat.le_refl _⟩
            | succ j =>
              obtain ⟨tasks, reached, bound⟩ := live j (by omega)
              refine ⟨tasks, ?_, by omega⟩
              rw [advanceFront, move]
              exact reached

def controlBits : Control Packet → Packet
  | .off => []
  | .halted b => [false, b]
  | .running qs => true :: encodeStack qs

private theorem nonemptyStack (q : Packet) (qs : List Packet) :
    encodeStack (q :: qs) ≠ [] := by cases q <;> simp [encodeStack, frame]

theorem encodeStackInjective {a b : List Packet} (h : encodeStack a = encodeStack b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => exact False.elim (nonemptyStack y ys h.symm)
  | cons x xs ih =>
    cases b with
    | nil => exact False.elim (nonemptyStack x xs h)
    | cons y ys =>
      have p := congrArg readFrame h
      change readFrame (frame x ++ encodeStack xs) = readFrame (frame y ++ encodeStack ys) at p
      rw [readFrameReturnsSuffix, readFrameReturnsSuffix] at p
      have eq := Option.some.inj p
      have head : x = y := congrArg Prod.fst eq
      have tail : encodeStack xs = encodeStack ys := congrArg (fun a : Packet × Packet × Nat => a.2.1) eq
      rw [head, ih tail]

theorem controlBitsInjective {a b : Control Packet} (h : controlBits a = controlBits b) :
    a = b := by
  cases a <;> cases b <;> simp [controlBits] at h ⊢
  · exact encodeStackInjective h
  · exact h

theorem frameFitsPotential {reduce : Packet → Action Packet} {steps : Packet → Nat}
    {satisfies : Packet → Prop} {potential : Packet → Nat}
    (cert : LocalCertificate (packetReducer reduce steps) satisfies potential) (q : Packet) :
    (frame q).length ≤ potential q := by
  have allowance := cert.localBudget q
  change (1 + (frame q).length + steps q + (encodeStack (reduce q).children).length) +
    mass potential (reduce q).children ≤ potential q at allowance
  omega

/-- Concrete bounds for a machine backend using an end marker: the encoding
    stays nonempty through the result, is empty immediately afterward, and
    uses at most the initial mass plus two tag bits at each live round. -/
theorem packetTraceInterface {reduce : Packet → Action Packet} {steps : Packet → Nat}
    {satisfies : Packet → Prop} {potential : Packet → Nat}
    (cert : LocalCertificate (packetReducer reduce steps) satisfies potential) (input : Packet) :
    ∃ rounds answer,
      rounds ≤ potential input + 1 ∧
      (answer = true ↔ satisfies input) ∧
      advance (Control.next (packetReducer reduce steps)) rounds (.running [input]) = .halted answer ∧
      (∀ i ≤ rounds, (controlBits (advance (Control.next (packetReducer reduce steps)) i
        (.running [input]))).length ≤ potential input + 2) ∧
      (∀ i < rounds, controlBits (advance (Control.next (packetReducer reduce steps)) (i + 1)
        (.running [input])) ≠ []) ∧
      controlBits (advance (Control.next (packetReducer reduce steps)) (rounds + 1)
        (.running [input])) = [] := by
  let r := packetReducer reduce steps
  have enough : mass potential [input] < potential input + 1 := by simp [mass]
  obtain ⟨answer, spent, run, good, cost⟩ := runBounded cert _ [input] enough
  obtain ⟨rounds, roundBound, finish, live⟩ := runGivesTrajectory cert _ [input] answer spent run
  have spentBound : spent ≤ potential input + 1 := by simpa [mass] using cost
  have good' : answer = true ↔ satisfies input := by simpa [hasWitnessCons, HasWitness] using good
  refine ⟨rounds, answer, Nat.le_trans roundBound spentBound, good', finish, ?_, ?_, ?_⟩
  · intro i hi
    by_cases done : i = rounds
    · subst i
      rw [finish]
      change 2 ≤ potential input + 2
      omega
    · obtain ⟨tasks, reach, bound⟩ := live i (by omega)
      rw [reach]
      have encoded : (encodeStack tasks).length ≤ mass potential tasks := by
        rw [serializedChildrenCost]
        exact massMono tasks (fun q _ => frameFitsPotential cert q)
      have below : mass potential tasks ≤ potential input := by simpa [mass] using bound
      change (true :: encodeStack tasks).length ≤ potential input + 2
      simp at *
      omega
  · intro i hi
    by_cases done : i + 1 = rounds
    · rw [done, finish]
      simp [controlBits]
    · obtain ⟨tasks, reach, _⟩ := live (i + 1) (by omega)
      rw [reach]
      simp [controlBits]
  · change controlBits (Control.next r (advance (Control.next r) rounds (.running [input]))) = []
    rw [finish]
    rfl

end AmortizedBitSearch

#print axioms AmortizedBitSearch.runGivesTrajectory
#print axioms AmortizedBitSearch.controlBitsInjective
#print axioms AmortizedBitSearch.packetTraceInterface
