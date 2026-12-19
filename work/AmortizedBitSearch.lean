import Std

/-!
Lean 4.19.0, no Mathlib dependency. Check with lean AmortizedBitSearch.lean.

The worklist theorem proves total charged work and correctness of an executable
scheduler. The terminal bit costs one. Every other charge includes local
reduction and the dispatcher. The packet specialization explicitly charges
all input-frame reads and child-frame writes. Connecting a concrete reducer
and dispatcher to a single finite-tape machine is a separate obligation.
-/

namespace AmortizedBitSearch

def mass {Q : Type} (weight : Q → Nat) : List Q → Nat
  | [] => 0
  | x :: xs => weight x + mass weight xs

theorem massAppend {Q : Type} (w : Q → Nat) (xs ys : List Q) :
    mass w (xs ++ ys) = mass w xs + mass w ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih, Nat.add_assoc]

theorem massScale {Q : Type} (scale : Nat) (w : Q → Nat) (xs : List Q) :
    mass (fun x => scale * w x) xs = scale * mass w xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih, Nat.mul_add]

theorem massMono {Q : Type} {left right : Q → Nat} (xs : List Q)
    (pointwise : ∀ x ∈ xs, left x ≤ right x) :
    mass left xs ≤ mass right xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    exact Nat.add_le_add (pointwise x (by simp))
      (ih (fun y hy => pointwise y (List.mem_cons_of_mem x hy)))

def HasWitness {Q : Type} (satisfies : Q → Prop) (pending : List Q) : Prop :=
  ∃ x, x ∈ pending ∧ satisfies x

theorem hasWitnessCons {Q : Type} (satisfies : Q → Prop) (q : Q) (qs : List Q) :
    HasWitness satisfies (q :: qs) ↔ satisfies q ∨ HasWitness satisfies qs := by
  constructor
  · rintro ⟨x, belongs, hx⟩
    rcases List.mem_cons.mp belongs with same | tail
    · exact Or.inl (same ▸ hx)
    · exact Or.inr ⟨x, tail, hx⟩
  · rintro (hq | ⟨x, tail, hx⟩)
    · exact ⟨q, by simp, hq⟩
    · exact ⟨x, List.mem_cons_of_mem q tail, hx⟩

theorem hasWitnessAppend {Q : Type} (satisfies : Q → Prop) (a b : List Q) :
    HasWitness satisfies (a ++ b) ↔ HasWitness satisfies a ∨ HasWitness satisfies b := by
  constructor
  · rintro ⟨x, belongs, hx⟩
    exact (List.mem_append.mp belongs).elim (fun ha => Or.inl ⟨x, ha, hx⟩)
      (fun hb => Or.inr ⟨x, hb, hx⟩)
  · rintro (⟨x, belongs, hx⟩ | ⟨x, belongs, hx⟩)
    · exact ⟨x, List.mem_append.mpr (Or.inl belongs), hx⟩
    · exact ⟨x, List.mem_append.mpr (Or.inr belongs), hx⟩

inductive Action (Q : Type) where
  | answer (value : Bool)
  | branch (children : List Q)

def Action.children {Q : Type} : Action Q → List Q
  | .answer _ => []
  | .branch qs => qs

def Action.Correct {Q : Type} (satisfies : Q → Prop) (q : Q) : Action Q → Prop
  | .answer b => (b = true ↔ satisfies q)
  | .branch qs => (satisfies q ↔ HasWitness satisfies qs)

structure Reducer (Q : Type) where
  reduce : Q → Action Q
  charge : Q → Nat

def tick {Q : Type} (r : Reducer Q) (pending : List Q) : Nat × (Bool ⊕ List Q) :=
  match pending with
  | [] => (1, .inl false)
  | x :: xs =>
    (r.charge x,
      match r.reduce x with
      | .answer true => .inl true
      | .answer false => .inr xs
      | .branch children => .inr (children ++ xs))

/-- A failed fuel audit returns none. Fuel counts calls to tick; the second
    component of a successful result is the sum of their charged costs. -/
def run {Q : Type} (r : Reducer Q) : Nat → List Q → Option (Bool × Nat)
  | 0, _ => none
  | fuel + 1, pending =>
    let (charged, step) := tick r pending
    match step with
    | .inl answer => some (answer, charged)
    | .inr next => (run r fuel next).map (fun (answer, rest) => (answer, charged + rest))

structure LocalCertificate {Q : Type} (r : Reducer Q)
    (satisfies : Q → Prop) (potential : Q → Nat) : Prop where
  correct : ∀ q, (r.reduce q).Correct satisfies q
  positive : ∀ q, 0 < r.charge q
  localBudget : ∀ q, r.charge q + mass potential (r.reduce q).children ≤ potential q

theorem tickContract {Q : Type} {r : Reducer Q}
    {satisfies : Q → Prop} {potential : Q → Nat}
    (cert : LocalCertificate r satisfies potential) (pending : List Q) :
    match tick r pending with
    | (charged, .inl answer) =>
      charged ≤ mass potential pending + 1 ∧ (answer = true ↔ HasWitness satisfies pending)
    | (charged, .inr next) =>
      0 < charged ∧ charged + mass potential next ≤ mass potential pending ∧
        (HasWitness satisfies next ↔ HasWitness satisfies pending) := by
  cases pending with
  | nil => simp [tick, mass, HasWitness]
  | cons q qs =>
    have correct := cert.correct q
    have localBudget := cert.localBudget q
    have positive := cert.positive q
    cases action : r.reduce q with
    | answer b =>
      rw [action] at correct localBudget
      cases b with
      | false =>
        change (false = true ↔ satisfies q) at correct
        have no : ¬ satisfies q := fun h => Bool.false_ne_true (correct.mpr h)
        have budget : r.charge q ≤ potential q := by
          simpa [Action.children, mass] using localBudget
        simpa [tick, action, mass, hasWitnessCons, no] using
          (show 0 < r.charge q ∧ r.charge q + mass potential qs ≤ potential q + mass potential qs
            from ⟨positive, Nat.add_le_add_right budget _⟩)
      | true =>
        change (true = true ↔ satisfies q) at correct
        have yes := correct.mp rfl
        have budget : r.charge q ≤ potential q := by
          simpa [Action.children, mass] using localBudget
        have cost : r.charge q ≤ potential q + mass potential qs + 1 := by omega
        simp [tick, action, mass, hasWitnessCons, yes, cost]
    | branch children =>
      rw [action] at correct localBudget
      change (satisfies q ↔ HasWitness satisfies children) at correct
      have budget : r.charge q + mass potential children ≤ potential q := localBudget
      have cost : r.charge q + (mass potential children + mass potential qs) ≤
          potential q + mass potential qs := by omega
      simp only [tick, action, massAppend, mass, hasWitnessAppend, hasWitnessCons, correct]
      exact ⟨positive, cost, True.intro⟩

/-- Total scheduler work is bounded by the initial mass, plus the terminal bit.
    This holds for every execution, including a complete unsuccessful search. -/
theorem runBounded {Q : Type} {r : Reducer Q}
    {satisfies : Q → Prop} {potential : Q → Nat}
    (cert : LocalCertificate r satisfies potential) (fuel : Nat) (pending : List Q)
    (enough : mass potential pending < fuel) :
    ∃ answer cost, run r fuel pending = some (answer, cost) ∧
      (answer = true ↔ HasWitness satisfies pending) ∧ cost ≤ mass potential pending + 1 := by
  induction fuel generalizing pending with
  | zero => omega
  | succ fuel ih =>
    have specification := tickContract cert pending
    cases performed : tick r pending with
    | mk charged step =>
      cases step with
      | inl answer =>
        rw [performed] at specification
        exact ⟨answer, charged, by simp [run, performed], specification.2, specification.1⟩
      | inr next =>
        rw [performed] at specification
        obtain ⟨positive, cost, preserved⟩ := specification
        have nextEnough : mass potential next < fuel := by omega
        obtain ⟨answer, spent, succeeds, correct, bound⟩ := ih next nextEnough
        refine ⟨answer, charged + spent, ?_, correct.trans preserved, ?_⟩
        · simp [run, performed, succeeds]
        · omega

/-- An executable control loop without a computed fuel bound. The potential
    is used only in the well-founded termination argument. -/
def runToHalt {Q : Type} (r : Reducer Q) (satisfies : Q → Prop) (potential : Q → Nat)
    (cert : LocalCertificate r satisfies potential) (pending : List Q) : Bool × Nat :=
  match _performed : tick r pending with
  | (charge, .inl answer) => (answer, charge)
  | (charge, .inr next) =>
    let result := runToHalt r satisfies potential cert next
    (result.1, charge + result.2)
termination_by mass potential pending
decreasing_by
  have specification := tickContract cert pending
  rw [_performed] at specification
  obtain ⟨positive, paid, _⟩ := specification
  omega

theorem runToHaltAgrees {Q : Type} {r : Reducer Q} {satisfies : Q → Prop}
    {potential : Q → Nat} (cert : LocalCertificate r satisfies potential)
    (fuel : Nat) (pending : List Q) (enough : mass potential pending < fuel) :
    run r fuel pending = some (runToHalt r satisfies potential cert pending) := by
  induction fuel generalizing pending with
  | zero => omega
  | succ fuel ih =>
    rw [runToHalt.eq_def]
    cases performed : tick r pending with
    | mk charge result =>
      cases result with
      | inl answer => simp [run, performed]
      | inr next =>
        have step := tickContract cert pending
        rw [performed] at step
        obtain ⟨positive, paid, _⟩ := step
        have nextEnough : mass potential next < fuel := by omega
        simp [run, performed, ih next nextEnough]

/-- Two different potential proofs do not change any decision or work count. -/
theorem runToHaltIndependentOfPotential {Q : Type} {r : Reducer Q}
    {satisfies : Q → Prop} {left right : Q → Nat}
    (certLeft : LocalCertificate r satisfies left)
    (certRight : LocalCertificate r satisfies right) (pending : List Q) :
    runToHalt r satisfies left certLeft pending = runToHalt r satisfies right certRight pending := by
  let fuel := max (mass left pending) (mass right pending) + 1
  have leftEnough : mass left pending < fuel := by
    have le := Nat.le_max_left (mass left pending) (mass right pending)
    dsimp [fuel]
    omega
  have rightEnough : mass right pending < fuel := by
    have le := Nat.le_max_right (mass left pending) (mass right pending)
    dsimp [fuel]
    omega
  exact Option.some.inj ((runToHaltAgrees certLeft fuel pending leftEnough).symm.trans
    (runToHaltAgrees certRight fuel pending rightEnough))
/-- A strict rational contraction supplies slack at one higher exponent.
    All arithmetic is in Nat, with no rounding assumptions. -/
theorem extraPowerPaysLocalWork {Q : Type} (mu : Q → Nat) (q : Q) (qs : List Q)
    (p denominator numerator constant overhead : Nat) (strict : numerator < denominator)
    (contract : ∀ x ∈ qs, denominator * mu x ≤ numerator * mu q)
    (conserve : mass (fun x => mu x ^ p) qs ≤ mu q ^ p)
    (charge : overhead ≤ constant * mu q ^ (p + 1)) :
    overhead + mass (fun x => denominator * constant * mu x ^ (p + 1)) qs ≤
      denominator * constant * mu q ^ (p + 1) := by
  have boundTerms :
      mass (fun x => denominator * mu x ^ (p + 1)) qs ≤
        mass (fun x => (numerator * mu q) * mu x ^ p) qs := by
    apply massMono
    intro x hx
    have mul := Nat.mul_le_mul_right (mu x ^ p) (contract x hx)
    simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using mul
  have dsum : denominator * mass (fun x => mu x ^ (p + 1)) qs ≤
      numerator * mu q ^ (p + 1) := by
    rw [massScale, massScale] at boundTerms
    calc
      _ ≤ (numerator * mu q) * mass (fun x => mu x ^ p) qs := boundTerms
      _ ≤ (numerator * mu q) * mu q ^ p := Nat.mul_le_mul_left _ conserve
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
  have scale :
      mass (fun x => denominator * constant * mu x ^ (p + 1)) qs =
        constant * (denominator * mass (fun x => mu x ^ (p + 1)) qs) := by
    rw [massScale]
    ac_rfl
  have next : numerator + 1 ≤ denominator := by omega
  rw [scale]
  calc
    _ ≤ constant * mu q ^ (p + 1) + constant * (numerator * mu q ^ (p + 1)) :=
      Nat.add_le_add charge (Nat.mul_le_mul_left _ dsum)
    _ = constant * ((numerator + 1) * mu q ^ (p + 1)) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_comm]
    _ ≤ constant * (denominator * mu q ^ (p + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ next)
    _ = _ := by ac_rfl

/-- Bridge the original size contraction and mass hypotheses to the
    charged-work certificate for every node, including terminal nodes. -/
theorem certificateFromShrink {Q : Type} (r : Reducer Q) (satisfies : Q → Prop)
    (mu : Q → Nat) (p d k c : Nat) (strict : k < d)
    (correct : ∀ q, (r.reduce q).Correct satisfies q)
    (positive : ∀ q, 0 < r.charge q)
    (contract : ∀ q x, x ∈ (r.reduce q).children → d * mu x ≤ k * mu q)
    (conserve : ∀ q, mass (fun x => mu x ^ p) (r.reduce q).children ≤ mu q ^ p)
    (charge : ∀ q, r.charge q ≤ c * mu q ^ (p + 1)) :
    LocalCertificate r satisfies (fun x => d * c * mu x ^ (p + 1)) :=
  ⟨correct, positive, fun q => extraPowerPaysLocalWork mu q (r.reduce q).children
    p d k c (r.charge q) strict (contract q) (conserve q) (charge q)⟩

/-- For a fixed exponent on the encoded input size, the resulting work bound
    is an explicit polynomial. No recursive depth factor is multiplied in. -/
theorem rootPolynomial {Q : Type} {r : Reducer Q} {satisfies : Q → Prop}
    (mu inputBits : Q → Nat) (p d c coefficient exponent : Nat)
    (cert : LocalCertificate r satisfies (fun x => d * c * mu x ^ (p + 1)))
    (init : ∀ q, mu q ≤ coefficient * (inputBits q + 1) ^ exponent) (q : Q) :
    ∃ answer spent, run r (d * c * mu q ^ (p + 1) + 1) [q] = some (answer, spent) ∧
      (answer = true ↔ satisfies q) ∧
      spent ≤ d * c * (coefficient * (inputBits q + 1) ^ exponent) ^ (p + 1) + 1 := by
  have enough : mass (fun x => d * c * mu x ^ (p + 1)) [q] < d * c * mu q ^ (p + 1) + 1 := by
    simp [mass]
  obtain ⟨answer, cost, runs, correct, hBound⟩ := runBounded cert _ [q] enough
  have powBound := Nat.pow_le_pow_left (init q) (p + 1)
  have raw : cost ≤ d * c * mu q ^ (p + 1) + 1 := by simpa [mass] using hBound
  refine ⟨answer, cost, runs, ?_, Nat.le_trans raw ?_⟩
  · simpa [hasWitnessCons, HasWitness] using correct
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ powBound) _

abbrev Packet := List Bool

/-- A 0 tag ends a frame. A 1 tag is followed by one data bit. -/
def frame : Packet → Packet
  | [] => [false]
  | b :: rest => true :: b :: frame rest

def encodeStack : List Packet → Packet
  | [] => []
  | word :: rest => frame word ++ encodeStack rest

def readFrame : Packet → Option (Packet × Packet × Nat)
  | [] => none
  | false :: rest => some ([], rest, 1)
  | [true] => none
  | true :: bit :: rest => (readFrame rest).map (fun (word, tail, reads) =>
      (bit :: word, tail, 2 + reads))

theorem frameLength (word : Packet) : (frame word).length = 2 * word.length + 1 := by
  induction word with
  | nil => decide
  | cons bit tail ih =>
    simp [frame, ih]
    omega

theorem readFrameReturnsSuffix (word suffix : Packet) :
    readFrame (frame word ++ suffix) = some (word, suffix, (frame word).length) := by
  induction word with
  | nil => rfl
  | cons bit tail ih =>
    change (readFrame (frame tail ++ suffix)).map (fun (word, suffix, reads) =>
      (bit :: word, suffix, 2 + reads)) = some (bit :: tail, suffix, (frame (bit :: tail)).length)
    simp [ih, frame, Nat.add_comm, Nat.add_left_comm]

theorem serializedChildrenCost (children : List Packet) :
    (encodeStack children).length = mass (fun p => (frame p).length) children := by
  induction children with
  | nil => rfl
  | cons q qs ih => simp [encodeStack, mass, ih]

/-- Explicit charges for one dispatch, popping a query, the kernel, and
    pushing child frames. The kernel's claimed steps must be certified by a
    finite-machine implementation before drawing a complexity-class result. -/
def packetReducer (reduce : Packet → Action Packet) (kernelSteps : Packet → Nat) :
    Reducer Packet where
  reduce := reduce
  charge := fun q => 1 + (frame q).length + kernelSteps q +
    (encodeStack (reduce q).children).length

theorem packetChargeIncludesWrites (reduce : Packet → Action Packet)
    (kernelSteps : Packet → Nat) (q : Packet) :
    (packetReducer reduce kernelSteps).charge q =
      1 + (frame q).length + kernelSteps q + mass (fun b => (frame b).length) (reduce q).children := by
  simp [packetReducer, serializedChildrenCost]

theorem encodeStackAppend (a b : List Packet) :
    encodeStack (a ++ b) = encodeStack a ++ encodeStack b := by
  induction a with
  | nil => simp [encodeStack]
  | cons x xs ih => simp [encodeStack, ih, List.append_assoc]

def encodeOutcome : Bool ⊕ List Packet → Bool ⊕ Packet
  | .inl b => .inl b
  | .inr pending => .inr (encodeStack pending)

/-- Dispatch directly on the serialized bit stack. A malformed frame causes
    a failed audit. Reading an intact frame does not scan the remaining queue. -/
def wireTick (reduce : Packet → Action Packet) (kernelSteps : Packet → Nat)
    (queue : Packet) : Option (Nat × (Bool ⊕ Packet)) :=
  if queue = [] then some (1, .inl false)
  else
    (readFrame queue).map fun (q, tail, reads) =>
      let action := reduce q
      let writes := encodeStack action.children
      (1 + reads + kernelSteps q + writes.length,
        match action with
        | .answer true => .inl true
        | .answer false => .inr tail
        | .branch _ => .inr (writes ++ tail))

theorem wireTickRefines (reduce : Packet → Action Packet) (kernelSteps : Packet → Nat)
    (pending : List Packet) :
    wireTick reduce kernelSteps (encodeStack pending) =
      some (let (charge, outcome) := tick (packetReducer reduce kernelSteps) pending
            (charge, encodeOutcome outcome)) := by
  cases pending with
  | nil => rfl
  | cons q qs =>
    have nonempty : encodeStack (q :: qs) ≠ [] := by cases q <;> simp [encodeStack, frame]
    have parsed : readFrame (encodeStack (q :: qs)) =
        some (q, encodeStack qs, (frame q).length) := readFrameReturnsSuffix q (encodeStack qs)
    cases action : reduce q with
    | answer b =>
      cases b <;> simp [wireTick, tick, packetReducer, nonempty, parsed, action, encodeOutcome]
    | branch children =>
      simp [wireTick, tick, packetReducer, nonempty, parsed, action, Action.children,
        encodeOutcome, encodeStackAppend]

def wireRun (reduce : Packet → Action Packet) (kernelSteps : Packet → Nat) :
    Nat → Packet → Option (Bool × Nat)
  | 0, _ => none
  | fuel + 1, queue => do
    let (charge, outcome) ← wireTick reduce kernelSteps queue
    match outcome with
    | .inl answer => some (answer, charge)
    | .inr tail => (wireRun reduce kernelSteps fuel tail).map (fun (answer, rest) => (answer, charge + rest))

theorem wireRunRefines (reduce : Packet → Action Packet) (kernelSteps : Packet → Nat)
    (fuel : Nat) (pending : List Packet) :
    wireRun reduce kernelSteps fuel (encodeStack pending) =
      run (packetReducer reduce kernelSteps) fuel pending := by
  induction fuel generalizing pending with
  | zero => rfl
  | succ fuel ih =>
    cases action : tick (packetReducer reduce kernelSteps) pending with
    | mk charge result =>
      cases result with
      | inl answer => simp [wireRun, wireTickRefines, action, encodeOutcome, run]
      | inr pending' => simp [wireRun, wireTickRefines, action, encodeOutcome, run, ih]

/-- The same exact polynomial bound holds for the executable framed scheduler.
    The result concerns its declared kernel and dispatcher bit charges. -/
theorem wireRootPolynomial (reduce : Packet → Action Packet) (kernelSteps : Packet → Nat)
    (satisfies : Packet → Prop) (mu : Packet → Nat) (p d c coefficient exponent : Nat)
    (cert : LocalCertificate (packetReducer reduce kernelSteps) satisfies
      (fun x => d * c * mu x ^ (p + 1)))
    (init : ∀ x, mu x ≤ coefficient * (x.length + 1) ^ exponent) (input : Packet) :
    ∃ answer spent, wireRun reduce kernelSteps (d * c * mu input ^ (p + 1) + 1)
        (frame input) = some (answer, spent) ∧
      (answer = true ↔ satisfies input) ∧
      spent ≤ d * c * (coefficient * (input.length + 1) ^ exponent) ^ (p + 1) + 1 := by
  obtain ⟨answer, cost, runs, good, bound⟩ :=
    rootPolynomial mu List.length p d c coefficient exponent cert init input
  refine ⟨answer, cost, ?_, good, bound⟩
  have encoded : encodeStack [input] = frame input := by simp [encodeStack]
  rw [← encoded, wireRunRefines]
  exact runs

/-- Start with the raw word and charge writing its initial frame as well. -/
def startWireRun (reduce : Packet → Action Packet) (kernelSteps : Packet → Nat)
    (fuel : Nat) (input : Packet) : Option (Bool × Nat) :=
  (wireRun reduce kernelSteps fuel (frame input)).map fun (answer, spent) =>
    (answer, (frame input).length + spent)

theorem startWirePolynomial (reduce : Packet → Action Packet) (kernelSteps : Packet → Nat)
    (satisfies : Packet → Prop) (mu : Packet → Nat) (p d c coefficient exponent : Nat)
    (cert : LocalCertificate (packetReducer reduce kernelSteps) satisfies
      (fun x => d * c * mu x ^ (p + 1)))
    (init : ∀ x, mu x ≤ coefficient * (x.length + 1) ^ exponent) (input : Packet) :
    ∃ answer spent, startWireRun reduce kernelSteps (d * c * mu input ^ (p + 1) + 1) input =
      some (answer, spent) ∧ (answer = true ↔ satisfies input) ∧
        spent ≤ 2 * input.length + 1 +
          (d * c * (coefficient * (input.length + 1) ^ exponent) ^ (p + 1) + 1) := by
  obtain ⟨answer, cost, completed, correct, bound⟩ :=
    wireRootPolynomial reduce kernelSteps satisfies mu p d c coefficient exponent cert init input
  refine ⟨answer, (frame input).length + cost, ?_, correct, ?_⟩
  · simp [startWireRun, completed]
  · rw [frameLength]
    exact Nat.add_le_add_left bound _
private def tableLookUp : Packet → Bool
  | [false, true] => true
  | _ => false

private def testReducer : Packet → Action Packet
  | [true, true] => .branch [[true], [false, true], [true, false]]
  | [false, false] => .branch [[true], [true, false]]
  | other => .answer (tableLookUp other)

-- Success short-circuits before reading the last pending frame. An unsuccessful
-- run exhausts the stack and pays the terminal bit as well.
example : wireRun testReducer (fun _ => 1) 10 (frame [true, true]) = some (true, 32) := by decide
example : wireRun testReducer (fun _ => 1) 10 (frame [false, false]) = some (false, 28) := by decide
example : wireRun testReducer (fun _ => 1) 10 [true] = none := by decide
end AmortizedBitSearch

#print axioms AmortizedBitSearch.runBounded
#print axioms AmortizedBitSearch.extraPowerPaysLocalWork
#print axioms AmortizedBitSearch.certificateFromShrink
#print axioms AmortizedBitSearch.rootPolynomial
#print axioms AmortizedBitSearch.readFrameReturnsSuffix
#print axioms AmortizedBitSearch.packetChargeIncludesWrites

#print axioms AmortizedBitSearch.wireRunRefines
#print axioms AmortizedBitSearch.wireRootPolynomial

#print axioms AmortizedBitSearch.runToHaltAgrees
#print axioms AmortizedBitSearch.runToHaltIndependentOfPotential

#print axioms AmortizedBitSearch.startWirePolynomial
