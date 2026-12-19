import BlockRepresentatives
import FlipNormalization

/-!
Lean 4.19.0. Compile GuardedAffineResearch.lean, BlockRepresentatives.lean
and FlipNormalization.lean into the same directory and put that directory
in LEAN_PATH before compiling this module.
-/

namespace TransportMasks

open FlipNormalization

def FixedMove {V : Type} (allowed source target : Assignment V → Prop) : Prop :=
  ∃ mask, allowed mask ∧ ∀ a, source a → target (xor a mask)

def AdaptiveMove {V : Type} (allowed source target : Assignment V → Prop) : Prop :=
  ∀ a, source a → ∃ mask, allowed mask ∧ target (xor a mask)

def OrbitSaturation {V : Type} (allowed state : Assignment V → Prop) (a : Assignment V) : Prop :=
  ∃ mask, allowed mask ∧ state (xor a mask)

private theorem xorZero {V : Type} (a : Assignment V) : xor a (fun _ => false) = a := by
  funext v
  simp [FlipNormalization.xor]

private theorem zeroXor {V : Type} (a : Assignment V) : xor (fun _ => false) a = a := by
  funext v
  simp [FlipNormalization.xor]

private theorem xorAssoc {V : Type} (a b c : Assignment V) :
    xor (xor a b) c = xor a (xor b c) := by
  funext i
  exact Bool.xor_assoc (a i) (b i) (c i)

theorem fixedMoveReflexive {V : Type} (allowed state : Assignment V → Prop)
    (zero : allowed (fun _ => false)) : FixedMove allowed state state :=
  ⟨fun _ => false, zero, fun a ha => by simpa [xorZero] using ha⟩

theorem fixedMoveTransitive {V : Type} {allowed p q r : Assignment V → Prop}
    (closed : ∀ a b, allowed a → allowed b → allowed (xor a b))
    (pq : FixedMove allowed p q) (qr : FixedMove allowed q r) :
    FixedMove allowed p r := by
  obtain ⟨m, hm, movePQ⟩ := pq
  obtain ⟨n, hn, moveQR⟩ := qr
  refine ⟨xor m n, closed m n hm hn, ?_⟩
  intro a ha
  rw [← xorAssoc a m n]
  exact moveQR _ (movePQ a ha)

theorem fixedMoveIsAdaptive {V : Type} {allowed p q : Assignment V → Prop}
    (fixed : FixedMove allowed p q) : AdaptiveMove allowed p q := by
  obtain ⟨mask, hm, moves⟩ := fixed
  exact fun a ha => ⟨mask, hm, moves a ha⟩

/-- Adaptive transport is precisely implication between orbit-saturated states. -/
theorem adaptiveMoveIffOrbitInclusion {V : Type} (allowed p q : Assignment V → Prop)
    (zero : allowed (fun _ => false))
    (closed : ∀ a b, allowed a → allowed b → allowed (xor a b)) :
    AdaptiveMove allowed p q ↔ ∀ a, OrbitSaturation allowed p a → OrbitSaturation allowed q a := by
  constructor
  · rintro moving a ⟨m, hm, hp⟩
    obtain ⟨n, hn, hq⟩ := moving _ hp
    refine ⟨xor m n, closed m n hm hn, ?_⟩
    rw [← xorAssoc a m n]
    exact hq
  · intro included a hp
    apply included a
    exact ⟨fun _ => false, zero, by simpa [xorZero] using hp⟩

/-- Representatives can use different exterior assignments as long as the
    permitted moves preserve the common context. -/
theorem pruneWithAdaptiveMove {B V : Type} (residual : B → Assignment V → Prop)
    (context allowed : Assignment V → Prop) (keep : B → Prop)
    (preserves : ∀ m, allowed m → Stabilizes context m)
    (cover : ∀ b, ∃ c, keep c ∧ AdaptiveMove allowed (residual b) (residual c)) :
    (∃ a b, residual b a ∧ context a) ↔
      (∃ a b, keep b ∧ residual b a ∧ context a) := by
  constructor
  · rintro ⟨a, b, state, outside⟩
    obtain ⟨c, retain, move⟩ := cover b
    obtain ⟨m, hm, after⟩ := move a state
    exact ⟨xor a m, c, retain, after, (preserves m hm a).mp outside⟩
  · rintro ⟨a, b, _, state, outside⟩
    exact ⟨a, b, state, outside⟩

abbrev Literal (V : Type) := V × Bool

def ClauseHolds {V : Type} (c : List (Literal V)) (a : Assignment V) : Prop :=
  ∃ l ∈ c, a l.1 = l.2

def shiftClause {V : Type} (c : List (Literal V)) (row : Assignment V) : List (Literal V) :=
  c.map (fun l => (l.1, row l.1 ^^ l.2))

private theorem flipLiteral (a m sign : Bool) :
    (a ^^ m) = sign ↔ m = (a ^^ sign) := by
  cases a <;> cases m <;> cases sign <;> decide

theorem shiftedClauseIff {V : Type} (c : List (Literal V)) (row mask : Assignment V) :
    ClauseHolds (shiftClause c row) mask ↔ ClauseHolds c (xor row mask) := by
  constructor
  · rintro ⟨l, inside, holds⟩
    obtain ⟨old, inOld, rfl⟩ := List.mem_map.mp inside
    exact ⟨old, inOld, (flipLiteral _ _ _).mpr holds⟩
  · rintro ⟨l, inside, holds⟩
    exact ⟨(l.1, row l.1 ^^ l.2), List.mem_map.mpr ⟨l, inside, rfl⟩,
      (flipLiteral _ _ _).mp holds⟩

def RealizedPattern {V : Type} (source : Assignment V → Prop)
    (c : List (Literal V)) (row : Assignment V) : Prop :=
  ∃ a, source a ∧ ∀ l ∈ c, a l.1 = row l.1

/-- For a target clause, each realized source pattern contributes one mask
    clause of the same width. For a binary clause there are at most four. -/
theorem exactMaskClauseCompilation {V : Type} (source : Assignment V → Prop)
    (c : List (Literal V)) (mask : Assignment V) :
    (∀ a, source a → ClauseHolds c (xor a mask)) ↔
      (∀ row, RealizedPattern source c row → ClauseHolds (shiftClause c row) mask) := by
  constructor
  · rintro moves row ⟨a, ha, pattern⟩
    apply (shiftedClauseIff c row mask).mpr
    obtain ⟨l, inside, valid⟩ := moves a ha
    refine ⟨l, inside, ?_⟩
    change (row l.1 ^^ mask l.1) = l.2
    rw [← pattern l inside]
    exact valid
  · intro compiled a ha
    exact (shiftedClauseIff c a mask).mp (compiled a ⟨a, ha, fun _ _ => rfl⟩)

theorem binaryParityIsTwoCNF (a b : Bool) :
    ((a ^^ b) = false) ↔ (a = false ∨ b = true) ∧ (a = true ∨ b = false) := by
  cases a <;> cases b <;> decide

/-- Testing transport from one source point includes finding a satisfying
    allowed mask for the target formula. -/
theorem singletonZeroMoveIff {V : Type} (allowed target : Assignment V → Prop) :
    FixedMove allowed (fun a => a = fun _ => false) target ↔
      ∃ mask, allowed mask ∧ target mask := by
  constructor
  · rintro ⟨m, hm, moves⟩
    exact ⟨m, hm, by simpa [zeroXor] using moves (fun _ => false) rfl⟩
  · rintro ⟨m, hm, works⟩
    refine ⟨m, hm, ?_⟩
    rintro _ rfl
    simpa [zeroXor] using works

private theorem toggleParity (u v w : Bool) :
    (((!u) ^^ v) ^^ w) = true ↔ ((u ^^ v) ^^ w) = false := by
  cases u <;> cases v <;> cases w <;> decide

/-- Hardness gadget consisting solely of disconnected, homogeneous XOR triples
    and binary implications. The previous odd-selector reduction supplies
    witnesses in both directions. -/
theorem homogeneousTriplesWithBinaryImplications {X I : Type} (p q r : X → I → Bool) :
    (∃ (x : X) (u v w : I → Bool), (∀ i, ((u i ^^ v i) ^^ w i) = false) ∧
      (∀ i, ((!u i) = true → p x i = true) ∧
        (v i = true → q x i = true) ∧ (w i = true → r x i = true))) ↔
    (∃ x, ∀ i, p x i = true ∨ q x i = true ∨ r x i = true) := by
  constructor
  · rintro ⟨x, u, v, w, parity, implications⟩
    refine ⟨x, (Research.formulaProjection (p x) (q x) (r x)).mp ?_⟩
    exact ⟨fun i => !u i, v, w, fun i =>
      ⟨(toggleParity (u i) (v i) (w i)).mpr (parity i), implications i⟩⟩
  · rintro ⟨x, original⟩
    obtain ⟨u, v, w, constraints⟩ :=
      (Research.formulaProjection (p x) (q x) (r x)).mpr original
    refine ⟨x, fun i => !u i, v, w, ?_, ?_⟩
    · intro i
      apply (toggleParity (!u i) (v i) (w i)).mp
      simpa using (constraints i).1
    · intro i
      simpa using (constraints i).2

/-- All flips can adaptively send both Boolean values to zero. A single
    common flip cannot do so. -/
theorem adaptiveStrictlyStronger :
    AdaptiveMove (V := Unit) (fun _ => True) (fun _ => True) (fun a => a () = false) ∧
      ¬ FixedMove (V := Unit) (fun _ => True) (fun _ => True) (fun a => a () = false) := by
  constructor
  · intro a _
    exact ⟨a, True.intro, Bool.xor_self (a ())⟩
  · rintro ⟨m, _, moves⟩
    have off := moves (fun _ => false) True.intro
    have on := moves (fun _ => true) True.intro
    cases h : m () <;> simp_all [FlipNormalization.xor]

/-- A common guard permits both relative signs in source assignments while
    its clause-scope translations are exactly independent paired flips. -/
def GuardedEquality (guard left right : Bool) : Prop := guard = true ∨ left = right

theorem guardedPairTranslationIff (mg ml mr : Bool) :
    (∀ g l r, GuardedEquality g l r ↔ GuardedEquality (g ^^ mg) (l ^^ ml) (r ^^ mr)) ↔
      mg = false ∧ ml = mr := by
  constructor
  · intro stable
    have mgZero : mg = false := by
      cases h : mg
      · rfl
      · have impossible := (stable false false true).mpr (by simp [GuardedEquality, h])
        simp [GuardedEquality] at impossible
    have eq := (stable false false false).mp (by simp [GuardedEquality])
    exact ⟨mgZero, by simpa [GuardedEquality, mgZero] using eq⟩
  · rintro ⟨rfl, rfl⟩ g l r
    simp [GuardedEquality, Bool.xor_left_inj]

def ForwardForce (active lower upper : Bool) : Prop :=
  active = true → Implies lower upper

/-- An orbit with an invariant relative bit implements a conditional edge.
    The two constraints inside the existential are binary implications. -/
def PairGate (active lower upper : Bool) : Prop :=
  ∃ t, Implies lower t ∧ Implies (t ^^ !active) upper

theorem pairGateProjection (active lower upper : Bool) :
    PairGate active lower upper ↔ ForwardForce active lower upper := by
  cases active <;> cases lower <;> cases upper <;>
    simp [PairGate, ForwardForce, Implies]

theorem forwardSeries (g h lower upper : Bool) :
    (∃ middle, ForwardForce g lower middle ∧ ForwardForce h middle upper) ↔
      ForwardForce (g && h) lower upper := by
  constructor
  · rintro ⟨middle, first, second⟩ both fromLower
    obtain ⟨hg, hh⟩ := Bool.and_eq_true_iff.mp both
    exact second hh (first hg fromLower)
  · intro available
    cases g
    · exact ⟨false, by simp [ForwardForce], by simp [ForwardForce, Implies]⟩
    · exact ⟨lower, fun _ h => h, by simpa [ForwardForce] using available⟩

abbrev ClauseTruthValues := Bool × Bool × Bool

def ClauseValue (bits : ClauseTruthValues) : Bool := bits.1 || bits.2.1 || bits.2.2

def ParallelTriple (bits : ClauseTruthValues) (lower upper : Bool) : Prop :=
  PairGate bits.1 lower upper ∧ PairGate bits.2.1 lower upper ∧ PairGate bits.2.2 lower upper

theorem parallelTripleProjection (bits : ClauseTruthValues) (lower upper : Bool) :
    ParallelTriple bits lower upper ↔ ForwardForce (ClauseValue bits) lower upper := by
  unfold ParallelTriple
  simp only [pairGateProjection]
  unfold ForwardForce
  simp only [ClauseValue, Bool.or_eq_true_iff, or_imp, and_assoc]

/-- There is an extra fixed implication at the far end, so the empty chain
    conducts as well. Each nonempty link uses three fresh PairGate groups. -/
def Ladder : List ClauseTruthValues → Bool → Bool → Prop
  | [], lower, upper => Implies lower upper
  | bits :: tail, lower, upper =>
      ∃ middle, ParallelTriple bits lower middle ∧ Ladder tail middle upper

theorem ladderProjection (clauses : List ClauseTruthValues) (lower upper : Bool) :
    Ladder clauses lower upper ↔ ForwardForce (clauses.all ClauseValue) lower upper := by
  induction clauses generalizing lower upper with
  | nil => simp [Ladder, ForwardForce, Implies]
  | cons bits tail ih =>
    change (∃ middle, ParallelTriple bits lower middle ∧ Ladder tail middle upper) ↔
      ForwardForce (ClauseValue bits && tail.all ClauseValue) lower upper
    simp only [parallelTripleProjection, ih]
    exact forwardSeries (ClauseValue bits) (tail.all ClauseValue) lower upper

/-- For every input assignment the adaptive target is feasible exactly when
    the serial chain of satisfied clauses is interrupted. -/
theorem adaptiveLadderIffNoModel {X : Type} (rows : X → List ClauseTruthValues) :
    (∀ x, Ladder (rows x) true false) ↔ ¬ ∃ x, (rows x).all ClauseValue = true := by
  constructor
  · rintro ladder ⟨x, all⟩
    exact Bool.false_ne_true ((ladderProjection (rows x) true false).mp (ladder x) all rfl)
  · intro noModel x
    apply (ladderProjection (rows x) true false).mpr
    intro all _
    exact False.elim (noModel ⟨x, all⟩)
end TransportMasks

#print axioms TransportMasks.fixedMoveTransitive
#print axioms TransportMasks.adaptiveMoveIffOrbitInclusion
#print axioms TransportMasks.pruneWithAdaptiveMove
#print axioms TransportMasks.exactMaskClauseCompilation
#print axioms TransportMasks.binaryParityIsTwoCNF
#print axioms TransportMasks.singletonZeroMoveIff
#print axioms TransportMasks.homogeneousTriplesWithBinaryImplications
#print axioms TransportMasks.adaptiveStrictlyStronger

#print axioms TransportMasks.guardedPairTranslationIff
#print axioms TransportMasks.pairGateProjection
#print axioms TransportMasks.adaptiveLadderIffNoModel
