import ResidualCommonPivotObstructions

/-! Try both binary contexts obtained by pinning a single input name. -/
namespace CanonicalResidual.BinaryLookahead

open Cslib.Logic.PL Cslib.Complexity

def pin (f : CNF Nat) (v : Nat) (b : Bool) : CNF Nat := [(v,b)] :: f

theorem pin_eval (f : CNF Nat) (v : Nat) (b : Bool) (x : Nat → Bool) :
    (pin f v b).eval x = true ↔ x v = b ∧ f.eval x = true := by
  simp [pin, CNF.eval_cons, Clause.eval_cons, Literal.eval]

def phase (f : CNF Nat) (v : Nat) (b : Bool) : Option Bool :=
  LocalBinary.tryBinary (pin f v b)

def combine (a b : Option Bool) : Option Bool :=
  if a == some true || b == some true then some true
  else if a.isSome && b.isSome then some false else none

def tryAt (f : CNF Nat) (v : Nat) : Option Bool :=
  combine (phase f v false) (phase f v true)

theorem phase_sound {f : CNF Nat} {v : Nat} {b result : Bool} (h : phase f v b = some result) :
    result = true ↔ (pin f v b).Satisfiable :=
  LocalBinary.binary_answer_correct _ _ h

theorem phase_closed {f : CNF Nat} {v : Nat} {b result : Bool} (h : phase f v b = some result) :
    BoundaryStates.MajorityClosed (fun x => (pin f v b).eval x = true) := by
  let s := LocalBinary.saturate (pin f v b)
  have absent : s.2.isEmpty = true := by
    change (if s.2.isEmpty then some (TwoSAT.solve s.1) else none) = some result at h
    cases tested : s.2.isEmpty
    · simp [tested] at h
    · rfl
  have same (x : Nat → Bool) : s.1.eval x = (pin f v b).eval x := by
    have preserves := (LocalBinary.saturate_preserves (pin f v b) x).2
    change (s.1 ++ s.2 : CNF Nat).eval x = (pin f v b).eval x at preserves
    simpa only [List.isEmpty_iff.mp absent,List.append_nil] using preserves
  intro x y z hx hy hz
  exact (same _).symm.trans (BinaryCoreSummary.widthTwo_majority s.1
    (LocalBinary.saturate_preserves (pin f v b) x).1 _ _ _
    ((same x).trans hx) ((same y).trans hy) ((same z).trans hz))

private theorem sat_phase (f : CNF Nat) (v : Nat) :
    f.Satisfiable ↔ (pin f v false).Satisfiable ∨ (pin f v true).Satisfiable := by
  constructor
  · rintro ⟨x,model⟩
    cases h : x v
    · exact Or.inl ⟨x,(pin_eval ..).mpr ⟨h,model⟩⟩
    · exact Or.inr ⟨x,(pin_eval ..).mpr ⟨h,model⟩⟩
  · rintro (⟨x,h⟩ | ⟨x,h⟩) <;> exact ⟨x,((pin_eval ..).mp h).2⟩

private theorem combine_true (a b : Option Bool) :
    combine a b = some true ↔ a = some true ∨ b = some true := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

private theorem combine_false (a b : Option Bool) :
    combine a b = some false ↔ a = some false ∧ b = some false := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

theorem tryAt_sound {f : CNF Nat} {v : Nat} {b : Bool} (h : tryAt f v = some b) :
    b = true ↔ f.Satisfiable := by
  cases b
  · obtain ⟨a,b⟩ := (combine_false ..).mp h
    have no (s : Bool) (tested : phase f v s = some false) : ¬ (pin f v s).Satisfiable :=
      fun sat => by have e := (phase_sound tested).mpr sat; contradiction
    simp [sat_phase f v,no false a,no true b]
  · rcases (combine_true ..).mp h with yes | yes
    · simp [sat_phase f v, (phase_sound yes).mp rfl]
    · simp [sat_phase f v, (phase_sound yes).mp rfl]

def candidate (f : CNF Nat) : Option Nat := f.vars.find? fun v => (tryAt f v).isSome

def scan (f : CNF Nat) : Option Bool := (candidate f).bind (tryAt f)

theorem scan_sound {f : CNF Nat} {result : Bool} (h : scan f = some result) :
    result = true ↔ f.Satisfiable := by
  cases name : candidate f with
  | none => simp [scan,name] at h
  | some v => exact tryAt_sound (by simpa [scan,name] using h)

theorem scan_declines {f : CNF Nat} (miss : ∀ v ∈ f.vars, tryAt f v = none) :
    scan f = none := by
  have no : candidate f = none := by
    apply List.find?_eq_none.mpr
    intro v hv
    simp [miss v hv]
  simp [scan,no]

theorem scan_finds {f : CNF Nat} {v : Nat} (hv : v ∈ f.vars)
    (yes : (tryAt f v).isSome = true) : (scan f).isSome = true := by
  cases got : candidate f with
  | none =>
    have no := List.find?_eq_none.mp got v hv
    exact (no yes).elim
  | some k =>
    have ready := List.find?_some (p := fun k => (tryAt f k).isSome) got
    simpa [scan,got] using ready

theorem tryAt_finds {f : CNF Nat} {v : Nat}
    (ready : ∀ b, (phase f v b).isSome = true) : (tryAt f v).isSome = true := by
  have a := ready false
  have b := ready true
  unfold tryAt
  cases left : phase f v false with
  | none => simp [left] at a
  | some p =>
    cases right : phase f v true with
    | none => simp [right] at b
    | some q => cases p <;> cases q <;> decide

def widthTest (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

def tryLook (f : CNF Nat) : Option Bool :=
  if widthTest f then scan f else some false

theorem tryLook_sound {f : CNF Nat} {result : Bool} (h : tryLook f = some result) :
    result = true ↔ f ∈ ThreeSAT := by
  have shape : widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by simp [widthTest,List.all_eq_true]
  cases hw : widthTest f
  · have wide : ¬ (∀ r ∈ f, r.length ≤ 3) := by rw [← shape,hw]; decide
    have value : result = false := by simpa [tryLook,hw,eq_comm] using h
    simp [value,ThreeSAT,wide]
  · exact (scan_sound (by simpa [tryLook,hw] using h)).trans (and_iff_right (shape.mp hw)).symm

def decideWithLookahead (k cap : Nat) (f : CNF Nat) : Bool :=
  match CommonPivot.tryCommon f with
  | some result => result
  | none =>
    match tryLook f with
    | some result => result
    | none => BinaryPairScan.decideWithPairs k cap f

theorem decideWithLookahead_correct (k cap : Nat) (f : CNF Nat) :
    decideWithLookahead k cap f = true ↔ f ∈ ThreeSAT := by
  cases found : CommonPivot.tryCommon f with
  | some result => simpa [decideWithLookahead,found] using CommonPivot.tryCommon_sound found
  | none =>
    cases h : tryLook f with
    | none => simpa [decideWithLookahead,found,h] using BinaryPairScan.decideWithPairs_correct k cap f
    | some result => simpa [decideWithLookahead,found,h] using tryLook_sound h

end CanonicalResidual.BinaryLookahead

#print axioms CanonicalResidual.BinaryLookahead.phase_closed
#print axioms CanonicalResidual.BinaryLookahead.decideWithLookahead_correct
