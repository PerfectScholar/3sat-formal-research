import ResidualLinearTwoPinRing
import ResidualBinaryTorsoPathRelations

/-! The two-port projection of a nonempty simple binary path excludes at most one pair. -/
namespace CanonicalResidual.LinearTwoPinMinimum.PathSummary

open Cslib.Logic.PL

abbrev Pair := Bool × Bool

abbrev Permits (blocked : Option Pair) (x y : Bool) : Prop := blocked ≠ some (x,y)

def prepend (edge : Pair) (suffix : Option Pair) : Option Pair :=
  suffix.bind fun p => if edge.2 != p.1 then some (edge.1,p.2) else none

def append (previous : Option Pair) (edge : Pair) : Option Pair :=
  previous.bind fun p => if p.2 != edge.1 then some (p.1,edge.2) else none

def compress (first : Pair) (rest : List Pair) : Option Pair := rest.foldl append (some first)

theorem prepend_exact (edge : Pair) (suffix : Option Pair) (x z : Bool) :
    Permits (prepend edge suffix) x z ↔ ∃ y, Permits (some edge) x y ∧ Permits suffix y z := by
  obtain ⟨a,b⟩ := edge
  cases suffix with
  | none => cases a <;> cases b <;> cases x <;> cases z <;> decide
  | some p =>
    obtain ⟨c,d⟩ := p
    cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases z <;> decide

private theorem prepend_append (edge : Pair) (blocked : Option Pair) (next : Pair) :
    append (prepend edge blocked) next = prepend edge (append blocked next) := by
  cases blocked with
  | none => rfl
  | some p =>
    by_cases h : edge.2 = p.1 <;> by_cases k : p.2 = next.1 <;> simp [prepend,append,h,k]

private theorem prepend_fold (edge : Pair) (rest : List Pair) (blocked : Option Pair) :
    rest.foldl append (prepend edge blocked) = prepend edge (rest.foldl append blocked) := by
  induction rest generalizing blocked with
  | nil => rfl
  | cons p rest ih => simp only [List.foldl_cons,prepend_append,ih]

theorem compress_cons (first next : Pair) (rest : List Pair) :
    compress first (next :: rest) = prepend first (compress next rest) := by
  exact prepend_fold first rest (some next)

def continuous (first : Pair) : List Pair → Bool
  | [] => true
  | next :: rest => (first.2 != next.1) && continuous next rest

def final (first : Pair) (rest : List Pair) : Pair := rest.foldl (fun _ next => next) first

theorem compress_shape (first : Pair) (rest : List Pair) :
    compress first rest = if continuous first rest then some (first.1,(final first rest).2) else none := by
  induction rest generalizing first with
  | nil => rfl
  | cons next tail ih =>
    rw [compress_cons,ih]
    cases h : continuous next tail <;> by_cases j : first.2 = next.1 <;>
      simp [continuous,prepend,final,h,j]

theorem path_never_forces (s : Option Pair) (x z : Bool) :
    (∃ y, Permits s x y) ∧ (∃ y, Permits s y z) ∧
    ∃ a b, Permits s a b ∧ a ≠ SignedPropagationSubstitution.signedValue b x := by
  cases s with
  | none => cases x <;> cases z <;> decide
  | some p =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> cases x <;> cases z <;> decide

abbrev Both (p q : Option Pair) (a b : Bool) : Prop := Permits p a b ∧ Permits q a b

abbrev Excludes (p q : Option Pair) (r s : Pair) : Prop :=
  (p = some r ∧ q = some s) ∨ (q = some r ∧ p = some s)

theorem both_alias_iff (p q : Option Pair) (flip : Bool) :
    (∀ a b, Both p q a b → a = SignedPropagationSubstitution.signedValue b flip) ↔
      Excludes p q (false,!flip) (true,flip) := by
  cases p with
  | none =>
    cases q with
    | none => cases flip <;> decide
    | some s => obtain ⟨a,b⟩ := s; cases a <;> cases b <;> cases flip <;> decide
  | some r =>
    obtain ⟨a,b⟩ := r
    cases q with
    | none => cases a <;> cases b <;> cases flip <;> decide
    | some s =>
      obtain ⟨c,d⟩ := s
      cases a <;> cases b <;> cases c <;> cases d <;> cases flip <;> decide

theorem both_force_left_iff (p q : Option Pair) (value : Bool) :
    (∀ a b, Both p q a b → a = value) ↔ Excludes p q (!value,false) (!value,true) := by
  cases p with
  | none =>
    cases q with
    | none => cases value <;> decide
    | some s => obtain ⟨a,b⟩ := s; cases a <;> cases b <;> cases value <;> decide
  | some r =>
    obtain ⟨a,b⟩ := r
    cases q with
    | none => cases a <;> cases b <;> cases value <;> decide
    | some s =>
      obtain ⟨c,d⟩ := s
      cases a <;> cases b <;> cases c <;> cases d <;> cases value <;> decide

theorem both_force_right_iff (p q : Option Pair) (value : Bool) :
    (∀ a b, Both p q a b → b = value) ↔ Excludes p q (false,!value) (true,!value) := by
  cases p with
  | none =>
    cases q with
    | none => cases value <;> decide
    | some s => obtain ⟨a,b⟩ := s; cases a <;> cases b <;> cases value <;> decide
  | some r =>
    obtain ⟨a,b⟩ := r
    cases q with
    | none => cases a <;> cases b <;> cases value <;> decide
    | some s =>
      obtain ⟨c,d⟩ := s
      cases a <;> cases b <;> cases c <;> cases d <;> cases value <;> decide

end CanonicalResidual.LinearTwoPinMinimum.PathSummary
