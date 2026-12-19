import ResidualBinaryComponentInterface
import ResidualChoiceFrontierMajority

namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryComponentInterface

open Cslib.Logic.PL

set_option maxHeartbeats 2100000
set_option maxRecDepth 16000

def vote (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def majority (a b c : Nat → Bool) (v : Nat) : Bool := vote (a v) (b v) (c v)

private theorem vote_sign : ∀ a b c s : Bool,
    (vote a b c == s) = vote (a == s) (b == s) (c == s) := by decide +kernel

private theorem vote_or : ∀ a b c d e f : Bool,
    (a || b) = true → (c || d) = true → (e || f) = true → (vote a c e || vote b d f) = true := by
  decide +kernel

private theorem majority_literal (a b c : Nat → Bool) (l : Literal Nat) :
    l.eval (majority a b c) = vote (l.eval a) (l.eval b) (l.eval c) :=
  vote_sign (a l.1) (b l.1) (c l.1) l.2

theorem binary_clause_majority {r : Clause Nat} (width : r.length ≤ 2) {a b c : Nat → Bool}
    (ha : r.eval a = true) (hb : r.eval b = true) (hc : r.eval c = true) :
    r.eval (majority a b c) = true := by
  rcases r with _ | ⟨l,tail⟩
  · simp at ha
  rcases tail with _ | ⟨k,rest⟩
  · simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false] at ha hb hc ⊢
    simp [majority_literal,ha,hb,hc,vote]
  · have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at width; omega)
    subst rest
    simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,majority_literal] at ha hb hc ⊢
    exact vote_or _ _ _ _ _ _ ha hb hc

theorem binary_cnf_majority {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) {a b c : Nat → Bool}
    (ha : f.eval a = true) (hb : f.eval b = true) (hc : f.eval c = true) :
    f.eval (majority a b c) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  exact binary_clause_majority (width r hr) ((CNF.eval_eq_true_iff ..).mp ha r hr)
    ((CNF.eval_eq_true_iff ..).mp hb r hr) ((CNF.eval_eq_true_iff ..).mp hc r hr)

theorem projected_majority {f : CNF Nat} {ports : List Nat} {rel : (Nat → Bool) → Prop}
    (width : ∀ r ∈ f,r.length ≤ 2)
    (describes : ∀ x,(∃ a,f.eval (blend ports x a) = true) ↔ rel x)
    {x y z : Nat → Bool} (hx : rel x) (hy : rel y) (hz : rel z) : rel (majority x y z) := by
  obtain ⟨a,ha⟩ := (describes _).mpr hx
  obtain ⟨b,hb⟩ := (describes _).mpr hy
  obtain ⟨c,hc⟩ := (describes _).mpr hz
  have combine : majority (blend ports x a) (blend ports y b) (blend ports z c) =
      blend ports (majority x y z) (majority a b c) := by
    funext v
    by_cases seen : v ∈ ports <;> simp [majority,blend,seen]
  exact (describes _).mp ⟨majority a b c,combine ▸ binary_cnf_majority width ha hb hc⟩

open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables

private theorem vote_lift : ∀ a b c : Bool,
    Majority.vote (some a) (some b) (some c) = some (vote a b c) := by decide +kernel

theorem majority_pairwise_extension {rel : (Nat → Bool) → Prop}
    (closed : ∀ {a b c}, rel a → rel b → rel c → rel (majority a b c))
    (wanted : Nat → Bool) (names : List Nat)
    (pairs : ∀ s : List Nat, s ⊆ names → s.length ≤ 2 →
      ∃ a, rel a ∧ ∀ v ∈ s, a v = wanted v) :
    ∃ a, rel a ∧ ∀ v ∈ names, a v = wanted v := by
  let lifted (a : Nat → Bool) : Nat → Option Bool := fun v => some (a v)
  let liftedRel (x : Nat → Option Bool) : Prop := ∃ a, rel a ∧ x = lifted a
  have liftClosed : Majority.Closed liftedRel := by
    rintro x y z ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
    exact ⟨majority a b c,closed ha hb hc,by funext v; exact vote_lift (a v) (b v) (c v)⟩
  obtain ⟨_,⟨a,ha,rfl⟩,agrees⟩ := Majority.two_local liftClosed names (lifted wanted) (by
    intro s subset small
    obtain ⟨b,hb,agree⟩ := pairs s subset small
    exact ⟨lifted b,⟨b,hb,rfl⟩,fun v hv => congrArg some (agree v hv)⟩)
  exact ⟨a,ha,fun v hv => Option.some.inj (agrees v hv)⟩

def evenParity (x : Nat → Bool) : Prop := (Bool.xor (Bool.xor (x 0) (x 1)) (x 2)) = false

private def parityZero : Nat → Bool := fun _ => false
private def parityFirst : Nat → Bool := fun v => (v == 0) || (v == 1)
private def paritySecond : Nat → Bool := fun v => (v == 0) || (v == 2)

theorem parity_not_binary_projection :
    ¬ ∃ f : CNF Nat, (∀ r ∈ f,r.length ≤ 2) ∧
      ∀ x,(∃ a,f.eval (blend [0,1,2] x a) = true) ↔ evenParity x := by
  rintro ⟨f,width,describes⟩
  have ha : evenParity parityZero := by unfold evenParity; decide +kernel
  have hb : evenParity parityFirst := by unfold evenParity; decide +kernel
  have hc : evenParity paritySecond := by unfold evenParity; decide +kernel
  have impossible : ¬ evenParity (majority parityZero parityFirst paritySecond) := by
    unfold evenParity
    decide +kernel
  exact impossible (projected_majority width describes ha hb hc)

end CanonicalResidual.PinSummary.ExteriorScope.BinaryComponentInterface
