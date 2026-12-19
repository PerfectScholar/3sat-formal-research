import AutarkyWidth

namespace CanonicalResidual.BooleanGateRigidity

open Cslib.Logic.PL

set_option maxRecDepth 4500
set_option maxHeartbeats 1450000

abbrev Vector (n : Nat) := Fin n → Bool

def prepend {n : Nat} (out : Bool) (x : Vector n) : Vector (n+1) := Fin.cases out x
def tail {n : Nat} (x : Vector (n+1)) : Vector n := fun i => x i.succ

@[simp] theorem prepend_zero {n : Nat} (b : Bool) (x : Vector n) : prepend b x 0 = b := rfl
@[simp] theorem prepend_succ {n : Nat} (b : Bool) (x : Vector n) (i : Fin n) :
    prepend b x i.succ = x i := rfl

theorem prepend_rebuild {n : Nat} (x : Vector (n+1)) : prepend (x 0) (tail x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

def Adjacent {n : Nat} (x y : Vector n) (i : Fin n) : Prop :=
  y i = !x i ∧ ∀ j,j ≠ i → y j = x j

def EdgeFree {n : Nat} (r : Vector n → Prop) : Prop :=
  ∀ x y i,Adjacent x y i → r x → r y → False

def parity : (n : Nat) → Vector n → Bool
  | 0,_ => false
  | n+1,x => x 0 ^^ parity n (tail x)

private theorem xor_flip_left (a b : Bool) : (!a ^^ b) = !(a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem xor_flip_right (a b : Bool) : (a ^^ !b) = !(a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem xor_assoc (a b c : Bool) : ((a ^^ b) ^^ c) = (a ^^ (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem parity_flip {n : Nat} {x y : Vector n} {i : Fin n} (edge : Adjacent x y i) :
    parity n y = !parity n x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert edge
    refine Fin.cases ?_ (fun k => ?_) i
    · intro h
      have same : tail y = tail x := by
        funext j
        exact h.2 _ j.succ_ne_zero
      change (y 0 ^^ parity n (tail y)) = !(x 0 ^^ parity n (tail x))
      rw [h.1,same,xor_flip_left]
    · intro h
      have step : Adjacent (tail x) (tail y) k := by
        refine ⟨h.1,fun j neq => h.2 _ ?_⟩
        exact fun same => neq (Fin.succ_inj.mp same)
      have same := h.2 0 (Ne.symm k.succ_ne_zero)
      change (y 0 ^^ parity n (tail y)) = !(x 0 ^^ parity n (tail x))
      rw [same,ih step,xor_flip_right]

theorem prepend_adjacent {n : Nat} {x y : Vector n} {i : Fin n} (z : Bool)
    (edge : Adjacent x y i) : Adjacent (prepend z x) (prepend z y) i.succ := by
  refine ⟨edge.1,?_⟩
  intro j
  refine Fin.cases (fun _ => rfl) (fun k neq => edge.2 k (fun same => neq (congrArg Fin.succ same))) j

theorem output_edge {n : Nat} (z : Bool) (x : Vector n) :
    Adjacent (prepend z x) (prepend (!z) x) 0 := by
  refine ⟨rfl,?_⟩
  intro i
  refine Fin.cases (fun no => (no rfl).elim) (fun _ _ => rfl) i

private theorem bool_neg_of_ne {x y : Bool} (h : y ≠ x) : y = !x := by
  cases x <;> cases y <;> simp_all

private theorem toggling_shape {n : Nat} (g : Vector n → Bool)
    (changes : ∀ x y i,Adjacent x y i → g y = !g x) :
    ∀ x,g x = (parity n x ^^ g (fun _ => false)) := by
  induction n with
  | zero =>
    intro x
    have only : x = fun _ => false := funext (fun i => Fin.elim0 i)
    rw [only]
    cases g (fun _ => false) <;> rfl
  | succ n ih =>
    let g0 (x : Vector n) := g (prepend false x)
    have change0 (x y : Vector n) (i : Fin n) (step : Adjacent x y i) : g0 y = !g0 x :=
      changes _ _ _ (prepend_adjacent false step)
    have reduced := ih g0 change0
    have bit (b : Bool) (x : Vector n) : g (prepend b x) = (b ^^ g0 x) := by
      cases b
      · exact (show (false ^^ g0 x) = g0 x from by cases g0 x <;> rfl).symm
      · rw [show g (prepend true x) = !g0 x from changes _ _ _ (output_edge false x)]
        cases g0 x <;> rfl
    have allFalse : prepend false (fun (_ : Fin n) => false) = (fun _ => false) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> rfl
    intro x
    calc
      g x = g (prepend (x 0) (tail x)) := congrArg g (prepend_rebuild x).symm
      _ = (x 0 ^^ g0 (tail x)) := bit _ _
      _ = (x 0 ^^ (parity n (tail x) ^^ g (fun _ => false))) := by
        rw [reduced (tail x)]
        simp only [g0,allFalse]
      _ = (parity (n+1) x ^^ g (fun _ => false)) := (xor_assoc _ _ _).symm

def GateEdgeFree {n : Nat} (r : Vector n → Bool → Prop) : Prop :=
  EdgeFree (fun x : Vector (n+1) => r (tail x) (x 0))

def Total {n : Nat} (r : Vector n → Bool → Prop) : Prop := ∀ x,∃ b,r x b

theorem total_gate_iff_parity {n : Nat} (r : Vector n → Bool → Prop) (total : Total r) :
    GateEdgeFree r ↔ ∃ k : Bool,∀ x b,r x b ↔ b = (parity n x ^^ k) := by
  constructor
  · intro independent
    classical
    choose g hg using total
    have unique (x : Vector n) {b c : Bool} (hb : r x b) (hc : r x c) : b = c := by
      by_contra off
      have cf := bool_neg_of_ne (Ne.symm off)
      subst c
      exact independent _ _ _ (output_edge b x) hb hc
    have changes (x y : Vector n) (i : Fin n) (edge : Adjacent x y i) : g y = !g x := by
      apply bool_neg_of_ne
      intro same
      apply independent _ _ _ (prepend_adjacent (g x) edge) (hg x)
      exact same ▸ hg y
    have form := toggling_shape g changes
    refine ⟨g (fun _ => false),fun x b => ?_⟩
    rw [← form x]
    exact ⟨fun hb => unique x hb (hg x),fun same => same.symm ▸ hg x⟩
  · rintro ⟨k,exactness⟩
    have base (x : Vector (n+1)) : r (tail x) (x 0) ↔ parity (n+1) x = k := by
      rw [exactness]
      change x 0 = (parity n (tail x) ^^ k) ↔ (x 0 ^^ parity n (tail x)) = k
      cases x 0 <;> cases parity n (tail x) <;> cases k <;> decide
    intro x y i link rx ry
    have a := (base x).mp rx
    have b := (base y).mp ry
    rw [parity_flip link,a] at b
    cases k <;> contradiction

theorem parity_constant_unique {n : Nat} {r : Vector n → Bool → Prop} {k l : Bool}
    (h : ∀ x b,r x b ↔ b = (parity n x ^^ k)) (j : ∀ x b,r x b ↔ b = (parity n x ^^ l)) :
    k = l := by
  let x : Vector n := fun _ => false
  have eq := (j x _).mp ((h x _).mpr rfl)
  generalize parity n x = b at eq
  cases b <;> cases k <;> cases l <;> simp_all

end CanonicalResidual.BooleanGateRigidity
