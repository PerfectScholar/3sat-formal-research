import ResidualScopeQuadraticConditioning

/-! Pair names embed in the even coordinates. Distinct triples use canonical odd names. -/
namespace CanonicalResidual.NAE.CubicMoments

open QuadraticMoments (atom pair)

abbrev Triple := Nat × Nat × Nat

def lower (i : Nat) : Nat := 2*i

def orderPair (x y : Nat) : Nat × Nat := if x ≤ y then (x,y) else (y,x)

def insertName (p : Nat × Nat) (z : Nat) : Triple :=
  if z < p.1 then (z,p.1,p.2) else if p.2 < z then (p.1,p.2,z) else (p.1,z,p.2)

def ordered (x y z : Nat) : Triple := insertName (orderPair x y) z

def names (t : Triple) : Finset Nat := {t.1,t.2.1,t.2.2}

theorem ordered_names (x y z : Nat) : names (ordered x y z) = {x,y,z} := by
  unfold names ordered orderPair insertName
  split <;> split
  all_goals (try split)
  all_goals
    ext v
    simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto

def oddCode (t : Triple) : Nat := 2 * Nat.pair t.1 (Nat.pair t.2.1 t.2.2) + 1

def triple (x y z : Nat) : Nat :=
  if x = y then lower (pair x z)
  else if x = z then lower (pair x y)
  else if y = z then lower (pair x y)
  else oddCode (ordered x y z)

def decode (i : Nat) : Triple :=
  let p := Nat.unpair (i/2)
  let q := Nat.unpair p.2
  (p.1,q.1,q.2)

theorem oddCode_odd (t : Triple) : oddCode t % 2 ≠ 0 := by unfold oddCode; omega

theorem decode_oddCode (t : Triple) : decode (oddCode t) = t := by
  rcases t with ⟨x,y,z⟩
  simp only [decode,oddCode]
  rw [show ∀ n : Nat, (2*n+1)/2=n by omega]
  simp only [Nat.unpair_pair]

def realize (a : Nat → Bool) (i : Nat) : Bool :=
  if i % 2 = 0 then QuadraticMoments.interpret a (i/2)
  else let t := decode i; (a t.1 && a t.2.1) && a t.2.2

theorem realize_lower (a : Nat → Bool) (i : Nat) :
    realize a (lower i) = QuadraticMoments.interpret a i := by
  simp [realize,lower,show 2*i/2=i by omega]

theorem realize_atom (a : Nat → Bool) (x : Nat) : realize a (lower (atom x)) = a x := by
  rw [realize_lower,QuadraticMoments.interpret_atom]

theorem realize_pair (a : Nat → Bool) (x y : Nat) :
    realize a (lower (pair x y)) = (a x && a y) := by
  rw [realize_lower,QuadraticMoments.interpret_pair]

private theorem ordered_read (a : Nat → Bool) (x y z : Nat) :
    let t := ordered x y z
    ((a t.1 && a t.2.1) && a t.2.2) = ((a x && a y) && a z) := by
  unfold ordered orderPair insertName
  split <;> split
  all_goals (try split)
  all_goals simp [Bool.and_comm,Bool.and_left_comm]

theorem realize_triple (a : Nat → Bool) (x y z : Nat) :
    realize a (triple x y z) = ((a x && a y) && a z) := by
  unfold triple
  split
  · rename_i h
    subst y
    simp [realize_pair]
  · split
    · rename_i h
      subst z
      simp [realize_pair,Bool.and_comm]
    · split
      · rename_i h
        subst z
        simp [realize_pair]
      · rw [realize,ite_eq_right (oddCode_odd _),decode_oddCode]
        exact ordered_read a x y z

end CanonicalResidual.NAE.CubicMoments
