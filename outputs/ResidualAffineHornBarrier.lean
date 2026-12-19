import ResidualAffineHorn

namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (signedValue)

theorem linkOrientation (m : Assignment) (x y : Nat) (rhs : Bool) :
    (PolarityChange.formula m (linkRows [x,y] rhs)).IsHorn ↔ m x + m y = rhs := by
  cases hx : m x <;> cases hy : m y <;> cases rhs <;>
    simp [linkRows,PolarityChange.formula,PolarityChange.row,PolarityChange.lit,signedValue,
      CNF.IsHorn,Clause.IsHorn,hx,hy,Bool.add_eq_xor]

def MeetClosed (R : Assignment → Prop) : Prop :=
  ∀ a b, R a → R b → R (fun v => a v && b v)

theorem hornProjection_closed {f : CNF Nat} (horn : f.IsHorn) (hs : List Nat) :
    MeetClosed (fun a => project f.eval hs a = true) := by
  intro a b ma mb
  obtain ⟨x,hx,mx⟩ := (project_exact ..).mp ma
  obtain ⟨y,hy,my⟩ := (project_exact ..).mp mb
  have meetModel := (isPolymorphism_and_iff _).mp (CNF.isPolymorphism_and horn) x mx y my
  refine (project_exact ..).mpr ⟨fun v => x v && y v,?_,meetModel⟩
  intro v off
  change (x v && y v) = (a v && b v)
  rw [hx v off,hy v off]

private theorem signed_add (x m : Bool) : signedValue x m = x + m := by cases x <;> cases m <;> rfl

private theorem parityShift (m a : Assignment) (x y z : Nat) (rhs : Bool) :
    (AffineEquation.mk [x,y,z] rhs).Holds (PolarityChange.assignment m a) ↔
      a x + a y + a z = rhs + m x + m y + m z := by
  unfold AffineEquation.Holds
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,PolarityChange.assignment,signed_add]
  have move : (a x + m x) + ((a y + m y) + (a z + m z)) =
      (a x + a y + a z) + (m x + m y + m z) := by ac_rfl
  rw [move,show rhs + m x + m y + m z = rhs + (m x + m y + m z) by ac_rfl]
  generalize a x + a y + a z = lhs
  generalize m x + m y + m z = delta
  cases lhs <;> cases delta <;> cases rhs <;> decide

theorem ternaryParity_not_closed (m : Assignment) {x y z : Nat} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (rhs : Bool) : ¬ MeetClosed (fun a => (AffineEquation.mk [x,y,z] rhs).Holds (PolarityChange.assignment m a)) := by
  intro closed
  let d := rhs + m x + m y + m z
  let cube (i j k : Bool) (v : Nat) := if v = x then i else if v = y then j else if v = z then k else false
  have value (i j k : Bool) :
      (AffineEquation.mk [x,y,z] rhs).Holds (PolarityChange.assignment m (cube i j k)) ↔ i+j+k = d := by
    rw [parityShift]
    simp [cube,Ne.symm xy,Ne.symm xz,Ne.symm yz,d]
  have meet (i j k r s t : Bool) : (fun v => cube i j k v && cube r s t v) = cube (i&&r) (j&&s) (k&&t) := by
    funext v
    by_cases hx : v = x <;> by_cases hy : v = y <;> by_cases hz : v = z <;>
      simp [cube,hx,hy,hz,Ne.symm xy,Ne.symm xz,Ne.symm yz]
  cases h : d
  · have left := (value true true false).mpr (by rw [h]; decide)
    have right := (value true false true).mpr (by rw [h]; decide)
    have impossible := closed _ _ left right
    rw [meet] at impossible
    have bad := (value true false false).mp impossible
    rw [h] at bad
    exact (by decide : ¬ (true + false + false : Bool) = false) bad
  · have left := (value true false false).mpr (by rw [h]; decide)
    have right := (value false true false).mpr (by rw [h]; decide)
    have impossible := closed _ _ left right
    rw [meet] at impossible
    have bad := (value false false false).mp impossible
    rw [h] at bad
    exact (by decide : ¬ (false + false + false : Bool) = true) bad

theorem ternaryParity_no_Horn_projection (m : Assignment) {x y z : Nat} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (rhs : Bool) {f : CNF Nat} (horn : f.IsHorn) (aux : List Nat) :
    ¬ (∀ a, project f.eval aux a = true ↔
      (AffineEquation.mk [x,y,z] rhs).Holds (PolarityChange.assignment m a)) := by
  intro represents
  apply ternaryParity_not_closed m xy xz yz rhs
  intro a b ha hb
  exact (represents _).mp ((hornProjection_closed horn aux) a b ((represents _).mpr ha) ((represents _).mpr hb))

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.linkOrientation
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.ternaryParity_no_Horn_projection
