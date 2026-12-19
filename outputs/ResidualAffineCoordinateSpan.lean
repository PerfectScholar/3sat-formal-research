import ResidualAffineWidthTwo

/-! Single-coordinate differences generate the affine span of a coordinate slice. -/
namespace CanonicalResidual.PhaseJoin.AffineCoordinateSpan

open Cofactor (Assignment)
open Cslib.Logic.PL

def setBit (a : Assignment) (v : Nat) (b : Bool) : Assignment :=
  fun u => if u = v then b else a u

private theorem replace {P : Assignment → Prop}
    (closed : ∀ a b c : Assignment, P a → P b → P c → P (fun v => a v + b v + c v))
    {a : Assignment} (model : P a) {v : Nat}
    (direction : ∃ z, P (setBit z v false) ∧ P (setBit z v true)) (b : Bool) :
    P (setBit a v b) := by
  by_cases same : a v = b
  · have unchanged : setBit a v b = a := by
      funext u
      by_cases atV : u = v
      · simp [setBit, atV, same]
      · simp [setBit, atV]
    rw [unchanged]
    exact model
  obtain ⟨z, low, high⟩ := direction
  have flipped : (fun u => a u + setBit z v false u + setBit z v true u) = setBit a v b := by
    funext u
    by_cases atV : u = v
    · subst u
      simp only [setBit, ite_true]
      cases av : a v <;> cases b <;> simp_all <;> decide
    · simp only [setBit, ite_eq_right atV]
      cases a u <;> cases z u <;> decide
  rw [← flipped]
  exact closed _ _ _ model low high

theorem reaches {P : Assignment → Prop}
    (closed : ∀ a b c : Assignment, P a → P b → P c → P (fun v => a v + b v + c v))
    (names : List Nat) (a target : Assignment) (model : P a)
    (outside : ∀ v ∉ names, a v = target v)
    (directions : ∀ v ∈ names, ∃ z, P (setBit z v false) ∧ P (setBit z v true)) :
    P target := by
  induction names generalizing a with
  | nil =>
      have same : a = target := funext (fun v => outside v (by simp))
      exact same ▸ model
  | cons v rest ih =>
      apply ih (setBit a v (target v)) (replace closed model (directions v (by simp)) (target v))
      · intro u ho
        by_cases atV : u = v
        · simp [setBit, atV]
        · simp only [setBit, ite_eq_right atV]
          exact outside u (by simp [atV, ho])
      · exact fun u hu => directions u (List.mem_cons_of_mem _ hu)

end CanonicalResidual.PhaseJoin.AffineCoordinateSpan
