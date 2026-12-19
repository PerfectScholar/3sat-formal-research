import ResidualSharedImplicationNative

/-! The quadratic-to-linear clause gap and two guards on the executable rule. -/
namespace CanonicalResidual.SharedImplication

open Cslib.Logic.PL

def squareLeft (n : Nat) : List Nat := List.range' 1 n
def squareRight (n : Nat) : List Nat := List.range' (n + 1) n

theorem square_factor_size (n : Nat) : (factor 0 (squareLeft n) (squareRight n)).length = 2 * n := by
  simp [factor_size,squareLeft,squareRight]
  omega

theorem square_center_gap (n : Nat) (large : 3 ≤ n) (g : CNF Nat)
    (exactProjection : ∀ a : Nat → Bool, g.eval a = true ↔
      ∃ b : Bool, (factor 0 (squareLeft n) (squareRight n)).eval (Function.update a 0 b) = true) :
    n * n ≤ g.length ∧ (factor 0 (squareLeft n) (squareRight n)).length < g.length := by
  have left : (squareLeft n).Nodup := List.nodup_range'
  have right : (squareRight n).Nodup := List.nodup_range'
  have apart : ∀ x ∈ squareLeft n, x ∉ squareRight n := by
    intro x hx hy
    have lo := (List.mem_range'_1.mp hy).1
    have hi := (List.mem_range'_1.mp hx).2
    omega
  have freshL : 0 ∉ squareLeft n := by
    intro h
    have := (List.mem_range'_1.mp h).1
    omega
  have freshR : 0 ∉ squareRight n := by
    intro h
    have := (List.mem_range'_1.mp h).1
    omega
  have lower := center_elimination_lower 0 (squareLeft n) (squareRight n)
    left right apart freshL freshR g exactProjection
  have plain : n * n ≤ g.length := by simpa [squareLeft,squareRight] using lower
  refine ⟨plain,?_⟩
  rw [square_factor_size]
  exact (Nat.mul_lt_mul_of_pos_right (by omega : 2 < n) (by omega : 0 < n)).trans_le plain

private def sampleFrame : CNF Nat := [[(7,true),(8,false),(9,true)]]
private def sample : Input := (sampleFrame,(rectangle (squareLeft 3) (squareRight 3),0))

theorem sample_accepted :
    tryFactor sample = some (output sample) ∧
    (original sample).length = 10 ∧ (output sample).length = 7 := by decide

private def incomplete : Input :=
  (sampleFrame,(((2,4) :: (rectangle (squareLeft 3) (squareRight 3)).tail),0))

theorem rejects_missing_edge_with_duplicate :
    incomplete.2.1.length = sample.2.1.length ∧ tryFactor incomplete = none := by decide

private def collision : Input :=
  ([[(0,false)]],(rectangle (squareLeft 3) (squareRight 3),0))

theorem rejects_occupied_center : tryFactor collision = none := by decide

end CanonicalResidual.SharedImplication

#print axioms CanonicalResidual.SharedImplication.square_center_gap
#print axioms CanonicalResidual.SharedImplication.sample_accepted
#print axioms CanonicalResidual.SharedImplication.rejects_missing_edge_with_duplicate
