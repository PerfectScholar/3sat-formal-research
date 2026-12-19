import ResidualAffineCoverSlackClosure

namespace CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineCoverLeaf (Query SAT)
open AffineCoverMultiplicity (hits)

set_option maxRecDepth 17000
set_option maxHeartbeats 2800000

def cell (b c : Bool) : Equations := [⟨[0],b⟩,⟨[1],c⟩]

def wide (n : Nat) : Equations :=
  cell false false ++ (List.range n).map fun i => ⟨[i+2],false⟩

def positive (n : Nat) : Query :=
  ([],List.replicate 3 (cell false false) ++ [cell false true,cell true false,wide n])

def negative (n : Nat) : Query :=
  ([],List.replicate 3 (cell true true) ++ List.replicate 5 (cell false false) ++
    [cell false true,cell true false,wide n])

private theorem add_false (b : Bool) : b + false = b := by cases b <;> rfl

private theorem cell_exact (a : Assignment) (b c : Bool) :
    (cell b c).Holds a ↔ a 0 = b ∧ a 1 = c := by
  simp [cell,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false,add_false]

theorem relay_sat (n : Nat) : SAT (positive n) := by
  let a (_ : Nat) : Bool := true
  refine ⟨a,fun _ he => (List.not_mem_nil he).elim,?_⟩
  intro d used holds
  have present : d = cell false false ∨ d = cell false true ∨ d = cell true false ∨ d = wide n := by
    simpa [positive,or_assoc] using used
  rcases present with rfl | rfl | rfl | rfl
  · exact (by decide : true ≠ false) ((cell_exact ..).mp holds).1
  · exact (by decide : true ≠ false) ((cell_exact ..).mp holds).1
  · exact (by decide : true ≠ false) ((cell_exact ..).mp holds).2
  · exact (by decide : true ≠ false) ((cell_exact ..).mp ((AffineRelativeBasis.holds_append ..).mp holds).1).1

theorem relay_unsat (n : Nat) : ¬ SAT (negative n) := by
  rintro ⟨a,_,avoids⟩
  have present (b c : Bool) : cell b c ∈ (negative n).2 := by
    cases b <;> cases c <;> simp [negative]
  exact avoids (cell (a 0) (a 1)) (present (a 0) (a 1)) ((cell_exact ..).mpr ⟨rfl,rfl⟩)

#print axioms relay_sat
#print axioms relay_unsat

end CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure.Controls
