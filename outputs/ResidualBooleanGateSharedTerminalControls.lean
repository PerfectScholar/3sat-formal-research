import ResidualBooleanGateSharedTerminal

namespace CanonicalResidual.BooleanGateRigidity.SharedTerminal

open Cslib Cslib.Logic.PL
open TernaryMixedRelation (Point Table toggle)
open Ternary (EdgeIndependent)

set_option maxRecDepth 5200
set_option maxHeartbeats 1600000

def xorTable : Table := [(false,false,false),(true,false,true),(true,true,false),(false,true,true)]
def orXorTable : Table := [(true,false,true),(true,true,false),(false,true,true)]

theorem xor_table_rigid : EdgeIndependent xorTable.contains := by
  intro p i
  revert p i
  decide +kernel

theorem or_xor_table_rigid : EdgeIndependent orXorTable.contains := by
  intro p i
  revert p i
  decide +kernel

private def twin : List Gate := [((0,1),xorTable),((2,3),xorTable)]

theorem two_rigid_gates_share_one_equation :
    project twin = some ([(⟨[0,1,2,3],false⟩ : AffineEquation Nat)],[]) := by decide +kernel

theorem two_rigid_gates_visible_solution (a : Nat → Bool) :
    Projects twin a ↔ AffineSystem.Holds [(⟨[0,1,2,3],false⟩ : AffineEquation Nat)] a := by
  have h := project_exact two_rigid_gates_share_one_equation a
  exact h.symm.trans (by simp [Valid,CNF.eval])

abbrev Port := Fin 4
abbrev Boundary := Port → Bool

def network (x : Boundary) : Prop := ∃ h k z : Bool,
  xorTable.contains (h,x 0,x 1) = true ∧ xorTable.contains (k,x 2,x 3) = true ∧
    orXorTable.contains (z,h,k) = true

def joined (x : Boundary) : Prop := ((x 0 ^^ x 1) || (x 2 ^^ x 3)) = true

theorem network_projection_exact (x : Boundary) : network x ↔ joined x := by
  unfold network joined
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  generalize x 3 = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private def zero : Boundary := fun _ => false
private def oneHot (i : Port) : Boundary := fun j => j == i
private def twoHot : Boundary := fun j => j == 0 || j == 2

private theorem oneHot_joins (i : Port) : joined (oneHot i) := by
  unfold joined
  fin_cases i <;> decide +kernel
private theorem twoHot_joins : joined twoHot := by unfold joined; decide +kernel
private theorem zero_missing : ¬ joined zero := by unfold joined; decide +kernel

private theorem combined_zero :
    (twoHot + oneHot 0 + oneHot 2 : Boundary) = zero := by
  funext i
  fin_cases i <;> rfl

private theorem leave_two_zero (i j : Port) :
    ∃ x : Boundary,joined x ∧ x i = false ∧ x j = false := by
  have remaining : ∃ k : Port,k ≠ i ∧ k ≠ j := by revert i j; decide +kernel
  obtain ⟨k,hi,hj⟩ := remaining
  exact ⟨oneHot k,oneHot_joins k,by simp [oneHot,hi.symm],by simp [oneHot,hj.symm]⟩

private theorem leave_row_zero {r : Clause Port} (small : r.length ≤ 2) :
    ∃ x : Boundary,joined x ∧ ∀ p ∈ r,x p.1 = zero p.1 := by
  rcases r with _ | ⟨p,_ | ⟨q,tail⟩⟩
  · exact ⟨oneHot 0,oneHot_joins 0,by simp⟩
  · obtain ⟨x,h,off,_⟩ := leave_two_zero p.1 p.1
    exact ⟨x,h,by simpa [zero] using off⟩
  · have empty : tail = [] := List.length_eq_zero_iff.mp (by simpa using small)
    subst tail
    obtain ⟨x,h,offP,offQ⟩ := leave_two_zero p.1 q.1
    exact ⟨x,h,by simp [zero,offP,offQ]⟩

theorem zero_survives_every_entailed_binary_affine_system {es : AffineSystem Port} {f : CNF Port}
    (width : ∀ r ∈ f,r.length ≤ 2)
    (sound : ∀ x,joined x → es.Holds x ∧ f.eval x = true) :
    es.Holds zero ∧ f.eval zero = true := by
  constructor
  · have closed := isPolymorphism_parity_iff.mp es.isPolymorphism_parity
    rw [← combined_zero]
    exact closed _ (sound _ twoHot_joins).1 _ (sound _ (oneHot_joins 0)).1 _ (sound _ (oneHot_joins 2)).1
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨x,good,same⟩ := leave_row_zero (width r hr)
    have present := (CNF.eval_eq_true_iff ..).mp (sound x good).2 _ hr
    have preserved : r.eval x = r.eval zero := Clause.eval_congr same
    exact preserved.symm.trans present

theorem three_rigid_gates_escape_visible_binary_affine :
    ¬ ∃ es : AffineSystem Port,∃ f : CNF Port,(∀ r ∈ f,r.length ≤ 2) ∧
      ∀ x,network x ↔ es.Holds x ∧ f.eval x = true := by
  rintro ⟨es,f,width,model⟩
  have safe (x : Boundary) (allowed : joined x) : es.Holds x ∧ f.eval x = true :=
    (model x).mp ((network_projection_exact x).mpr allowed)
  exact zero_missing ((network_projection_exact zero).mp ((model zero).mpr
    (zero_survives_every_entailed_binary_affine_system width safe)))

end CanonicalResidual.BooleanGateRigidity.SharedTerminal
