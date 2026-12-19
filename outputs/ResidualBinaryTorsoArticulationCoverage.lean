import ResidualBinaryTorsoArticulation

namespace CanonicalResidual.BinaryTorsoPath.Articulation

open Cslib.Logic.PL Cslib.Complexity

/-- Four clauses exclude both assignments of the two interior names when
the shared name has its prohibited value. -/
def fixedArm (root x y : Nat) (b : Bool) : CNF Nat :=
  TwoTerminal.bits.map fun p => [(root,b),(x,p.1),(y,p.2)]

theorem fixedArm_exact (root x y : Nat) (b : Bool) (a : Nat → Bool) :
    (fixedArm root x y b).eval a = true ↔ a root = b := by
  constructor
  · intro model
    let pair := (!(a x),!(a y))
    let bad : Clause Nat := [(root,b),(x,pair.1),(y,pair.2)]
    have used : bad ∈ fixedArm root x y b := by
      exact List.mem_map_of_mem (TwoTerminal.bits_complete _ _)
    have has := (CNF.eval_eq_true_iff ..).mp model bad used
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp has
    change l ∈ [(root,b),(x,pair.1),(y,pair.2)] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact yes
    · change a x = !a x at yes
      cases h : a x <;> simp [h] at yes
    · change a y = !a y at yes
      cases h : a y <;> simp [h] at yes
  · intro h
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(root,b),List.mem_cons_self,h⟩

theorem fixedArm_sat (root x y : Nat) (b : Bool) : (fixedArm root x y b).Satisfiable :=
  ⟨fun _ => b,(fixedArm_exact root x y b _).mpr rfl⟩

def signedArms (b : Bool) : CNF Nat :=
  fixedArm 0 11 12 true ++ fixedArm 0 21 22 b ++ fixedArm 0 31 32 true

theorem signedArms_sat_iff (b : Bool) : (signedArms b).Satisfiable ↔ b = true := by
  constructor
  · rintro ⟨a,model⟩
    simp only [signedArms,CNF.eval_append,Bool.and_eq_true,fixedArm_exact] at model
    exact model.1.2.symm.trans model.1.1
  · rintro rfl
    exact ⟨fun _ => true,by simp [signedArms,CNF.eval_append,fixedArm_exact]⟩

theorem signedArms_same_support :
    (signedArms true).map (List.map Prod.fst) = (signedArms false).map (List.map Prod.fst) := rfl

set_option maxHeartbeats 2400000 in
theorem signedArms_profiles :
    inspect (signedArms true,0) = (some false,some true) ∧
      inspect (signedArms false,0) = (some false,some false) := by
  exact ⟨rfl,rfl⟩

end CanonicalResidual.BinaryTorsoPath.Articulation
