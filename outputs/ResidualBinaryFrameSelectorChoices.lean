import ResidualBinaryFrameSelectorConflicts
import ResidualSelectorJointProjection

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open PhaseJoin.AffinePropagationBarrier (selector row row_eval)

def OneHot (x y z : Bool) : Prop :=
  (x = true ∧ y = false ∧ z = false) ∨
    (x = false ∧ y = true ∧ z = false) ∨ (x = false ∧ y = false ∧ z = true)

def OneChoice (f : CNF Nat) (a : Assignment) : Prop :=
  ∀ p ∈ f.zipIdx, OneHot (a (selector p.2 0)) (a (selector p.2 1)) (a (selector p.2 2))

private def chooseRow (a : Assignment) (i : Nat) : Bool × Bool × Bool :=
  Research.select (a (selector i 0)) (a (selector i 1)) (a (selector i 2))

private def thin (a : Assignment) : Assignment :=
  PhaseJoin.AffinePropagationBarrier.Joint.selectName (fun _ => false) (chooseRow a)

private theorem thin_values (a : Assignment) (i : Nat) :
    thin a (selector i 0) = (chooseRow a i).1 ∧
      thin a (selector i 1) = (chooseRow a i).2.1 ∧ thin a (selector i 2) = (chooseRow a i).2.2 := by
  have all : (thin a (selector i 0),thin a (selector i 1),thin a (selector i 2)) = chooseRow a i :=
    PhaseJoin.AffinePropagationBarrier.Joint.selectName_selectors _ _ i
  exact ⟨congrArg Prod.fst all,congrArg (fun p => p.2.1) all,congrArg (fun p => p.2.2) all⟩

private theorem choose_one (x y z : Bool) (odd : ((x ^^ y) ^^ z) = true) :
    OneHot (Research.select x y z).1 (Research.select x y z).2.1 (Research.select x y z).2.2 := by
  cases x <;> cases y <;> cases z <;> simp_all [Research.select,OneHot]

private theorem one_odd {x y z : Bool} (one : OneHot x y z) : ((x ^^ y) ^^ z) = true := by
  cases x <;> cases y <;> cases z <;> simp_all [OneHot]

private theorem thin_support (a : Assignment) (i k : Nat) (cap : k ≤ 2)
    (active : thin a (selector i k) = true) : a (selector i k) = true := by
  have bits := thin_values a i
  have which : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases which with rfl | rfl | rfl
  · rw [bits.1] at active
    exact active
  · rw [bits.2.1] at active
    exact (Bool.and_eq_true_iff.mp active).2
  · rw [bits.2.2] at active
    exact (Bool.and_eq_true_iff.mp active).2

theorem thin_to_one {f : CNF Nat} {a : Assignment} (parity : (selectorState f).1.Holds a)
    (fits : Compatible f a) : ∃ b, OneChoice f b ∧ Compatible f b := by
  refine ⟨thin a,?_,?_⟩
  · intro p hp
    have odd := (row_eval a p.2).mp (parity _ (List.mem_map_of_mem hp))
    have bits := thin_values a p.2
    rw [bits.1,bits.2.1,bits.2.2]
    exact choose_one _ _ _ odd
  · rintro x y edge ⟨onX,onY⟩
    have baseEdge := edge
    obtain ⟨d,hd,e,he,rfl,rfl,_,_⟩ := edge
    obtain ⟨p,_,k,kCap,rfl⟩ := ports_mem.mp hd
    obtain ⟨q,_,l,lCap,rfl⟩ := ports_mem.mp he
    exact fits _ _ baseEdge ⟨thin_support _ _ _ kCap onX,thin_support _ _ _ lCap onY⟩

theorem trim_compatible {f : CNF Nat} {a : Assignment} (board : (selectorState f).1.Holds a) :
    (trim (selectorState f)).2.eval a = true ↔ Compatible f a :=
  (AffineAbsorption.retain_exact ((selectorState f).1,project (selectorState f)) a board).trans
    (project_compatible f a)

theorem one_choice_exact (f : CNF Nat) : Satisfiable (trim (selectorState f)) ↔ ∃ a, OneChoice f a ∧ Compatible f a := by
  constructor
  · rintro ⟨a,board,model⟩
    exact thin_to_one board ((trim_compatible board).mp model)
  · rintro ⟨a,chosen,fits⟩
    have board : (selectorState f).1.Holds a := by
      intro e he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      exact (row_eval a p.2).mpr (one_odd (chosen p hp))
    exact ⟨a,board,(trim_compatible board).mpr fits⟩

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts
