import AffinePlaneCoordinateCNF
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

namespace AffinePlaneCoordinates.Controls

open AffinePivotDefect Module

abbrev Vec (n : Nat) := Fin n → F₂

def axis {n : Nat} (i : Fin n) : Vec n := Pi.single i 1

def u : Vec 3 := axis 0 + axis 1
def v : Vec 3 := axis 1
def w : Vec 3 := axis 2

def goodPlanes : Finset (Finset (Vec 3)) := {triangle u v,triangle u w}

def goodAxes : Finset (Vec 3) := {u,v,w}

theorem old_coordinates_width : (Finset.univ.filter fun i : Fin 3 => u i ≠ 0 ∨ w i ≠ 0).card = 3 := by
  decide +kernel

theorem good_shared : shared goodPlanes = {u} := by decide +kernel

private theorem good_wellFormed (P : Finset (Vec 3)) (hp : P ∈ goodPlanes) : IsPlane P := by
  simp only [goodPlanes,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ⟨u,v,by decide,by decide,by decide,rfl⟩
  · exact ⟨u,w,by decide,by decide,by decide,rfl⟩

private theorem good_axes_independent : Independent goodAxes := by
  have standard (i : Fin 3) : axis i ∈ span goodAxes := by
    have hu : u ∈ span goodAxes := mem_span (by simp [goodAxes])
    have hv : v ∈ span goodAxes := mem_span (by simp [goodAxes])
    have hw : w ∈ span goodAxes := mem_span (by simp [goodAxes])
    have sum : u+v = axis 0 := by decide +kernel
    fin_cases i
    · exact sum ▸ (span goodAxes).add_mem hu hv
    · exact hv
    · exact hw
  let basis := Pi.basisFun F₂ (Fin 3)
  have h : Submodule.span F₂ (Set.range basis) ≤ span goodAxes := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simpa [basis,Pi.basisFun_apply,axis] using standard i
  rw [basis.span_eq] at h
  have full : span goodAxes = ⊤ := le_antisymm le_top h
  apply (independent_iff_rank _).mpr
  have count : goodAxes.card = 3 := by decide +kernel
  rw [count,full,finrank_top]
  exact ((finrank_eq_card_basis basis).trans (Fintype.card_fin 3)).symm

theorem good_realizable : Realizable goodPlanes := by
  refine ⟨goodAxes,good_axes_independent,fun P hp => ?_⟩
  simp only [goodPlanes,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · refine ⟨{u,v},?_,?_,by decide⟩
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [triangle]
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [goodAxes]
  · refine ⟨{u,w},?_,?_,by decide⟩
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [triangle]
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [goodAxes]

def wideClause : AffinePivotDefect.Clause (Vec 3) := [(u,1),(w,1)]

theorem wide_clause_compiles :
    ∃ (axes : Finset (Vec 3)) (out : Cslib.Logic.PL.CNF (Axis axes)), Independent axes ∧
      (∀ c ∈ out, c.length ≤ 2) ∧
      (out.Satisfiable ↔ ∃ a : Vec 3 →ₗ[F₂] F₂, Satisfied [wideClause] a) := by
  apply simultaneous_binary_formula good_wellFormed ?_ good_realizable
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  refine ⟨triangle u w,by simp [goodPlanes],fun l hl => ?_⟩
  simp only [wideClause,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl <;> simp [triangle]

def a : Vec 9 := axis 0
def b : Vec 9 := axis 1
def c : Vec 9 := a+b

def badPairs : Finset (Vec 9 × Vec 9) :=
  {(a,axis 3),(a,axis 4),(b,axis 5),(b,axis 6),(c,axis 7),(c,axis 8)}

def badPlanes : Finset (Finset (Vec 9)) := badPairs.image fun p => triangle p.1 p.2

set_option maxRecDepth 14000
set_option maxHeartbeats 8000000

private theorem bad_pairs_valid (p : Vec 9 × Vec 9) (used : p ∈ badPairs) :
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by
  simp only [badPairs,Finset.mem_insert,Finset.mem_singleton] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem bad_wellFormed (P : Finset (Vec 9)) (hP : P ∈ badPlanes) : IsPlane P := by
  obtain ⟨p,used,rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨h₁,h₂,ne⟩ := bad_pairs_valid p used
  exact ⟨_,_,h₁,h₂,ne,rfl⟩

theorem bad_shared : shared badPlanes = triangle a b := by decide +kernel

theorem bad_local_fits (P : Finset (Vec 9)) (hP : P ∈ badPlanes) :
    (P ∩ shared badPlanes).card ≤ 2 := by
  obtain ⟨p,used,rfl⟩ := Finset.mem_image.mp hP
  rw [bad_shared]
  simp only [badPairs,Finset.mem_insert,Finset.mem_singleton] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem bad_realizability : ¬ Realizable badPlanes := by
  intro yes
  have indep := realizable_shared_independent bad_wellFormed yes
  rw [bad_shared] at indep
  have rank := (independent_iff_rank _).mp indep
  rw [span_triangle] at rank
  have bound : finrank F₂ (span ({a,b} : Finset (Vec 9))) ≤ ({a,b} : Finset (Vec 9)).card := by
    unfold span
    simpa using finrank_span_le_card (R := F₂) ((↑({a,b} : Finset (Vec 9))) : Set (Vec 9))
  have two : ({a,b} : Finset (Vec 9)).card = 2 := by decide +kernel
  have three : (triangle a b).card = 3 := by decide +kernel
  omega

end AffinePlaneCoordinates.Controls
