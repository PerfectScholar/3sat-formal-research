import ResidualAffineBinaryCoverCNF

namespace CanonicalResidual.AffineBinaryCover.Replay

open ParityMajorityCover (BitField Vector)
open Module
open AffinePivotDefect (bit_cases)

set_option maxHeartbeats 2800000

abbrev Names := Bool × Fin 3

def row (p : Bool) : Vector Names →ₗ[BitField] BitField :=
  (LinearMap.proj (p, (0 : Fin 3)) : Vector Names →ₗ[BitField] BitField) +
    LinearMap.proj (p, (1 : Fin 3)) + LinearMap.proj (p, (2 : Fin 3))

def allRows : Vector Names →ₗ[BitField] (Bool → BitField) := LinearMap.pi row

def board : Space Names := allRows.ker

theorem in_board (x : Vector Names) : x ∈ board ↔ ∀ p, x (p,0) + x (p,1) + x (p,2) = 0 := by
  rw [board,LinearMap.mem_ker]
  exact ⟨fun h => congrFun h,fun h => funext h⟩

theorem board_rank : finrank BitField board = 4 := by
  have onto : Function.Surjective allRows := by
    intro f
    refine ⟨fun j => if j.2 = 0 then f j.1 else 0,?_⟩
    funext p
    change (if (0 : Fin 3) = 0 then f p else 0) +
      (if (1 : Fin 3) = 0 then f p else 0) + (if (2 : Fin 3) = 0 then f p else 0) = f p
    simp
  have count := allRows.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin] at count
  change 2 + finrank BitField board = 2*3 at count
  omega

def unit (p : Bool) : Vector Names := fun i => if i.1 = p ∧ i.2 ≠ 2 then 1 else 0

private theorem unit_nonzero (p : Bool) : unit p ≠ 0 := by
  intro eq
  have hit := congrFun eq (p,0)
  have one : unit p (p,0) = 1 := by simp [unit]
  exact one_ne_zero (one.symm.trans hit)

private theorem cross : unit false * unit true = 0 := by
  funext ⟨p,j⟩
  cases p <;> simp [unit,Pi.mul_apply]

private theorem unit_in_board (p : Bool) : unit p ∈ board := by
  apply (in_board _).mpr
  cases p <;> intro q <;> cases q <;> decide

noncomputable def chosen : Finset (Vector Names) := by
  classical exact {unit false,unit true}

private theorem chosen_member (x : Vector Names) :
    x ∈ chosen ↔ x = unit false ∨ x = unit true := by
  classical simp [chosen]

theorem chosen_card : chosen.card = 2 := by
  classical
  have different : unit false ≠ unit true := by
    intro eq
    have h := congrFun eq (false,0)
    change (1 : BitField) = 0 at h
    exact one_ne_zero h
  simp [chosen,different]

private def meets (x : Vector Names) (p : Bool) : Prop := ∃ i : Fin 3, x (p,i) ≠ 0

private theorem disjoint_triples {x y : Vector Names} (hx : x ∈ board) (hy : y ∈ board)
    (separate : x*y=0) (p : Bool) : ¬ (meets x p ∧ meets y p) := by
  have clash : ∀ a b c u v w : BitField,
      a+b+c=0 → u+v+w=0 → a*u=0 → b*v=0 → c*w=0 →
      (a=0 ∧ b=0 ∧ c=0) ∨ (u=0 ∧ v=0 ∧ w=0) := by
    intro a b c u v w
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
      rcases bit_cases c with rfl | rfl <;> rcases bit_cases u with rfl | rfl <;>
      rcases bit_cases v with rfl | rfl <;> rcases bit_cases w with rfl | rfl <;> decide
  have val (i : Fin 3) : x (p,i) * y (p,i) = 0 := congrFun separate (p,i)
  obtain ⟨x0,x1,x2⟩ | ⟨y0,y1,y2⟩ := clash _ _ _ _ _ _
    ((in_board _).mp hx p) ((in_board _).mp hy p) (val 0) (val 1) (val 2)
  · rintro ⟨⟨j,d⟩,_⟩
    fin_cases j
    · exact d x0
    · exact d x1
    · exact d x2
  · rintro ⟨_,⟨j,d⟩⟩
    fin_cases j
    · exact d y0
    · exact d y1
    · exact d y2

theorem chosen_optimal : Optimal board chosen := by
  classical
  have blocks : Blocks chosen := by
    constructor
    · intro x hx
      rcases (chosen_member x).mp hx with rfl | rfl <;> exact unit_nonzero _
    · intro x hx y hy diff
      rcases (chosen_member x).mp hx with rfl | rfl <;> rcases (chosen_member y).mp hy with rfl | rfl
      · exact (diff rfl).elim
      · exact cross
      · rw [mul_comm]
        exact cross
      · exact (diff rfl).elim
  refine ⟨blocks,?_,?_⟩
  · intro x hx
    rcases (chosen_member x).mp hx with rfl | rfl <;> exact unit_in_board _
  · intro s hs inside
    let label (u : ↥s) : Bool := if meets u.val false then false else true
    have hit (u : ↥s) : meets u.val (label u) := by
      unfold label
      split
      · assumption
      · rename_i front
        by_contra back
        apply hs.1 u.val u.property
        funext ⟨p,i⟩
        cases p
        · by_contra m
          exact front ⟨i,m⟩
        · by_contra m
          exact back ⟨i,m⟩
    have inj : Function.Injective label := by
      intro u w same
      apply Subtype.ext
      by_contra diff
      have apart := hs.2 u.val u.property w.val w.property diff
      exact disjoint_triples (inside _ u.property) (inside _ w.property) apart (label u)
        ⟨hit u,same.symm ▸ hit w⟩
    have bound := Fintype.card_le_of_injective label inj
    rw [Fintype.card_coe,Fintype.card_bool] at bound
    rwa [chosen_card]

theorem two_rows_need_four_parts (m : Nat) (C : Fin m → Vector Names → Prop)
    (sound : ∀ i x, C i x → x ∈ board) (cover : ∀ x, x ∈ board → ∃ i, C i x)
    (stable : ∀ i, Stable (C i)) : 4 ≤ m := by
  have h := cover_lower chosen_optimal 0 C
    (fun i x hx => by simpa [coset] using sound i x hx)
    (fun x hx => cover x (by simpa [coset] using hx)) stable
  rw [board_rank,chosen_card,Fintype.card_fin] at h
  exact h

theorem two_rows_binary_cover_attains :
    ∃ (I : Type) (_ : Fintype I) (fs : I → Cslib.Logic.PL.CNF Names),
      Fintype.card I = 4 ∧ (∀ i r, r ∈ fs i → r.length ≤ 2) ∧
      ∀ x, x ∈ board ↔ ∃ i, (fs i).eval (writeBits x) = true := by
  obtain ⟨I,fi,fs,size,thin,exact'⟩ := binary_cover_attained chosen_optimal 0
  refine ⟨I,fi,fs,?_,thin,?_⟩
  · rw [board_rank,chosen_card] at size
    exact size
  · simpa [coset] using exact'

end CanonicalResidual.AffineBinaryCover.Replay
