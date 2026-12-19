import ResidualMonotoneSupportCompression
import ResidualMonotoneSupportNumbering
import ResidualMonotoneProductiveDouble
import ResidualJointMixedFourAnalytic

namespace CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis

open Cslib.Logic.PL
open MonotoneSynthesis (Chart pos positions pos_mem offer offer_iff takeRow table_of_source)

private def place {α : Type} {n : Nat} (e : Fin n ≃ α) (i : Fin n) (v : α) : Fin n ≃ α :=
  (Equiv.swap i (e.symm v)).trans e

private theorem place_here {α : Type} {n : Nat} (e : Fin n ≃ α) (i : Fin n) (v : α) :
    place e i v i = v := by simp [place]

private theorem place_away {α : Type} {n : Nat} (e : Fin n ≃ α) {i j : Fin n} {v : α}
    (different : j ≠ i) (unused : e j ≠ v) : place e i v j = e j := by
  have other : j ≠ e.symm v := fun eq => unused (by rw [eq, e.apply_symm_apply])
  simp [place, Equiv.swap_apply_of_ne_of_ne different other]

theorem checker_sat_of_source {f : CNF Nat} {aux : Finset Nat} {B : Bool → Finset Nat}
    (positive : ExteriorPositive f aux) (exact : RepresentsAll f aux B (fun _ => true))
    (sizes : ∀ i, (B i).card = 6) (count : aux.card = 5)
    (width : ∀ r ∈ f, r.length ≤ 3) (apart : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ a : Nat → Bool, (checkerFormula 5).eval a = true := by
  classical
  have large (i : Bool) : 4 ≤ (B i).card := by rw [sizes]; decide
  have enough (i : Bool) : 6 ≤ (B i).card := (sizes i).ge
  have valid := GuardTable.table_of_encoding positive exact large width apart
  obtain ⟨s, q, x, two, other, bounded⟩ := GuardTable.productive_pair_forces_half_of_five valid enough count.le
  let B' (b : Bool) := B (b ^^ s)
  have first : B' false = B s := by cases s <;> rfl
  have second : B' true = B (!s) := by cases s <;> rfl
  have sizes' (b : Bool) : (B' b).card = 6 := sizes (b ^^ s)
  have apart' : Pairwise fun i j => Disjoint (B' i) (B' j) := by
    intro i j ne
    exact apart (fun eq => ne ((by decide : ∀ i j s : Bool, (i ^^ s) = (j ^^ s) → i = j) _ _ _ eq))
  have exact' : RepresentsAll f aux B' (fun _ => true) := by
    intro a
    rw [exact a]
    constructor
    · intro yes i
      exact yes (i ^^ s)
    · intro yes i
      have same : ((i ^^ s) ^^ s) = i := (by decide : ∀ i s : Bool, ((i ^^ s) ^^ s) = i) i s
      simpa only [B', same] using yes (i ^^ s)
  let L := sideChoices f aux (B s) q
  obtain ⟨u, hu, v, hv, ne⟩ := Finset.one_lt_card.mp (show 1 < L.card from two)
  obtain ⟨w, hw⟩ := other
  have leftU : u ∈ B' false := first.symm ▸ (Finset.mem_filter.mp hu).1
  have leftV : v ∈ B' false := first.symm ▸ (Finset.mem_filter.mp hv).1
  have rightW : w ∈ B' true := second.symm ▸ (Finset.mem_filter.mp hw).1
  let U : ↥(B' false) := ⟨u, leftU⟩
  let V : ↥(B' false) := ⟨v, leftV⟩
  let W : ↥(B' true) := ⟨w, rightW⟩
  let base (b : Bool) : Fin 6 ≃ ↥(B' b) := ((B' b).equivFinOfCardEq (sizes' b)).symm
  let l₀ := place (base false) 0 U
  let l₁ := place l₀ 1 V
  let r₀ := place (base true) 0 W
  have l₀zero : l₀ 0 = U := place_here ..
  have l₁zero : l₁ 0 = U := (place_away (v := V) l₀ (by decide)
    (fun h => ne (congrArg Subtype.val (l₀zero.symm.trans h)))).trans l₀zero
  have l₁one : l₁ 1 = V := place_here ..
  have r₀zero : r₀ 0 = W := place_here ..
  let edge (b : Bool) : Fin 6 ≃ ↥(B' b) := match b with
    | false => l₁
    | true => r₀
  let cols := place (aux.equivFinOfCardEq count).symm (0 : Fin 5) x
  let C : Chart aux B' 5 := ⟨edge, cols, q⟩
  have at0 : C.name 0 = u := by
    have h := (C.name_pos false (0 : Fin 6)).trans (congrArg Subtype.val l₁zero)
    exact h
  have at1 : C.name 1 = v := by
    have h := (C.name_pos false (1 : Fin 6)).trans (congrArg Subtype.val l₁one)
    exact h
  have onset (i : Bool) : (C.boundary i 0).val ∈ sideChoices f aux (B' i) C.origin := by
    cases i
    · change (l₁ 0).val ∈ sideChoices f aux (B' false) q
      rw [l₁zero]
      change u ∈ sideChoices f aux (B' false) q
      rw [first]
      exact hu
    · change (r₀ 0).val ∈ sideChoices f aux (B' true) q
      rw [r₀zero]
      change w ∈ sideChoices f aux (B' true) q
      rw [second]
      exact hw
  have val := table_of_source C positive exact' (fun i => by rw [sizes']; decide) width apart' onset
  have pin : offer C f 1 0 = true := by
    apply (offer_iff (side := false) (by decide : 1 ∈ positions false)).mpr
    rw [at1, C.phase_zero, first]
    exact hv
  have pair : L = {u, v} := by
    have incl : ({u, v} : Finset Nat) ⊆ L := by
      intro t h
      rcases Finset.mem_insert.mp h with rfl | tail
      · exact hu
      · obtain rfl := Finset.mem_singleton.mp tail
        exact hv
    have size := bounded.1
    exact (Finset.eq_of_subset_of_card_le incl (by simpa [ne] using size)).symm
  have sorted : Table.excludesHalf 5 (offer C f) := by
    intro n hn p _ bit
    apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hn
    have small := List.mem_range.mp hj
    have inSide : j + 2 ∈ positions false := List.mem_range.mpr (by omega)
    have offered := (offer_iff inSide).mp on
    have colZero : C.columns 0 = x := place_here ..
    have inv : C.columns.symm x = 0 := by rw [← colZero, Equiv.symm_apply_apply]
    have pinned : C.phase p x = q x := by
      change (p.testBit ((C.columns.symm x).val) ^^ q x) = q x
      rw [inv]
      simp [bit]
    rw [first] at offered
    have present := bounded.2 (C.phase p) pinned offered
    change C.name (j + 2) ∈ L at present
    rw [pair] at present
    rcases Finset.mem_insert.mp present with equals | atLast
    · have zero := C.name_inj inSide (by decide : 0 ∈ positions false) (equals.trans at0.symm)
      omega
    · have equals := Finset.mem_singleton.mp atLast
      have one := C.name_inj inSide (by decide : 1 ∈ positions false) (equals.trans at1.symm)
      omega
  exact (checker_iff_table 5).mpr ⟨_, _, _, table_of_row_table val pin sorted⟩

theorem six_aux_of_checker_unsat {f : CNF Nat} {aux : Finset Nat} {B : Bool → Finset Nat}
    (refuted : (checkerFormula 5).Unsat) (positive : ExteriorPositive f aux)
    (exact : RepresentsAll f aux B (fun _ => true)) (sizes : ∀ i, (B i).card = 6)
    (width : ∀ r ∈ f, r.length ≤ 3) (apart : Pairwise fun i j => Disjoint (B i) (B j)) : 6 ≤ aux.card := by
  by_contra small
  have minimum := PairCapacity.five_aux_of_exact (fun i => (sizes i).ge) apart exact width
  obtain ⟨a, allowed⟩ := checker_sat_of_source positive exact sizes (by omega) width apart
  simp [refuted a] at allowed

theorem six_aux_of_lrat_check {f : CNF Nat} {aux : Finset Nat} {B : Bool → Finset Nat}
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (verified : Std.Tactic.BVDecide.LRAT.check proof (checkerFormula 5) = true)
    (positive : ExteriorPositive f aux) (exact : RepresentsAll f aux B (fun _ => true))
    (sizes : ∀ i, (B i).card = 6) (width : ∀ r ∈ f, r.length ≤ 3)
    (apart : Pairwise fun i j => Disjoint (B i) (B j)) : 6 ≤ aux.card :=
  six_aux_of_checker_unsat (Std.Tactic.BVDecide.LRAT.check_sound _ _ verified) positive exact sizes width apart

end CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis.six_aux_of_lrat_check
