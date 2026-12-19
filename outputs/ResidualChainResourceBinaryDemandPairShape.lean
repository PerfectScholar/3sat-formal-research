import ResidualChainResourceDemandTrim
import ResidualChainResourceHardnessSat

namespace CanonicalResidual.ChainMatching.Resources.Lifting.BinaryDemand

open Cslib.Logic.PL

def Included (a b : List Nat) : Prop := ∀ x ∈ a,x ∈ b

def SinglePivot (table : CNF Nat) (target left right : List Nat) : Prop :=
  ∃ x ∈ left,∃ y ∈ right,x ∉ target ∧ y ∉ target ∧ clash table x y = true ∧
    (∀ v ∈ left,v ≠ x → v ∈ target) ∧ (∀ v ∈ right,v ≠ y → v ∈ target)

private theorem twoCheck_cross (table : CNF Nat) (target left right : List Nat) :
    DemandTrim.twoCheck table target left right = true ↔
      ∀ x ∈ left,∀ y ∈ right,x ∉ target → y ∉ target → clash table x y = true := by
  constructor
  · intro ok x hx y hy outX outY
    have first := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok x hx)).resolve_left
      (fun h => outX (List.contains_iff_mem.mp h))
    exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp first y hy)).resolve_left
      (fun h => outY (List.contains_iff_mem.mp h))
  · intro cross
    apply List.all_eq_true.mpr
    intro x hx
    by_cases there : x ∈ target
    · exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr there))
    apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro y hy
    by_cases present : y ∈ target
    · exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr present))
    · exact Bool.or_eq_true_iff.mpr (.inr (cross x hx y hy there present))

private theorem swap_clash (table : CNF Nat) (x y : Nat) : clash table x y = clash table y x := by
  simp only [clash,Bool.or_comm]

theorem twoCheck_one_partner (table : CNF Nat) (target left right : List Nat)
    (unique : ∀ {x y z : Nat}, clash table x y = true → clash table x z = true → y = z) :
    DemandTrim.twoCheck table target left right = true ↔
      Included left target ∨ Included right target ∨ SinglePivot table target left right := by
  rw [twoCheck_cross]
  classical
  constructor
  · intro cross
    by_cases a : Included left target
    · exact .inl a
    by_cases b : Included right target
    · exact .inr (.inl b)
    unfold Included at a b
    push Not at a b
    obtain ⟨x,hx,outX⟩ := a
    obtain ⟨y,hy,outY⟩ := b
    have xy := cross x hx y hy outX outY
    refine .inr (.inr ⟨x,hx,y,hy,outX,outY,xy,?_,?_⟩)
    · intro u hu ne
      by_contra outU
      have uy := cross u hu y hy outU outY
      rw [swap_clash table u y] at uy
      rw [swap_clash table x y] at xy
      exact ne (unique uy xy)
    · intro v hv ne
      by_contra outV
      exact ne (unique (cross x hx v hv outX outV) xy)
  · rintro (all | all | ⟨x,hx,y,hy,outX,outY,xy,leftRemainder,rightRemainder⟩) u hu v hv outU outV
    · exact (outU (all u hu)).elim
    · exact (outV (all v hv)).elim
    · have sameU : u = x := by by_contra h; exact outU (leftRemainder u hu h)
      have sameV : v = y := by by_contra h; exact outV (rightRemainder v hv h)
      simpa [sameU,sameV] using xy

theorem encoded_pair_shape (f : CNF Nat) (target left right : List Nat) :
    DemandTrim.twoCheck (collisionTable (Hardness.encode f)) target left right = true ↔
      Included left target ∨ Included right target ∨
        SinglePivot (collisionTable (Hardness.encode f)) target left right :=
  twoCheck_one_partner _ _ _ _ Hardness.clash_has_unique_partner

end CanonicalResidual.ChainMatching.Resources.Lifting.BinaryDemand
