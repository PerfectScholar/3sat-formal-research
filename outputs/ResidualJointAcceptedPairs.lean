import ResidualJointPairCapacity

namespace CanonicalResidual.WideAuxiliary.JointBoundary.PairCapacity

open Cslib.Logic.PL

variable {f : CNF Nat} {aux : Finset Nat} {B : Bool → Finset Nat} {sign : Nat → Bool}

def pairAssign (sign : Nat → Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  if v = p.1 ∨ v = p.2 then sign v else !sign v

noncomputable def accepted (f : CNF Nat) (aux : Finset Nat) (B : Bool → Finset Nat)
    (sign : Nat → Bool) (q : Phase aux) : Finset (Nat × Nat) :=
  (phaseChoices f aux B sign q).image fun p => ((p false).val, (p true).val)

private theorem grid_eq_pair (sign : Nat → Bool) (p : Picks B) :
    gridAssign sign p = pairAssign sign ((p false).val, (p true).val) := by
  funext v
  have same : (∃ i, (p i).val = v) ↔ v = (p false).val ∨ v = (p true).val := by
    constructor
    · rintro ⟨i, eq⟩
      cases i
      · exact Or.inl eq.symm
      · exact Or.inr eq.symm
    · rintro (eq | eq)
      · exact ⟨false, eq.symm⟩
      · exact ⟨true, eq.symm⟩
  simp [gridAssign, pairAssign, same]

private theorem mem_phase_eval {q : Phase aux} {p : Picks B} :
    p ∈ phaseChoices f aux B sign q ↔ f.eval (withPhase aux q (gridAssign sign p)) = true := by
  classical
  unfold phaseChoices
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, b, outside, fixed, yes⟩
    have equal : withPhase aux q (gridAssign sign p) = b := by
      funext v
      by_cases hv : v ∈ aux
      · simp [withPhase, hv, fixed v hv]
      · simp [withPhase, hv, outside v hv]
    rwa [equal]
  · intro yes
    exact ⟨Finset.mem_univ _, withPhase aux q (gridAssign sign p),
      fun v hv => by simp [withPhase, hv], fun v hv => by simp [withPhase, hv], yes⟩

theorem mem_accepted {q : Phase aux} {p : Nat × Nat} : p ∈ accepted f aux B sign q ↔
    p.1 ∈ B false ∧ p.2 ∈ B true ∧ f.eval (withPhase aux q (pairAssign sign p)) = true := by
  classical
  constructor
  · intro seen
    obtain ⟨choices, member, rfl⟩ := Finset.mem_image.mp seen
    have yes := mem_phase_eval.mp member
    rw [grid_eq_pair] at yes
    exact ⟨(choices false).property, (choices true).property, yes⟩
  · rintro ⟨left, right, yes⟩
    let choices : Picks B := fun
      | false => ⟨p.1, left⟩
      | true => ⟨p.2, right⟩
    apply Finset.mem_image.mpr
    refine ⟨choices, mem_phase_eval.mpr ?_, by cases p; rfl⟩
    rw [grid_eq_pair]
    exact yes

theorem accepted_cover (exact : RepresentsAll f aux B sign) {v w : Nat}
    (inLeft : v ∈ B false) (inRight : w ∈ B true) :
    ∃ q, (v, w) ∈ accepted f aux B sign q := by
  let p : Nat × Nat := (v, w)
  have target : Holds B sign (pairAssign sign p) := by
    intro i
    cases i
    · exact ⟨v, inLeft, by simp [pairAssign, p]⟩
    · exact ⟨w, inRight, by simp [pairAssign, p]⟩
  obtain ⟨q, yes⟩ := (extensions_as_phases ..).mp ((exact _).mpr target)
  exact ⟨q, mem_accepted.mpr ⟨inLeft, inRight, yes⟩⟩

theorem accepted_pool_cap (exact : RepresentsAll f aux B sign) (large : ∀ i, 4 ≤ (B i).card)
    (width : ∀ r ∈ f, r.length ≤ 3) (apart : Pairwise fun i j => Disjoint (B i) (B j))
    (q : Phase aux) (i : Bool) : (pool (accepted f aux B sign) i q).card ≤ 2 := by
  classical
  have same : pool (accepted f aux B sign) i q =
      ((phaseChoices f aux B sign q).image fun p => p i).image Subtype.val := by
    cases i <;> simp [pool, accepted, side, Finset.image_image, Function.comp_def]
  rw [same]
  exact Finset.card_image_le.trans (phaseChoices_coordinate exact large width apart q i)

theorem accepted_cap (exact : RepresentsAll f aux B sign) (large : ∀ i, 4 ≤ (B i).card)
    (width : ∀ r ∈ f, r.length ≤ 3) (apart : Pairwise fun i j => Disjoint (B i) (B j))
    (q : Phase aux) : (accepted f aux B sign q).card ≤ 4 := by
  classical
  unfold accepted
  exact Finset.card_image_le.trans (by simpa using phaseChoices_card exact large width apart q)

theorem accepted_in_block {q : Phase aux} {p : Nat × Nat} (seen : p ∈ accepted f aux B sign q)
    (i : Bool) : side i p ∈ B i := by
  have parts := mem_accepted.mp seen
  cases i
  · exact parts.1
  · exact parts.2.1

theorem pair_selects_side (apart : Pairwise fun i j => Disjoint (B i) (B j))
    {q : Phase aux} {p : Nat × Nat} (seen : p ∈ accepted f aux B sign q)
    {i : Bool} {v : Nat} (inBlock : v ∈ B i) : pairAssign sign p v = sign v ↔ side i p = v := by
  have noOther : v ≠ side (!i) p := fun same => Finset.disjoint_left.mp
    (apart ((by decide : ∀ i : Bool, i ≠ !i) i)) inBlock (same.symm ▸ accepted_in_block seen (!i))
  cases i <;> simp [side, pairAssign] at noOther ⊢ <;> simp [noOther, eq_comm]

end CanonicalResidual.WideAuxiliary.JointBoundary.PairCapacity
