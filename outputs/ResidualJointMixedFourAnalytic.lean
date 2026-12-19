import ResidualJointAcceptedPairs

/-! A shared mate lets us erase one side of an accepted grid assignment. A row
refuting the erasure must name both restored choices and one auxiliary. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.PairCapacity

open Cslib.Logic.PL GuardTable

variable {f : CNF Nat} {aux : Finset Nat} {B : Bool → Finset Nat} {sign : Nat → Bool}

private def only (sign : Nat → Bool) (w v : Nat) : Bool := if v = w then sign v else !sign v

private theorem agrees_off_side (sign : Nat → Bool) (i : Bool) (p : Nat × Nat) {v : Nat}
    (different : v ≠ side i p) : pairAssign sign p v = only sign (side (!i) p) v := by
  cases i <;> simp [side] at different ⊢ <;> simp [pairAssign, only, different]

private theorem false_row_mentions_aux (exact : RepresentsAll f aux B sign)
    (large : ∀ i, 4 ≤ (B i).card) {r : Clause Nat} (used : r ∈ f) (width : r.length ≤ 3)
    {a : Nat → Bool} (off : ¬ Clause.eval a r = true) : ∃ l ∈ r, l.1 ∈ aux := by
  classical
  by_contra no
  push Not at no
  let names := (r.map Prod.fst).toFinset
  let patch (v : Nat) := if v ∈ names then a v else sign v
  have few : names.card ≤ 3 :=
    (List.toFinset_card_le (r.map Prod.fst)).trans (by simpa using width)
  have target : Holds B sign patch := by
    intro i
    obtain ⟨v, inBlock, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := names) (t := B i) (by have h := large i; omega)
    exact ⟨v, inBlock, by simp [patch, fresh]⟩
  obtain ⟨b, agrees, model⟩ := (exact _).mpr target
  obtain ⟨l, here, on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r used)
  have named : l.1 ∈ names := List.mem_toFinset.mpr (List.mem_map_of_mem here)
  exact off ((Clause.eval_eq_true_iff ..).mpr ⟨l, here, by simpa [agrees _ (no l here), patch, named] using on⟩)

theorem shared_mate_forces_half (exact : RepresentsAll f aux B sign)
    (large : ∀ i, 4 ≤ (B i).card) (width : ∀ r ∈ f, r.length ≤ 3)
    (apart : Pairwise fun i j => Disjoint (B i) (B j)) {q : Phase aux} (i : Bool)
    {p t : Nat × Nat} (pOk : p ∈ accepted f aux B sign q) (tOk : t ∈ accepted f aux B sign q)
    (mate : side (!i) p = side (!i) t) (different : side i p ≠ side i t) :
    ∃ x, BoundedHalf (pool (accepted f aux B sign)) i x (q x) {side i p, side i t} := by
  classical
  let w := side (!i) p
  let a := only sign w
  let b := withPhase aux q a
  have opposite : ∀ i : Bool, i ≠ !i := by decide
  have wElsewhere : w ∈ B (!i) := accepted_in_block pOk (!i)
  have notMate {v : Nat} (member : v ∈ B i) : v ≠ w := fun e =>
    Finset.disjoint_left.mp (apart (opposite i)) member (e.symm ▸ wElsewhere)
  have bad : ¬ f.eval b = true := by
    intro h
    obtain ⟨v, member, chosen⟩ := (exact a).mp ((extensions_as_phases ..).mpr ⟨q, h⟩) i
    simp [a, only, notMate member] at chosen
  obtain ⟨r, used, rowOff⟩ : ∃ r ∈ f, ¬ Clause.eval b r = true := by
    have no : ¬ ∀ r ∈ f, Clause.eval b r = true := fun h => bad ((CNF.eval_eq_true_iff ..).mpr h)
    push Not at no
    exact no
  have off (l : Literal Nat) (member : l ∈ r) : b l.1 ≠ l.2 := fun yes =>
    rowOff ((Clause.eval_eq_true_iff ..).mpr ⟨l, member, yes⟩)
  have restored {s : Nat × Nat} (seen : s ∈ accepted f aux B sign q) (same : side (!i) s = w) :
      (side i s, sign (side i s)) ∈ r := by
    have source := (mem_accepted.mp seen).2.2
    obtain ⟨l, inRow, on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp source r used)
    have external : l.1 ∉ aux := by
      intro internal
      exact off l inRow (by simpa [b, withPhase, internal] using on)
    have varEq : l.1 = side i s := by
      by_contra unequal
      have agree := agrees_off_side sign i s unequal
      exact off l inRow (by simpa [b, a, withPhase, external, agree, same] using on)
    have hit := (pair_selects_side apart seen (accepted_in_block seen i)).mpr rfl
    have value : sign (side i s) = l.2 := by
      rw [withPhase, dite_eq_right external, varEq, hit] at on
      exact on
    have litEq : l = (side i s, sign (side i s)) := Prod.ext varEq value.symm
    exact litEq ▸ inRow
  have lOn := restored pOk rfl
  have rOn := restored tOk mate.symm
  obtain ⟨g, gOn, gAux⟩ := false_row_mentions_aux exact large used (width r used) rowOff
  have live (j : Bool) : (B j).Nonempty := Finset.card_pos.mp (by have h := large j; omega)
  have disjoint := boundary_disjoint_aux exact live apart i
  have pFree : side i p ∉ aux := fun h => Finset.disjoint_left.mp disjoint (accepted_in_block pOk i) h
  have tFree : side i t ∉ aux := fun h => Finset.disjoint_left.mp disjoint (accepted_in_block tOk i) h
  let l : Literal Nat := (side i p, sign (side i p))
  let m : Literal Nat := (side i t, sign (side i t))
  have distinct : l ≠ m := fun eq => different (congrArg (fun k : Literal Nat => k.1) eq)
  have lNe : l ≠ g := by
    intro eq
    have same : side i p = g.1 := congrArg (fun k : Literal Nat => k.1) eq
    exact pFree (same.symm ▸ gAux)
  have mNe : m ≠ g := by
    intro eq
    have same : side i t = g.1 := congrArg (fun k : Literal Nat => k.1) eq
    exact tFree (same.symm ▸ gAux)
  have three : ({l, m, g} : Finset (Literal Nat)).card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨distinct, lNe, mNe⟩
  have all : ({l, m, g} : Finset (Literal Nat)) = r.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro k member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl | rfl
      · exact List.mem_toFinset.mpr lOn
      · exact List.mem_toFinset.mpr rOn
      · exact List.mem_toFinset.mpr gOn
    · rw [three]
      exact (List.toFinset_card_le _).trans (width r used)
  let x : ↥aux := ⟨g.1, gAux⟩
  have gOff : q x ≠ g.2 := by simpa [x, b, withPhase, gAux] using off g gOn
  refine ⟨x, Finset.card_le_two, ?_⟩
  intro phase pinned v inPool
  obtain ⟨s, seen, rfl⟩ := Finset.mem_image.mp inPool
  have source := (mem_accepted.mp seen).2.2
  obtain ⟨k, inRow, on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp source r used)
  have listed : k ∈ ({l, m, g} : Finset (Literal Nat)) := all.symm ▸ List.mem_toFinset.mpr inRow
  simp only [Finset.mem_insert, Finset.mem_singleton] at listed
  rcases listed with rfl | rfl | rfl
  · have hit : pairAssign sign s (side i p) = sign (side i p) := by simpa [l, withPhase, pFree] using on
    exact Finset.mem_insert.mpr (Or.inl ((pair_selects_side apart seen (accepted_in_block pOk i)).mp hit))
  · have hit : pairAssign sign s (side i t) = sign (side i t) := by simpa [m, withPhase, tFree] using on
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
      ((pair_selects_side apart seen (accepted_in_block tOk i)).mp hit)))
  · exact (gOff (by simpa [withPhase, gAux, x, pinned] using on)).elim

theorem three_accepted_force_half (exact : RepresentsAll f aux B sign)
    (large : ∀ i, 4 ≤ (B i).card) (width : ∀ r ∈ f, r.length ≤ 3)
    (apart : Pairwise fun i j => Disjoint (B i) (B j)) (q : Phase aux)
    (three : 3 ≤ (accepted f aux B sign q).card) (i : Bool) :
    ∃ x s, BoundedHalf (pool (accepted f aux B sign)) i x (q x) s := by
  classical
  let T := accepted f aux B sign q
  have collision : ∃ p ∈ T, ∃ t ∈ T, side (!i) p = side (!i) t ∧ side i p ≠ side i t := by
    by_contra no
    push Not at no
    have injective : Set.InjOn (side (!i)) (T : Set (Nat × Nat)) := by
      intro p hp t ht same
      have other := no p hp t ht same
      cases i
      · exact Prod.ext other same
      · exact Prod.ext same other
    have sameSize := Finset.card_image_of_injOn injective
    have upper := accepted_pool_cap exact large width apart q (!i)
    change (T.image (side (!i))).card ≤ 2 at upper
    change 3 ≤ T.card at three
    omega
  obtain ⟨p, pOk, t, tOk, mate, different⟩ := collision
  obtain ⟨x, half⟩ := shared_mate_forces_half exact large width apart i pOk tOk mate different
  exact ⟨x, _, half⟩

theorem five_aux_of_exact {f : CNF Nat} (sizes : ∀ i, 6 ≤ (B i).card)
    (apart : Pairwise fun i j => Disjoint (B i) (B j)) (exact : RepresentsAll f aux B sign)
    (width : ∀ r ∈ f, r.length ≤ 3) : 5 ≤ aux.card := by
  have large (i : Bool) : 4 ≤ (B i).card := (by decide : 4 ≤ 6).trans (sizes i)
  have conditions : Conditions B (accepted f aux B sign) :=
    ⟨fun _ hv _ hw => accepted_cover exact hv hw, accepted_cap exact large width apart,
      three_accepted_force_half exact large width apart⟩
  exact five_aux_of_coupled_table conditions sizes

end CanonicalResidual.WideAuxiliary.JointBoundary.PairCapacity

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.PairCapacity.shared_mate_forces_half
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.PairCapacity.five_aux_of_exact
