import ResidualWideAuxiliaryMinimum

namespace CanonicalResidual.WideAuxiliary

open Cslib.Logic.PL

def BlockHit (block : Finset Nat) (sign a : Nat → Bool) : Prop :=
  ∃ v ∈ block, a v = sign v

theorem blockHit_congr {block : Finset Nat} {sign a b : Nat → Bool}
    (agree : ∀ v ∈ block, a v = b v) : BlockHit block sign a ↔ BlockHit block sign b := by
  exact exists_congr (fun v => and_congr_right (fun member => by rw [agree v member]))

private theorem pad_two {aux block : Finset Nat} (small : aux.card ≤ 2) (outside : Disjoint block aux) :
    ∃ x y, x ≠ y ∧ x ∉ block ∧ y ∉ block ∧ ∀ v ∈ aux, v = x ∨ v = y := by
  classical
  by_cases two : aux.card = 2
  · obtain ⟨x, y, neq, rfl⟩ := Finset.card_eq_two.mp two
    have xIn : x ∈ ({x, y} : Finset Nat) := by simp
    have yIn : y ∈ ({x, y} : Finset Nat) := by simp
    exact ⟨x, y, neq, fun used => Finset.disjoint_left.mp outside used xIn,
      fun used => Finset.disjoint_left.mp outside used yIn, fun v used => by simpa using used⟩
  by_cases some : aux.Nonempty
  · obtain ⟨x, used⟩ := some
    obtain ⟨y, fresh⟩ := Infinite.exists_notMem_finset (insert x block)
    have one : aux.card ≤ 1 := by omega
    have neq : x ≠ y := fun h => fresh (h ▸ Finset.mem_insert_self x block)
    exact ⟨x, y, neq, fun inBlock => Finset.disjoint_left.mp outside inBlock used,
      fun inBlock => fresh (Finset.mem_insert_of_mem inBlock),
      fun v seen => Or.inl (Finset.card_le_one_iff.mp one seen used)⟩
  · obtain ⟨x, xFree⟩ := Infinite.exists_notMem_finset block
    obtain ⟨y, fresh⟩ := Infinite.exists_notMem_finset (insert x block)
    have neq : x ≠ y := fun h => fresh (h ▸ Finset.mem_insert_self x block)
    exact ⟨x, y, neq, xFree, fun inBlock => fresh (Finset.mem_insert_of_mem inBlock),
      fun v used => (some ⟨v, used⟩).elim⟩

private theorem block_card_le_width {g : CNF Nat} {block : Finset Nat} {sign : Nat → Bool} {k : Nat}
    (exact : ∀ a, g.eval a = true ↔ BlockHit block sign a)
    (width : ∀ r ∈ g, r.length ≤ k) : block.card ≤ k := by
  classical
  let off (v : Nat) := !sign v
  have miss : ¬ g.eval off = true := by
    intro yes
    obtain ⟨v, _, chosen⟩ := (exact off).mp yes
    simp [off] at chosen
  obtain ⟨r, used, rowOff⟩ : ∃ r ∈ g, ¬ Clause.eval off r = true := by
    have no : ¬ ∀ r ∈ g, Clause.eval off r = true := fun h => miss ((CNF.eval_eq_true_iff ..).mpr h)
    push Not at no
    exact no
  have occurs : block ⊆ (r.map Prod.fst).toFinset := by
    intro v member
    let a (u : Nat) := if u = v then sign u else off u
    have yes := (exact a).mpr ⟨v, member, by simp [a]⟩
    obtain ⟨l, present, on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r used)
    have same : l.1 = v := by
      by_contra neq
      exact rowOff ((Clause.eval_eq_true_iff ..).mpr ⟨l, present, by simpa [a, neq] using on⟩)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, present, same⟩)
  exact (Finset.card_le_card occurs).trans ((List.toFinset_card_le _).trans (by simpa using width r used))

theorem signed_block_needs_three {f : CNF Nat} {aux block : Finset Nat} {sign : Nat → Bool}
    (large : 6 ≤ block.card) (external : Disjoint block aux)
    (exact : ∀ a, ExtendsBy f aux a ↔ BlockHit block sign a)
    (width : ∀ r ∈ f, r.length ≤ 3) : 3 ≤ aux.card := by
  by_contra short
  obtain ⟨x, y, different, xFree, yFree, covered⟩ := pad_two (by omega) external
  let p : PairProjection.Input := (f, (x, y))
  have projected (a : Nat → Bool) : (PairProjection.TwoCover.projectFive p).eval a = true ↔ BlockHit block sign a := by
    rw [PairProjection.TwoCover.projectFive_exact p different width]
    constructor
    · rintro ⟨b, agrees, model⟩
      have hit := (exact b).mp ⟨b, fun _ _ => rfl, model⟩
      apply (blockHit_congr (a := b) (b := a) ?_).mp hit
      intro v member
      have neqX : v ≠ x := fun h => xFree (h ▸ member)
      have neqY : v ≠ y := fun h => yFree (h ▸ member)
      exact agrees v neqX neqY
    · intro hit
      obtain ⟨b, agrees, model⟩ := (exact a).mpr hit
      exact ⟨b, fun v xNe yNe => agrees v (fun seen => (covered v seen).elim xNe yNe), model⟩
  have max := block_card_le_width projected (PairProjection.TwoCover.projectFive_width p width)
  omega

end CanonicalResidual.WideAuxiliary

#print axioms CanonicalResidual.WideAuxiliary.signed_block_needs_three
