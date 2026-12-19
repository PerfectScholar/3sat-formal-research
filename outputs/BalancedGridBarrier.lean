import GridEliminationObstruction
import ResidualMatching

/-! Requiring both phases on every line keeps the resolution obstruction
and makes every nonempty subset of the cells overfull for matching. -/
namespace CanonicalResidual.GridBarrier

open Cslib.Logic.PL Finset

private def negativeRow (r : Nat) : Row := {(3*r, false), (3*r+1, false), (3*r+2, false)}
private def positiveColumn (c : Nat) : Row := {(c, true), (c+3, true), (c+6, true)}

def balancedRows : Key :=
  localGrid ∪ {negativeRow 0, negativeRow 1, negativeRow 2,
    positiveColumn 0, positiveColumn 1, positiveColumn 2}

def balancedShape : GridShape where
  rows := balancedRows
  rowInfo := by decide
  blockerInfo := by decide
  model s := by unfold Holds; cases s <;> decide

private def privateCells : Finset Nat := {1,2,3,4,6,8}

private def privateChoice (r : Row) : Nat :=
  if r = positiveRow 0 then 1 else if r = positiveRow 1 then 3 else
  if r = positiveRow 2 then 8 else if r = negativeColumn 0 then 6 else
  if r = negativeColumn 1 then 4 else 2

theorem basicGrid_private_matching :
    ∃ assigned : Finset Nat, ∃ select : Row → Nat, 0 ∉ assigned ∧
      touched localGrid assigned = localGrid ∧ Matches localGrid assigned select := by
  refine ⟨privateCells, privateChoice, by decide, by decide, ?_⟩
  change (∀ r ∈ touched localGrid privateCells, ∀ q ∈ touched localGrid privateCells,
      privateChoice r = privateChoice q → r = q) ∧
    (∀ r ∈ touched localGrid privateCells,
      privateChoice r ∈ privateCells ∧ ∃ s : Bool, (privateChoice r, s) ∈ r)
  decide

def balancedRepairNames : Finset Nat := {1,2,3,5,6,7}

def balancedRepairValue (i : Nat) : Bool := decide (i ∈ ({1,5,6} : Finset Nat))

theorem balanced_private_support :
    ∀ r ∈ balancedRows, ∃ l ∈ r, l.1 ∈ balancedRepairNames ∧ balancedRepairValue l.1 = l.2 := by
  decide

theorem balanced_private_repair (a : Nat → Bool) :
    ∃ b : Nat → Bool, (∀ v ∉ balancedRepairNames, b v = a v) ∧ Holds b balancedRows := by
  refine ⟨fun v => if v ∈ balancedRepairNames then balancedRepairValue v else a v, ?_, ?_⟩
  · intro v outside
    exact ite_eq_right outside
  · intro r present
    obtain ⟨l, member, assigned, value⟩ := balanced_private_support r present
    exact ⟨l, member, (ite_eq_left assigned).trans value⟩

private def cells (root : Nat) : Fin 9 ↪ Nat := Fin.valEmbedding.trans (shift root)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem balanced_overfull : ∀ s : Finset (Fin 9), s.Nonempty →
    s.card < (touched balancedRows (s.map Fin.valEmbedding)).card := by decide

theorem balanced_grid_no_matching (f : Key) (assigned : Finset Nat)
    (subset : assigned ⊆ vars (paddedOf balancedShape f)) (nonempty : assigned.Nonempty) :
    ¬ ∃ select, Matches (paddedOf balancedShape f) assigned select := by
  obtain ⟨v, hv⟩ := nonempty
  obtain ⟨root, rootUsed, phase, rfl⟩ := names_of_padded (subset hv)
  let s : Finset (Fin 9) := Finset.univ.filter fun i => cells root i ∈ assigned
  have nonempty : s.Nonempty := ⟨phase, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  rintro ⟨select, certificate⟩
  let affected := touched balancedRows (s.map Fin.valEmbedding)
  let moved (r : Row) := r.map (litMap (shift root))
  have movedHit (r : Row) (hr : r ∈ affected) :
      moved r ∈ touched (paddedOf balancedShape f) assigned := by
    obtain ⟨row, l, hl, cell⟩ := mem_touched.mp hr
    obtain ⟨i, chosen, eq⟩ := Finset.mem_map.mp cell
    refine mem_touched.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨root, rootUsed, mem_rename.mpr ⟨r, row, rfl⟩⟩), litMap (shift root) l,
      Finset.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
    have marked := (Finset.mem_filter.mp chosen).2
    change i.val = l.1 at eq
    change shift root l.1 ∈ assigned
    exact (congrArg (shift root) eq) ▸ marked
  have injection : Set.InjOn (select ∘ moved) affected := by
    intro r hr q hq eq
    exact Finset.map_injective _ (certificate.1
      (movedHit r hr) (movedHit q hq) eq)
  have fits : affected.image (select ∘ moved) ⊆ s.map (cells root) := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨assignedName, b, lit⟩ := certificate.2 _ (movedHit r hr)
    obtain ⟨l, hl, eq⟩ := Finset.mem_map.mp lit
    have valid := (balancedShape.rowInfo _ (mem_touched.mp hr).1).2 _ hl
    let i : Fin 9 := ⟨l.1, valid⟩
    have same : cells root i = select (moved r) := congrArg Prod.fst eq
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      same.symm ▸ assignedName⟩, same⟩
  have enough := Finset.card_le_card fits
  rw [Finset.card_image_of_injOn injection, Finset.card_map] at enough
  exact (not_lt_of_ge enough) (balanced_overfull s nonempty)

theorem balanced_grid_fixed (f : Key) (width : ∀ r ∈ f, 3 ≤ r.card) :
    pickEliminate (paddedOf balancedShape f) = none :=
  paddedOf_pick_none balancedShape f width

theorem balanced_grid_sat (f : Key) : Sat (paddedOf balancedShape f) ↔ Sat f :=
  paddedOf_sat balancedShape f

end CanonicalResidual.GridBarrier

#print axioms CanonicalResidual.GridBarrier.balanced_overfull
#print axioms CanonicalResidual.GridBarrier.basicGrid_private_matching
#print axioms CanonicalResidual.GridBarrier.balanced_private_repair
#print axioms CanonicalResidual.GridBarrier.balanced_grid_no_matching
#print axioms CanonicalResidual.GridBarrier.balanced_grid_fixed
#print axioms CanonicalResidual.GridBarrier.balanced_grid_sat
