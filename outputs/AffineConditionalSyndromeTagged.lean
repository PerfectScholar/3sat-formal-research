import AffineConditionalSyndromeClosure

/-! Disjoint coordinate tags turn independent word choices into independently selected local values. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.Occurrence

open Cslib Cslib.BitString

def paint {α β σ : Type} [DecidableEq α] (layout : List σ) (key : σ → α)
    (read : σ → β → Bool) (tag : α) (value : β) : Bits :=
  layout.map fun r => if key r = tag then read r value else false

def paintBlocks {α β σ : Type} [DecidableEq α] (layout : List σ) (key : σ → α)
    (read : σ → β → Bool) (sources : List (α × List β)) : Blocks :=
  sources.map fun s => s.2.map (paint layout key read s.1)

private theorem paint_read {α β σ : Type} [DecidableEq α] (layout : List σ)
    (key : σ → α) (read : σ → β → Bool) (k : α) (v : β) (i : Fin layout.length) :
    ofList layout.length (paint layout key read k v) i =
      if key layout[i.val] = k then read layout[i.val] v else false := by
  unfold paint
  have inside : i.val < (layout.map (fun r => if key r = k then read r v else false)).length := by
    simpa only [List.length_map] using i.isLt
  rw [ofList, List.getD_eq_getElem _ _ inside, List.getElem_map]

theorem tagged_choices {α β σ : Type} [DecidableEq α] [Inhabited β]
    (layout : List σ) (key : σ → α) (read : σ → β → Bool) (sources : List (α × List β))
    (unique : (sources.map Prod.fst).Nodup) (z : Word layout.length) :
    z ∈ choices layout.length (paintBlocks layout key read sources) ↔
      ∃ pick : α → β, (∀ s ∈ sources, pick s.1 ∈ s.2) ∧
        ∀ i : Fin layout.length,
          z i = if key layout[i.val] ∈ sources.map Prod.fst then read layout[i.val] (pick (key layout[i.val]))
            else false := by
  induction sources generalizing z with
  | nil =>
    change z = 0 ↔ ∃ pick : α → β, (∀ s ∈ ([] : List (α × List β)), pick s.1 ∈ s.2) ∧
      ∀ i : Fin layout.length, z i = if key layout[i.val] ∈ ([] : List α)
        then read layout[i.val] (pick (key layout[i.val])) else false
    simp only [List.not_mem_nil, false_implies, implies_true, true_and, ite_false]
    exact ⟨fun h => ⟨fun _ => default, fun i => congrFun h i⟩, fun ⟨_, h⟩ => funext h⟩
  | cons s sources ih =>
    have uniqueParts := List.nodup_cons.mp unique
    have excluded (r : α × List β) (hr : r ∈ sources) : r.1 ≠ s.1 :=
      fun eq => uniqueParts.1 (eq ▸ List.mem_map_of_mem hr)
    have tailTag {k : α} (different : k ≠ s.1) :
        k ∈ (s :: sources).map Prod.fst ↔ k ∈ sources.map Prod.fst := by
      change k ∈ s.1 :: sources.map Prod.fst ↔ _
      rw [List.mem_cons, or_iff_right different]
    constructor
    · intro used
      change (∃ v ∈ s.2.map (paint layout key read s.1),
        ∃ w ∈ choices layout.length (paintBlocks layout key read sources),
          ofList layout.length v + w = z) at used
      obtain ⟨_, hv, w, hw, rfl⟩ := used
      obtain ⟨v, opted, rfl⟩ := List.mem_map.mp hv
      obtain ⟨pick, hpick, coord⟩ := (ih uniqueParts.2 w).mp hw
      refine ⟨Function.update pick s.1 v, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · simpa only [Function.update_self] using opted
        · rw [Function.update_of_ne (excluded r hr)]
          exact hpick r hr
      · intro i
        change ofList layout.length (paint layout key read s.1 v) i + w i = _
        rw [paint_read, coord i]
        by_cases tag : key layout[i.val] = s.1
        · simp [tag, uniqueParts.1, ← Bool.zero_eq_false]
        · rw [if_congr (tailTag tag) rfl rfl]
          simp [tag, ← Bool.zero_eq_false]
    · rintro ⟨pick, hpick, coord⟩
      let w : Word layout.length := fun i => if key layout[i.val] ∈ sources.map Prod.fst
        then read layout[i.val] (pick (key layout[i.val])) else false
      have hw : w ∈ choices layout.length (paintBlocks layout key read sources) :=
        (ih uniqueParts.2 w).mpr ⟨pick, fun r hr => hpick r (List.mem_cons_of_mem _ hr), fun _ => rfl⟩
      change ∃ v ∈ s.2.map (paint layout key read s.1),
        ∃ w ∈ choices layout.length (paintBlocks layout key read sources), ofList layout.length v + w = z
      refine ⟨_, List.mem_map_of_mem (hpick s List.mem_cons_self), w, hw, ?_⟩
      funext i
      change ofList layout.length (paint layout key read s.1 (pick s.1)) i + w i = z i
      rw [paint_read, coord i]
      by_cases tag : key layout[i.val] = s.1
      · simp [w, tag, uniqueParts.1, ← Bool.zero_eq_false]
      · rw [if_congr (tailTag tag) rfl rfl]
        simp [w, tag, ← Bool.zero_eq_false]

theorem choices_append {m : Nat} (xs ys : Blocks) (z : Word m) :
    z ∈ choices m (xs ++ ys) ↔ ∃ x ∈ choices m xs, ∃ y ∈ choices m ys, x + y = z := by
  induction xs generalizing z with
  | nil =>
    change z ∈ choices m ys ↔ ∃ x, x = 0 ∧ ∃ y ∈ choices m ys, x + y = z
    simp
  | cons v xs ih =>
    change (∃ b ∈ v, ∃ t ∈ choices m (xs ++ ys), ofList m b + t = z) ↔
      ∃ x ∈ choices m (v :: xs), ∃ y ∈ choices m ys, x + y = z
    constructor
    · rintro ⟨b, hb, t, ht, rfl⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := (ih t).mp ht
      exact ⟨_, ⟨b, hb, x, hx, rfl⟩, y, hy, add_assoc ..⟩
    · rintro ⟨_, ⟨b, hb, x, hx, rfl⟩, y, hy, rfl⟩
      exact ⟨b, hb, x + y, (ih (x + y)).mpr ⟨x, hx, y, hy, rfl⟩, (add_assoc ..).symm⟩

theorem neutral_pairs {m : Nat} (xs : Blocks) (zero : Bits) (hz : ofList m zero = 0) :
    choices m (DensePair.unpack (xs.map (fun b => (b, [zero])))) = choices m xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    ext z
    change (∃ x ∈ b, ∃ y ∈ choices m ([zero] :: DensePair.unpack (bs.map fun r => (r,[zero]))),
      ofList m x + y = z) ↔ ∃ x ∈ b, ∃ y ∈ choices m bs, ofList m x + y = z
    have drop : choices m ([zero] :: DensePair.unpack (bs.map fun r => (r,[zero]))) =
        choices m (DensePair.unpack (bs.map fun r => (r,[zero]))) := by
      ext w
      change (∃ x ∈ [zero], ∃ y ∈ choices m (DensePair.unpack (bs.map fun r => (r,[zero]))),
        ofList m x + y = w) ↔ _
      simp only [List.mem_singleton, exists_eq_left, hz, zero_add, exists_eq_right]
    rw [drop, ih]

end BooleanWitnessAlgebra.Conditional.Syndrome.Occurrence
