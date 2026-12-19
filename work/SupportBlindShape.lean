import SupportBlindReduction
import MixedAffineProjection

/-! Clause support identifies the origin of every clause in the reduction. -/
namespace SupportBlindReduction

open Cslib.Logic.PL DistinctSupports DistinctSupportPins Finset

variable {V W : Type} [DecidableEq V] [DecidableEq W] {m : Nat}

theorem support_relabel (fn : V → W) (c : Clause V) :
    support (Clause.relabel fn c) = (support c).image fn := by
  ext w
  simp only [support_mem, mem_image, Clause.relabel, List.mem_map]
  constructor
  · rintro ⟨l, ⟨old, present, rfl⟩, same⟩
    exact ⟨old.1, ⟨old, present, rfl⟩, same⟩
  · rintro ⟨v, ⟨l, present, rfl⟩, same⟩
    exact ⟨_, ⟨l, present, rfl⟩, same⟩

theorem distinct_relabel (fn : V → W) (injective : Function.Injective fn)
    (f : CNF V) (shape : DistinctThree f) : DistinctThree (f.relabel fn) := by
  constructor
  · intro c used
    obtain ⟨old, member, rfl⟩ := List.mem_map.mp used
    obtain ⟨size, vars⟩ := shape.1 old member
    exact ⟨by simpa [Clause.relabel] using size,
      by rw [support_relabel, card_image_of_injective _ injective, vars]⟩
  · intro a ha b hb same
    obtain ⟨oldA, aMember, rfl⟩ := List.mem_map.mp ha
    obtain ⟨oldB, bMember, rfl⟩ := List.mem_map.mp hb
    rw [support_relabel, support_relabel, image_inj injective] at same
    rw [shape.2 oldA aMember oldB bMember same]

private def isCopy (v : Labels m V) : Bool :=
  match v with
  | .inr (.inl _) => true
  | _ => false

private def usedCopies (c : Clause (Labels m V)) : Finset (Labels m V) :=
  (support c).filter fun x => isCopy x

private theorem triple_card {a b c : Labels m V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ({a, b, c} : Finset (Labels m V)).card = 3 := by
  rw [card_insert_of_notMem (by simp [ab, ac]), card_insert_of_notMem (by simp [bc]), card_singleton]

private theorem main_shape (f : CNF V) (i : Fin f.length) :
    (buildMain f i).length = 3 ∧ (support (buildMain f i)).card = 3 := by
  refine ⟨rfl, ?_⟩
  rw [buildMain, support_triple]
  apply triple_card <;> simp [copy]

private theorem main_copies (f : CNF V) (i : Fin f.length) :
    usedCopies (buildMain f i) = support (buildMain f i) := by
  simp [usedCopies, buildMain, support_triple, copy, isCopy]

private theorem main_count (f : CNF V) (i : Fin f.length) :
    (usedCopies (buildMain f i)).card = 3 := by
  rw [main_copies]
  exact (main_shape f i).2

private theorem main_index (f : CNF V) (i j : Fin f.length)
    (same : support (buildMain f i) = support (buildMain f j)) : i = j := by
  have seen : copy i 0 ∈ support (buildMain f j) := by
    rw [← same]
    simp [buildMain, support_triple]
  simpa [buildMain, support_triple, copy] using seen

private theorem wire_shape (i : Fin m) (j : Fin 3) (l : Option (Literal V))
    (c : Clause (Labels m V)) (member : c ∈ linksAt i j l) :
    c.length = 3 ∧ (support c).card = 3 := by
  cases l with
  | none =>
    obtain rfl := List.mem_singleton.mp member
    refine ⟨rfl, ?_⟩
    rw [support_triple]
    apply triple_card <;> simp [copy, pad]
  | some l =>
    simp only [linksAt, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;>
      (refine ⟨rfl, ?_⟩; rw [support_triple]; apply triple_card <;> simp [copy, source, pad])

private theorem wire_copies (i : Fin m) (j : Fin 3) (l : Option (Literal V))
    (c : Clause (Labels m V)) (member : c ∈ linksAt i j l) :
    usedCopies c = {copy i j} := by
  cases l with
  | none =>
    obtain rfl := List.mem_singleton.mp member
    simp [usedCopies, support_triple, filter_insert, filter_singleton, copy, pad, isCopy]
  | some l =>
    simp only [linksAt, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;>
      simp [usedCopies, support_triple, filter_insert, filter_singleton, copy, source, pad, isCopy]

private theorem wire_index {i i' : Fin m} {j j' : Fin 3} {l l' : Option (Literal V)}
    {c d : Clause (Labels m V)} (first : c ∈ linksAt i j l) (second : d ∈ linksAt i' j' l')
    (same : support c = support d) : i = i' ∧ j = j' := by
  have related : usedCopies c = usedCopies d :=
    congrArg (fun p : Finset (Labels m V) => p.filter (fun x => isCopy x)) same
  rw [wire_copies _ _ _ _ first, wire_copies _ _ _ _ second] at related
  simpa [copy] using related

private theorem wire_unique (i : Fin m) (j : Fin 3) (l : Option (Literal V))
    {c d : Clause (Labels m V)} (first : c ∈ linksAt i j l) (second : d ∈ linksAt i j l)
    (same : support c = support d) : c = d := by
  cases l with
  | none => rw [List.mem_singleton.mp first, List.mem_singleton.mp second]
  | some l =>
    simp only [linksAt, List.mem_cons, List.not_mem_nil, or_false] at first second
    rcases first with rfl | rfl <;> rcases second with rfl | rfl
    · rfl
    · have slot : (pad 3 : Labels m V) ∈ support
        [(copy i j, false), (source l.1, true), (pad 3, true)] := by simp [support_triple]
      rw [same] at slot
      simp [support_triple, copy, source, pad] at slot
    · have slot : (pad 4 : Labels m V) ∈ support
        [(copy i j, true), (source l.1, false), (pad 4, true)] := by simp [support_triple]
      rw [same] at slot
      simp [support_triple, copy, source, pad] at slot
    · rfl

omit [DecidableEq V] in
private theorem pad_injective : Function.Injective (pad (m := m) (V := V)) := by
  intro x y same
  simpa [pad] using same

private theorem pin_copies (c : Clause (Labels m V)) (member : c ∈ pins.relabel pad) :
    usedCopies c = ∅ := by
  obtain ⟨old, _, rfl⟩ := List.mem_map.mp member
  unfold usedCopies
  rw [support_relabel]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨inside, check⟩ := mem_filter.mp hv
  obtain ⟨i, _, rfl⟩ := mem_image.mp inside
  simp [pad, isCopy] at check

omit [DecidableEq V] in
private theorem origin (f : CNF V) (c : Clause (Labels f.length V)) (member : c ∈ encoded f) :
    (∃ i, c = buildMain f i) ∨ (∃ i j, c ∈ linksAt i j (slot f i j)) ∨ c ∈ pins.relabel pad := by
  rcases List.mem_append.mp member with fromSource | pin
  · rcases List.mem_append.mp fromSource with fromMain | wire
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp fromMain
      exact Or.inl ⟨i, rfl⟩
    · obtain ⟨i, _, block⟩ := List.mem_flatMap.mp wire
      obtain ⟨j, _, member⟩ := List.mem_flatMap.mp block
      exact Or.inr (Or.inl ⟨i, j, member⟩)
  · exact Or.inr (Or.inr pin)

theorem encoded_distinct (f : CNF V) : DistinctThree (encoded f) := by
  have pinsShape := distinct_relabel (pad (m := f.length) (V := V)) pad_injective pins pins_distinct
  constructor
  · intro c member
    rcases origin f c member with ⟨i, rfl⟩ | ⟨i, j, used⟩ | held
    · exact main_shape f i
    · exact wire_shape i j _ _ used
    · exact pinsShape.1 c held
  · intro c hc d hd same
    have eqCopies : usedCopies c = usedCopies d :=
      congrArg (fun p : Finset (Labels f.length V) => p.filter (fun x => isCopy x)) same
    have count := congrArg Finset.card eqCopies
    rcases origin f c hc with ⟨a, rfl⟩ | ⟨a, i, ha⟩ | pinsA <;>
    rcases origin f d hd with ⟨b, rfl⟩ | ⟨b, j, hb⟩ | pinsB
    · rw [main_index f a b same]
    · simp [main_count, wire_copies _ _ _ _ hb] at count
    · simp [main_count, pin_copies _ pinsB] at count
    · simp [main_count, wire_copies _ _ _ _ ha] at count
    · obtain ⟨rfl, rfl⟩ := wire_index ha hb same
      exact wire_unique _ _ _ ha hb same
    · simp [wire_copies _ _ _ _ ha, pin_copies _ pinsB] at count
    · simp [pin_copies _ pinsA, main_count] at count
    · simp [pin_copies _ pinsA, wire_copies _ _ _ _ hb] at count
    · exact pinsShape.2 c pinsA d pinsB same

theorem affine_stage_retains_all {n : Nat} (f : CNF (Fin n)) (shape : DistinctThree f) :
    MixedAffineProjection.detach f = ⟨[], f⟩ := by
  simp [MixedAffineProjection.detach, MixedAffineProjection.recovered,
    MixedAffineProjection.covered, detects_false f shape]

end SupportBlindReduction

#print axioms SupportBlindReduction.encoded_distinct
#print axioms SupportBlindReduction.affine_stage_retains_all
