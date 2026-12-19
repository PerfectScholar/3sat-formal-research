import CanonicalResidual

/-! Exact existential projection by resolving a pivot in a canonical CNF. -/
namespace CanonicalResidual

open Cslib.Logic.PL Finset

def untouched (f : Key) (v : Nat) : Key :=
  f.filter fun c => (v, true) ∉ c ∧ (v, false) ∉ c

def side (f : Key) (v : Nat) (s : Bool) : Key :=
  (f.filter fun c => (v, s) ∈ c ∧ (v, !s) ∉ c).image fun c =>
    c.filter fun l => l.1 ≠ v

theorem mem_side {f : Key} {v : Nat} {s : Bool} {d : Row} :
    d ∈ side f v s ↔
      ∃ c ∈ f, (v, s) ∈ c ∧ (v, !s) ∉ c ∧ c.filter (fun l => l.1 ≠ v) = d := by
  simp [side, and_assoc]

def resolvents (f : Key) (v : Nat) : Key :=
  (((side f v true).biUnion fun p => (side f v false).image fun q => p ∪ q).filter
    fun r => ¬ Tautological r)

theorem mem_resolvents {f : Key} {v : Nat} {d : Row} :
    d ∈ resolvents f v ↔
      (∃ p ∈ side f v true, ∃ q ∈ side f v false, p ∪ q = d) ∧ ¬ Tautological d := by
  simp [resolvents, Finset.mem_biUnion, Finset.mem_image]

def project (f : Key) (v : Nat) : Key := untouched f v ∪ resolvents f v

private theorem holds_union (a : Nat → Bool) (f g : Key) :
    Holds a (f ∪ g) ↔ Holds a f ∧ Holds a g := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (Finset.mem_union_left _ hc), fun c hc => h c (Finset.mem_union_right _ hc)⟩
  · intro h c hc
    exact (Finset.mem_union.mp hc).elim (h.1 c) (h.2 c)

private theorem avoid_pivot {c : Row} {v : Nat} (no : (v, true) ∉ c ∧ (v, false) ∉ c)
    {l : Literal Nat} (used : l ∈ c) : l.1 ≠ v := by
  rintro eq
  obtain ⟨w, s⟩ := l
  change w = v at eq
  subst w
  cases s
  · exact no.2 used
  · exact no.1 used

private theorem restrict_parts (f : Key) (v : Nat) (s : Bool) :
    restrict f v s = untouched f v ∪ side f v (!s) := by
  ext d
  rw [mem_restrict, Finset.mem_union, mem_side]
  constructor
  · rintro ⟨c, hc, missing, rfl⟩
    by_cases other : (v, !s) ∈ c
    · exact Or.inr ⟨c, hc, other, by simpa using missing, rfl⟩
    · have avoid : (v, true) ∉ c ∧ (v, false) ∉ c := by
        cases s
        · exact ⟨other, missing⟩
        · exact ⟨missing, other⟩
      have eq : c.filter (fun l => l.1 ≠ v) = c :=
        Finset.filter_true_of_mem (fun _ hl => avoid_pivot avoid hl)
      rw [eq]
      exact Or.inl (Finset.mem_filter.mpr ⟨hc, avoid⟩)
  · rintro (unchanged | ⟨c, hc, _, missing, eq⟩)
    · obtain ⟨hc, avoid⟩ := Finset.mem_filter.mp unchanged
      exact ⟨d, hc, fun h => avoid_pivot avoid h rfl,
        Finset.filter_true_of_mem (fun _ hl => avoid_pivot avoid hl)⟩
    · exact ⟨c, hc, by simpa using missing, eq⟩

private theorem holds_resolvents (a : Nat → Bool) (f : Key) (v : Nat) :
    Holds a (resolvents f v) ↔ Holds a (side f v true) ∨ Holds a (side f v false) := by
  classical
  constructor
  · intro h
    by_cases allPos : Holds a (side f v true)
    · exact Or.inl allPos
    · apply Or.inr
      intro q hq
      have missed : ∃ p : Row, ∃ _ : p ∈ side f v true, ¬ ∃ l ∈ p, a l.1 = l.2 := by
        simpa only [Holds, not_forall, not_imp] using allPos
      obtain ⟨p, hp, no⟩ := missed
      have hit : ∃ l ∈ p ∪ q, a l.1 = l.2 := by
        by_cases taut : Tautological (p ∪ q)
        · exact tautology_hit a taut
        · exact h _ (mem_resolvents.mpr ⟨⟨p, hp, q, hq, rfl⟩, taut⟩)
      obtain ⟨l, present, yes⟩ := hit
      exact ⟨l, (Finset.mem_union.mp present).resolve_left (fun old => no ⟨l, old, yes⟩), yes⟩
  · intro choice d hd
    obtain ⟨⟨p, hp, q, hq, rfl⟩, _⟩ := mem_resolvents.mp hd
    rcases choice with h | h
    · obtain ⟨l, inP, yes⟩ := h p hp
      exact ⟨l, Finset.mem_union_left _ inP, yes⟩
    · obtain ⟨l, inQ, yes⟩ := h q hq
      exact ⟨l, Finset.mem_union_right _ inQ, yes⟩

theorem holds_project (a : Nat → Bool) (f : Key) (v : Nat) :
    Holds a (project f v) ↔ ∃ s : Bool, Holds (LocalWitnessRepair.overwrite a v s) f := by
  simp only [← holds_restrict, restrict_parts, holds_union, project, holds_resolvents]
  constructor
  · rintro ⟨untouchedOK, pos | neg⟩
    · exact ⟨false, untouchedOK, pos⟩
    · exact ⟨true, untouchedOK, neg⟩
  · rintro ⟨s, other, yes⟩
    cases s
    · exact ⟨other, Or.inl yes⟩
    · exact ⟨other, Or.inr yes⟩

theorem sat_project (f : Key) (v : Nat) : Sat (project f v) ↔ Sat f := by
  constructor
  · rintro ⟨a, model⟩
    obtain ⟨phase, restored⟩ := (holds_project a f v).mp model
    exact ⟨LocalWitnessRepair.overwrite a v phase, restored⟩
  · rintro ⟨a, model⟩
    have same : LocalWitnessRepair.overwrite a v (a v) = a := by
      funext w
      by_cases eq : w = v <;> simp [LocalWitnessRepair.overwrite, eq]
    exact ⟨a, (holds_project a f v).mpr ⟨a v, same.symm ▸ model⟩⟩

private theorem side_vars {f : Key} {v : Nat} {s : Bool} {l : Literal Nat}
    {r : Row} (row : r ∈ side f v s) (member : l ∈ r) : l.1 ∈ (vars f).erase v := by
  obtain ⟨c, hc, _, _, rfl⟩ := mem_side.mp row
  obtain ⟨inRow, neq⟩ := Finset.mem_filter.mp member
  exact Finset.mem_erase.mpr ⟨neq, mem_vars.mpr ⟨c, hc, l.2, by simpa using inRow⟩⟩

theorem vars_project_subset (f : Key) (v : Nat) : vars (project f v) ⊆ (vars f).erase v := by
  intro w h
  obtain ⟨r, hr, s, present⟩ := mem_vars.mp h
  rcases Finset.mem_union.mp hr with untouchedRow | resolution
  · obtain ⟨inF, no⟩ := Finset.mem_filter.mp untouchedRow
    exact Finset.mem_erase.mpr ⟨avoid_pivot no present, mem_vars.mpr ⟨r, inF, s, present⟩⟩
  · obtain ⟨⟨p, hp, q, hq, rfl⟩, _⟩ := mem_resolvents.mp resolution
    exact (Finset.mem_union.mp present).elim (side_vars hp) (side_vars hq)

theorem resolvents_card_le (f : Key) (v : Nat) :
    (resolvents f v).card ≤ f.card ^ 2 := by
  have cap (s : Bool) : (side f v s).card ≤ f.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have pairs : (((side f v true).biUnion fun p =>
      (side f v false).image fun q => p ∪ q)).card ≤ (side f v true).card * (side f v false).card :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => Finset.card_image_le)
  rw [pow_two]
  exact ((Finset.card_filter_le _ _).trans pairs).trans (Nat.mul_le_mul (cap true) (cap false))

def minimal (f : Key) : Key := f.filter fun r => ¬ ∃ q ∈ f, q ⊂ r

theorem minimal_subset (f : Key) : minimal f ⊆ f := Finset.filter_subset _ _

theorem holds_minimal (a : Nat → Bool) (f : Key) : Holds a (minimal f) ↔ Holds a f := by
  constructor
  · intro h r hr
    let options := f.filter fun q => q ⊆ r
    have chosen : options.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, Finset.Subset.refl r⟩⟩
    obtain ⟨q, hq, least⟩ := Finset.exists_min_image options Finset.card chosen
    obtain ⟨old, sub⟩ := Finset.mem_filter.mp hq
    have kept : q ∈ minimal f := by
      apply Finset.mem_filter.mpr
      refine ⟨old, ?_⟩
      rintro ⟨p, hp, smaller⟩
      exact (not_le_of_gt (Finset.card_lt_card smaller))
        (least p (Finset.mem_filter.mpr ⟨hp, smaller.subset.trans sub⟩))
    obtain ⟨l, inside, yes⟩ := h q kept
    exact ⟨l, sub inside, yes⟩
  · exact fun h r hr => h r (minimal_subset f hr)

def eliminate (f : Key) (v : Nat) : Key := minimal (project f v)

theorem holds_eliminate (a : Nat → Bool) (f : Key) (v : Nat) :
    Holds a (eliminate f v) ↔ ∃ s : Bool, Holds (LocalWitnessRepair.overwrite a v s) f :=
  (holds_minimal a _).trans (holds_project a f v)

theorem sat_eliminate (f : Key) (v : Nat) : Sat (eliminate f v) ↔ Sat f :=
  (exists_congr fun a => holds_minimal a _).trans (sat_project f v)

theorem vars_eliminate_subset (f : Key) (v : Nat) : vars (eliminate f v) ⊆ (vars f).erase v := by
  intro w hw
  obtain ⟨r, hr, s, present⟩ := mem_vars.mp hw
  exact vars_project_subset f v (mem_vars.mpr ⟨r, minimal_subset _ hr, s, present⟩)

theorem vars_eliminate_lt {f : Key} {v : Nat} (used : v ∈ vars f) :
    (vars (eliminate f v)).card < (vars f).card :=
  (Finset.card_le_card (vars_eliminate_subset f v)).trans_lt (Finset.card_erase_lt_of_mem used)

end CanonicalResidual

#print axioms CanonicalResidual.holds_eliminate
#print axioms CanonicalResidual.resolvents_card_le
#print axioms CanonicalResidual.vars_eliminate_lt
