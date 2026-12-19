import LocalWitnessRepair

/-! Residual keys are sets of clauses and sets of signed literals. -/
namespace CanonicalResidual

open Cslib.Logic.PL Finset

abbrev Row := Finset (Literal Nat)
abbrev Key := Finset Row

def Tautological (c : Row) : Prop :=
  ∃ l ∈ c, (l.1, !l.2) ∈ c

instance (c : Row) : Decidable (Tautological c) := by
  unfold Tautological
  infer_instance

def encode (f : CNF Nat) : Key :=
  (f.toFinset.image List.toFinset).filter fun c => ¬ Tautological c

def Holds (a : Nat → Bool) (f : Key) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2

def Sat (f : Key) : Prop := ∃ a : Nat → Bool, Holds a f

theorem tautology_hit (a : Nat → Bool) {c : Row} (taut : Tautological c) :
    ∃ l ∈ c, a l.1 = l.2 := by
  obtain ⟨⟨v, s⟩, left, right⟩ := taut
  cases hs : a v <;> cases s
  · exact ⟨(v, false), left, hs⟩
  · exact ⟨(v, false), right, hs⟩
  · exact ⟨(v, true), right, hs⟩
  · exact ⟨(v, true), left, hs⟩

theorem holds_encode (f : CNF Nat) (a : Nat → Bool) : Holds a (encode f) ↔ f.eval a = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    apply (Clause.eval_eq_true_iff a c).mpr
    have packed : c.toFinset ∈ f.toFinset.image List.toFinset :=
      Finset.mem_image.mpr ⟨c, List.mem_toFinset.mpr hc, rfl⟩
    obtain ⟨l, hl, phase⟩ : ∃ l ∈ c.toFinset, a l.1 = l.2 := by
      by_cases taut : Tautological c.toFinset
      · exact tautology_hit a taut
      · exact h _ (Finset.mem_filter.mpr ⟨packed, taut⟩)
    exact ⟨l, List.mem_toFinset.mp hl, phase⟩
  · intro h c hc
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
    obtain ⟨l, hl, phase⟩ :=
      (Clause.eval_eq_true_iff a r).mp (h r (List.mem_toFinset.mp hr))
    exact ⟨l, List.mem_toFinset.mpr hl, phase⟩

theorem sat_encode (f : CNF Nat) : Sat (encode f) ↔ f.Satisfiable :=
  exists_congr (holds_encode f)

def vars (f : Key) : Finset Nat := f.biUnion fun c => c.image Prod.fst

theorem mem_vars {f : Key} {v : Nat} :
    v ∈ vars f ↔ ∃ c ∈ f, ∃ s : Bool, (v, s) ∈ c := by
  simp only [vars, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, ⟨w, s⟩, hw, rfl⟩
    exact ⟨c, hc, s, hw⟩
  · rintro ⟨c, hc, s, hl⟩
    exact ⟨c, hc, (v,s), hl, rfl⟩

def restrict (f : Key) (v : Nat) (b : Bool) : Key :=
  (f.filter fun c => (v, b) ∉ c).image fun c => c.filter fun l => l.1 ≠ v

theorem mem_restrict {f : Key} {v : Nat} {b : Bool} {d : Row} :
    d ∈ restrict f v b ↔ ∃ c ∈ f, (v, b) ∉ c ∧ c.filter (fun l => l.1 ≠ v) = d := by
  simp [restrict, and_assoc]

theorem restrict_union (f g : Key) (v : Nat) (b : Bool) :
    restrict (f ∪ g) v b = restrict f v b ∪ restrict g v b := by
  ext d
  simp only [Finset.mem_union, mem_restrict]
  constructor
  · rintro ⟨c, h | h, none, eq⟩
    · exact Or.inl ⟨c, h, none, eq⟩
    · exact Or.inr ⟨c, h, none, eq⟩
  · rintro (⟨c, h, none, eq⟩ | ⟨c, h, none, eq⟩)
    · exact ⟨c, Or.inl h, none, eq⟩
    · exact ⟨c, Or.inr h, none, eq⟩

theorem restrict_absent (f : Key) (v : Nat) (b : Bool) (away : v ∉ vars f) :
    restrict f v b = f := by
  have noName (c : Row) (hc : c ∈ f) (l : Literal Nat) (hl : l ∈ c) : l.1 ≠ v := by
    rintro eq
    obtain ⟨w, s⟩ := l
    change w = v at eq
    subst w
    exact away (mem_vars.mpr ⟨c, hc, s, hl⟩)
  have keeps (c : Row) (hc : c ∈ f) : c.filter (fun l => l.1 ≠ v) = c :=
    Finset.filter_true_of_mem (noName c hc)
  ext d
  rw [mem_restrict]
  constructor
  · rintro ⟨c, hc, _, same⟩
    rw [keeps c hc] at same
    exact same ▸ hc
  · intro hd
    exact ⟨d, hd, fun h => noName d hd (v,b) h rfl, keeps d hd⟩

theorem holds_restrict (a : Nat → Bool) (f : Key) (v : Nat) (b : Bool) :
    Holds a (restrict f v b) ↔ Holds (LocalWitnessRepair.overwrite a v b) f := by
  constructor
  · intro h c hc
    by_cases hit : (v,b) ∈ c
    · exact ⟨(v,b), hit, by simp [LocalWitnessRepair.overwrite]⟩
    · obtain ⟨l, hmem, val⟩ := h _ (mem_restrict.mpr ⟨c, hc, hit, rfl⟩)
      obtain ⟨hl, other⟩ := Finset.mem_filter.mp hmem
      exact ⟨l, hl, by simpa [LocalWitnessRepair.overwrite, other] using val⟩
  · intro h d hd
    obtain ⟨c, hc, missing, rfl⟩ := mem_restrict.mp hd
    obtain ⟨l, hl, val⟩ := h c hc
    have other : l.1 ≠ v := by
      intro eq
      have sign : b = l.2 := by simpa [LocalWitnessRepair.overwrite, eq] using val
      have same : l = (v,b) := Prod.ext eq sign.symm
      exact missing (same ▸ hl)
    exact ⟨l, Finset.mem_filter.mpr ⟨hl, other⟩, by simpa [LocalWitnessRepair.overwrite, other] using val⟩

private theorem overwrite_same (a : Nat → Bool) (v : Nat) (b : Bool) (same : a v = b) :
    LocalWitnessRepair.overwrite a v b = a := by
  funext w
  by_cases eq : w = v <;> simp [LocalWitnessRepair.overwrite, eq, same]

theorem sat_restrict_iff (f : Key) (v : Nat) (b : Bool) :
    Sat (restrict f v b) ↔ ∃ a : Nat → Bool, a v = b ∧ Holds a f := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨LocalWitnessRepair.overwrite a v b, by simp [LocalWitnessRepair.overwrite],
      (holds_restrict a f v b).mp h⟩
  · rintro ⟨a, hv, model⟩
    exact ⟨a, (holds_restrict a f v b).mpr ((overwrite_same a v b hv).symm ▸ model)⟩

def restrictPath (f : Key) (path : List (Literal Nat)) : Key :=
  path.foldl (fun k l => restrict k l.1 l.2) f

def restore (a : Nat → Bool) (path : List (Literal Nat)) : Nat → Bool :=
  path.foldr (fun l values => LocalWitnessRepair.overwrite values l.1 l.2) a

theorem holds_restrictPath (f : Key) (path : List (Literal Nat)) (a : Nat → Bool) :
    Holds a (restrictPath f path) ↔ Holds (restore a path) f := by
  induction path generalizing f with
  | nil => rfl
  | cons l rest ih =>
    change Holds a (restrictPath (restrict f l.1 l.2) rest) ↔ Holds _ f
    rw [ih, holds_restrict]
    rfl

theorem common_residual_lifts {f : Key} {left right : List (Literal Nat)}
    (same : restrictPath f left = restrictPath f right) {a : Nat → Bool}
    (model : Holds a (restrictPath f left)) : Holds (restore a left) f ∧ Holds (restore a right) f :=
  ⟨(holds_restrictPath f left a).mp model, (holds_restrictPath f right a).mp (same ▸ model)⟩

theorem sat_split (f : Key) (v : Nat) :
    Sat f ↔ Sat (restrict f v false) ∨ Sat (restrict f v true) := by
  constructor
  · rintro ⟨a, model⟩
    cases hv : a v
    · exact Or.inl ((sat_restrict_iff f v false).mpr ⟨a, hv, model⟩)
    · exact Or.inr ((sat_restrict_iff f v true).mpr ⟨a, hv, model⟩)
  · rintro (left | right)
    · obtain ⟨a, _, h⟩ := (sat_restrict_iff _ _ _).mp left
      exact ⟨a, h⟩
    · obtain ⟨a, _, h⟩ := (sat_restrict_iff _ _ _).mp right
      exact ⟨a, h⟩

theorem sat_unit (f : Key) {v : Nat} {b : Bool} (unit : ({(v,b)} : Row) ∈ f) :
    Sat (restrict f v b) ↔ Sat f := by
  rw [sat_restrict_iff, Sat]
  constructor
  · rintro ⟨a, _, h⟩
    exact ⟨a, h⟩
  · rintro ⟨a, h⟩
    obtain ⟨l, hl, phase⟩ := h _ unit
    obtain rfl := Finset.mem_singleton.mp hl
    exact ⟨a, phase, h⟩

theorem vars_restrict_subset (f : Key) (v : Nat) (b : Bool) :
    vars (restrict f v b) ⊆ (vars f).erase v := by
  intro w hw
  obtain ⟨r, hr, s, hl⟩ := mem_vars.mp hw
  obtain ⟨c, hc, _, rfl⟩ := mem_restrict.mp hr
  obtain ⟨member, other⟩ := Finset.mem_filter.mp hl
  exact Finset.mem_erase.mpr ⟨other, mem_vars.mpr ⟨c, hc, s, member⟩⟩

theorem vars_restrict_lt (f : Key) {v : Nat} (used : v ∈ vars f) (b : Bool) :
    (vars (restrict f v b)).card < (vars f).card := by
  have erased := Finset.card_erase_lt_of_mem used
  exact (Finset.card_le_card (vars_restrict_subset f v b)).trans_lt erased

def Covers (keep drop : Key) : Prop :=
  ∀ c ∈ keep, ∃ d ∈ drop, d ⊆ c

instance (keep drop : Key) : Decidable (Covers keep drop) := by
  unfold Covers
  infer_instance

theorem covers_holds {keep drop : Key} {a : Nat → Bool}
    (cover : Covers keep drop) (model : Holds a drop) : Holds a keep := by
  intro c hc
  obtain ⟨d, hd, included⟩ := cover c hc
  obtain ⟨l, hl, yes⟩ := model d hd
  exact ⟨l, included hl, yes⟩

theorem covers_overwrite {f : Key} {v : Nat} {b : Bool}
    (cover : Covers (restrict f v b) (restrict f v (!b))) {a : Nat → Bool}
    (model : Holds a f) : Holds (LocalWitnessRepair.overwrite a v b) f := by
  by_cases aChosen : a v = b
  · exact (overwrite_same a v b aChosen).symm ▸ model
  · have other : a v = !b := by cases h : a v <;> cases b <;> simp_all
    have fromOther := (holds_restrict a f v (!b)).mpr ((overwrite_same a v (!b) other).symm ▸ model)
    exact (holds_restrict a f v b).mp (covers_holds cover fromOther)

end CanonicalResidual

#print axioms CanonicalResidual.sat_encode
#print axioms CanonicalResidual.holds_restrict
#print axioms CanonicalResidual.common_residual_lifts
#print axioms CanonicalResidual.covers_overwrite
