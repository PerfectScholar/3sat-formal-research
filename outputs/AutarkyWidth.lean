import GuardedCoreProjection

/-! Sound restriction by a partial assignment satisfying every clause it touches. -/
namespace AutarkyWidth

open Cslib.Logic.PL Finset

variable {V : Type} [DecidableEq V]

def Autarky (f : CNF V) (assigned : Finset V) (value : V → Bool) : Prop :=
  ∀ c ∈ f, (∃ l ∈ c, l.1 ∈ assigned) →
    ∃ l ∈ c, l.1 ∈ assigned ∧ value l.1 = l.2

def restriction (assigned : Finset V) (value : V → Bool) (v : V) : Option Bool :=
  if v ∈ assigned then some (value v) else none

theorem restrict_sat {f : CNF V} {assigned : Finset V} {value : V → Bool}
    (safe : Autarky f assigned value) :
    (f.restrictBy (restriction assigned value)).Satisfiable ↔ f.Satisfiable := by
  rw [CNF.satisfiable_restrictBy_iff]
  constructor
  · rintro ⟨a, _, model⟩
    exact ⟨a, model⟩
  · rintro ⟨a, model⟩
    let updated : V → Bool := fun v => if v ∈ assigned then value v else a v
    refine ⟨updated, ?_, (CNF.eval_eq_true_iff _ _).mpr ?_⟩
    · intro v b agrees
      by_cases hv : v ∈ assigned
      · simpa [restriction, updated, hv] using agrees
      · simp [restriction, hv] at agrees
    · intro c hc
      apply (Clause.eval_eq_true_iff _ _).mpr
      by_cases hit : ∃ l ∈ c, l.1 ∈ assigned
      · obtain ⟨lit, hl, present, good⟩ := safe c hc hit
        exact ⟨lit, hl, by simp [updated, present, good]⟩
      · obtain ⟨lit, hl, good⟩ := (Clause.eval_eq_true_iff _ _).mp
          ((CNF.eval_eq_true_iff _ _).mp model c hc)
        have absent : lit.1 ∉ assigned := fun present => hit ⟨lit, hl, present⟩
        exact ⟨lit, hl, by simp [updated, absent, good]⟩

/-- Each opposite occurrence demands a partner from a different pair. -/
theorem width_of_disjoint_pairs {f : CNF V} {assigned : Finset V} {value : V → Bool}
    (safe : Autarky f assigned value) {v : V} (present : v ∈ assigned) {k : Nat}
    (left right : Fin k → V)
    (clauses : ∀ i, [(v, !(value v)), (left i, true), (right i, true)] ∈ f)
    (avoids : ∀ i, left i ≠ v ∧ right i ≠ v)
    (disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint ({left i, right i} : Finset V) {left j, right j}) :
    k + 1 ≤ assigned.card := by
  classical
  have partners (i : Fin k) : ∃ w ∈ assigned.erase v, w ∈ ({left i, right i} : Finset V) := by
    obtain ⟨lit, hl, used, good⟩ := safe _ (clauses i) ⟨(v, !(value v)), by simp, present⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · cases hv : value v <;> simp [hv] at good
    · exact ⟨left i, Finset.mem_erase.mpr ⟨(avoids i).1, used⟩, by simp⟩
    · exact ⟨right i, Finset.mem_erase.mpr ⟨(avoids i).2, used⟩, by simp⟩
  choose partner member inPair using partners
  let select (i : Fin k) : ↑(assigned.erase v) := ⟨partner i, member i⟩
  have unique : Function.Injective select := by
    intro i j equal
    by_contra diff
    have same : partner i = partner j := congrArg Subtype.val equal
    exact Finset.disjoint_left.mp (disjoint diff) (inPair i) (by simpa [same] using inPair j)
  have count := Fintype.card_le_of_injective select unique
  simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem present] at count
  have positive : 0 < assigned.card := Finset.card_pos.mpr ⟨v, present⟩
  omega

def NoSmallAutarky (f : CNF V) (limit : Nat) : Prop :=
  ∀ (assigned : Finset V) (value : V → Bool), assigned ⊆ f.vars.toFinset →
    assigned.Nonempty → Autarky f assigned value → limit < assigned.card

end AutarkyWidth

#print axioms AutarkyWidth.restrict_sat
#print axioms AutarkyWidth.width_of_disjoint_pairs
