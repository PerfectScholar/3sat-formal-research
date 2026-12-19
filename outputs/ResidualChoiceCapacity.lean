import ResidualSemanticSupportChoiceMatchingLayout

/-! A compatible selection can be adjusted to use all colors of any partial ordinary matching. -/
namespace CanonicalResidual.ChoiceCapacity

structure System (I A C : Type) where
  offers : I → A → Prop
  color : A → C
  conflict : A → A → Prop
  withinColor : ∀ {a b}, conflict a b → color a = color b

def Valid {I A C : Type} (p : System I A C) (pick : I → A) : Prop :=
  (∀ i, p.offers i (pick i)) ∧ ∀ i j, i ≠ j → ¬ p.conflict (pick i) (pick j)

structure Matching {I A C : Type} [DecidableEq C] (p : System I A C) where
  colors : Finset C
  row : {c // c ∈ colors} → I
  option : {c // c ∈ colors} → A
  distinct : Function.Injective row
  offered : ∀ c, p.offers (row c) (option c)
  correct : ∀ c, p.color (option c) = c.1

section Repair

variable {I A C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]
variable (p : System I A C)

def used (pick : I → A) : Finset C := Finset.univ.image (p.color ∘ pick)

omit [DecidableEq I] in
theorem mem_used {pick : I → A} {c : C} : c ∈ used p pick ↔ ∃ i, p.color (pick i) = c := by
  simp [used]

def aligned (m : Matching p) (pick : I → A) : Finset {c // c ∈ m.colors} :=
  Finset.univ.filter (fun c => p.color (pick (m.row c)) = c.val)

omit [Fintype I] [DecidableEq I] in
theorem mem_aligned (m : Matching p) (pick : I → A) (c : {c // c ∈ m.colors}) :
    c ∈ aligned p m pick ↔ p.color (pick (m.row c)) = c.val := by
  simp [aligned]

theorem exchange (m : Matching p) {pick : I → A} (valid : Valid p pick) {c : {c // c ∈ m.colors}}
    (fresh : c.val ∉ used p pick) :
    let next := Function.update pick (m.row c) (m.option c)
    Valid p next ∧ aligned p m pick ⊂ aligned p m next := by
  intro next
  have there : next (m.row c) = m.option c := Function.update_self ..
  have away {i : I} (off : i ≠ m.row c) : next i = pick i := Function.update_of_ne off ..
  have chosen : p.color (next (m.row c)) = c.val := there ▸ m.correct c
  have unlike (i : I) : p.color (pick i) ≠ c.val := fun eq => fresh ((mem_used p).mpr ⟨i,eq⟩)
  constructor
  · refine ⟨fun i => ?_,fun i j separate bad => ?_⟩
    · by_cases eq : i = m.row c
      · rw [eq,there]; exact m.offered c
      · rw [away eq]; exact valid.1 i
    · by_cases left : i = m.row c
      · subst i
        have eq := p.withinColor bad
        rw [chosen,away (Ne.symm separate)] at eq
        exact unlike j eq.symm
      · by_cases right : j = m.row c
        · subst j
          have eq := p.withinColor bad
          rw [chosen,away separate] at eq
          exact unlike i eq
        · rw [away left,away right] at bad
          exact valid.2 i j separate bad
  · apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro d before
      have different : m.row d ≠ m.row c := by
        intro same
        obtain rfl := m.distinct same
        exact unlike _ ((mem_aligned p m pick _).mp before)
      exact (mem_aligned p m next d).mpr ((congrArg p.color (away different)).trans
        ((mem_aligned p m pick d).mp before))
    · intro same
      have after := (mem_aligned p m next c).mpr chosen
      exact unlike _ ((mem_aligned p m pick c).mp (same.symm ▸ after))

/-- A finite decreasing rank bounds the number of row replacements by the size of the matching. -/
theorem retain_matching_colors (m : Matching p) {pick : I → A} (valid : Valid p pick) :
    ∃ result : I → A, Valid p result ∧ m.colors ⊆ used p result := by
  classical
  let target (fuel : Nat) := ∃ w : I → A, Valid p w ∧ m.colors.card - (aligned p m w).card = fuel
  have possible : ∃ fuel, target fuel := ⟨_,pick,valid,rfl⟩
  obtain ⟨w,good,rank⟩ := Nat.find_spec possible
  refine ⟨w,good,?_⟩
  intro c present
  by_contra missing
  let k : {c // c ∈ m.colors} := ⟨c,present⟩
  have step := exchange p m good (c := k) missing
  let next := Function.update w (m.row k) (m.option k)
  have larger := Finset.card_lt_card step.2
  have limited : (aligned p m next).card ≤ m.colors.card := by
    simpa [Fintype.card_coe] using (Finset.card_le_univ (aligned p m next))
  have minimal := Nat.find_min' possible (show target (m.colors.card - (aligned p m next).card) from
    ⟨next,step.1,rfl⟩)
  change (aligned p m w).card < (aligned p m next).card at larger
  omega

noncomputable def ofSelection (pick : I → A) (available : ∀ i, p.offers i (pick i)) : Matching p := by
  classical
  let chooseRow (c : {c // c ∈ used p pick}) : I := Classical.choose ((mem_used p).mp c.property)
  have tag (c : {c // c ∈ used p pick}) : p.color (pick (chooseRow c)) = c.val :=
    Classical.choose_spec ((mem_used p).mp c.property)
  exact ⟨used p pick,chooseRow,pick ∘ chooseRow,fun a b eq => Subtype.ext
    ((tag a).symm.trans ((congrArg (p.color ∘ pick) eq).trans (tag b))),fun c => available _,tag⟩

/-- In a feasible system, the maximum number of colors realized in a valid full selection equals
the maximum number realized in an ordinary partial matching. -/
theorem capacity_exact (existsValid : ∃ w : I → A, Valid p w) (k : Nat) :
    (∃ m : Matching p, k ≤ m.colors.card) ↔ ∃ w : I → A, Valid p w ∧ k ≤ (used p w).card := by
  constructor
  · rintro ⟨m,count⟩
    obtain ⟨w,valid⟩ := existsValid
    obtain ⟨w',valid',retained⟩ := retain_matching_colors p m valid
    exact ⟨w',valid',count.trans (Finset.card_le_card retained)⟩
  · rintro ⟨w,valid,count⟩
    exact ⟨ofSelection p w valid.1,count⟩

end Repair

end CanonicalResidual.ChoiceCapacity
