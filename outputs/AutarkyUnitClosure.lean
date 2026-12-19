import AutarkySaturatedProjection
import AutarkyHubCore
import PropagationRepair

/-! The fixed states of saturated probing are unit-propagation domains. -/
namespace AutarkyConflictSearch

open AutarkyWidth Cslib.Logic.PL Finset

abbrev sourceRail (l : Literal Nat) : Nat := rail (original l.1, l.2)
abbrev mateRail (l : Literal Nat) : Nat := rail (complement l.1, !l.2)
abbrev opposite (l : Literal Nat) : Literal Nat := PropagationRepair.opposite l

@[simp] theorem opposite_opposite (l : Literal Nat) : opposite (opposite l) = l := by
  rcases l with ⟨v, s⟩
  cases s <;> rfl

theorem rail_injective : Function.Injective rail := by
  rintro ⟨v, s⟩ ⟨w, t⟩ h
  cases s <;> cases t <;> simp [rail, original, complement] at h ⊢ <;> omega

theorem sourceRail_injective : Function.Injective sourceRail := by
  rintro ⟨v, s⟩ ⟨w, t⟩ same
  obtain ⟨h, rfl⟩ := Prod.mk.inj (rail_injective same)
  congr 1
  unfold original at h
  omega

theorem mateRail_injective : Function.Injective mateRail := by
  rintro ⟨v, s⟩ ⟨w, t⟩ same
  obtain ⟨h, eq⟩ := Prod.mk.inj (rail_injective same)
  have names : v = w := by unfold complement at h; omega
  subst w
  cases s <;> cases t <;> simp_all

theorem rails_source_mate_ne (l r : Literal Nat) : sourceRail l ≠ mateRail r := by
  intro eq
  have names := (Prod.mk.inj (rail_injective eq)).1
  unfold original complement at names
  omega

theorem center_source_ne (v : Nat) (s : Bool) (l : Literal Nat) (center : v ≤ 1) :
    rail (v, s) ≠ sourceRail l := by
  intro eq
  have names := (Prod.mk.inj (rail_injective eq)).1
  unfold original at names
  omega

theorem center_mate_ne (v : Nat) (s : Bool) (l : Literal Nat) (center : v ≤ 1) :
    rail (v, s) ≠ mateRail l := by
  intro eq
  have names := (Prod.mk.inj (rail_injective eq)).1
  unfold complement at names
  omega

def CenterAvailable (marks : Finset Nat) : Prop :=
  ∃ s : Bool, rail (0, s) ∈ marks ∧ rail (1, !s) ∈ marks

def SourceAvailable (f : CNF Nat) (marks : Finset Nat) : Prop :=
  ∀ v ∈ f.vars, ∃ s : Bool, sourceRail (v, s) ∈ marks ∧ mateRail (v, s) ∈ marks

def CenterPaired (marks : Finset Nat) : Prop :=
  ∀ s : Bool, rail (0, s) ∈ marks ↔ rail (1, !s) ∈ marks

def SourcePaired (f : CNF Nat) (marks : Finset Nat) : Prop :=
  ∀ v ∈ f.vars, ∀ s : Bool, sourceRail (v, s) ∈ marks ↔ mateRail (v, s) ∈ marks

def UnitClosed (f : CNF Nat) (marks : Finset Nat) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, (∀ w ∈ c, w ≠ l → sourceRail w ∉ marks) →
    sourceRail (opposite l) ∉ marks

theorem unitClosed_of_probeFixed (f : CNF Nat) {marks : Finset Nat}
    (fixed : (probeRound (saturate f) marks).1 = marks) : UnitClosed f marks := by
  intro c hc l hl alone
  obtain ⟨v, s⟩ := l
  change rail (original v, !s) ∉ marks
  have row := saturate_input_row f hc
  have touch : (original v, !(!s)) ∈ c.relabel original := by
    rw [Bool.not_not]
    change (original v, s) ∈ c.map (Prod.map original id)
    exact List.mem_map.mpr ⟨(v, s), hl, rfl⟩
  apply fixed_missing_row fixed row (!s) touch
  intro w member present
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp member
  change sourceRail u ∈ marks.erase (rail (original v, !(!s))) at present
  by_cases same : u = (v, s)
  · exact (Finset.mem_erase.mp present).1 (by simp [same])
  · exact alone u hu same (Finset.mem_erase.mp present).2

theorem centerAvailable_of_probeFixed (f : CNF Nat) {marks : Finset Nat}
    (fixed : (probeRound (saturate f) marks).1 = marks)
    (within : marks ⊆ allMarks (saturate f)) (nonempty : marks.Nonempty) : CenterAvailable marks := by
  by_contra missing
  apply (Finset.not_nonempty_iff_eq_empty.mpr
    (saturated_fixed_missing_center_empty f fixed within _)) nonempty
  intro s yes
  exact missing ⟨s, yes, (saturated_center_membership f fixed s).mp yes⟩

theorem sourceAvailable_of_probeFixed (f : CNF Nat) {marks : Finset Nat}
    (fixed : (probeRound (saturate f) marks).1 = marks)
    (within : marks ⊆ allMarks (saturate f)) (nonempty : marks.Nonempty) :
    SourceAvailable f marks := by
  intro v hv
  by_contra missing
  apply (Finset.not_nonempty_iff_eq_empty.mpr (saturated_fixed_missing_pair_empty f fixed within hv _)) nonempty
  intro s yes
  exact missing ⟨s, yes, (saturated_pair_membership f fixed hv s).mp yes⟩

theorem saturated_hits (f : CNF Nat) (marks : Finset Nat)
    (center : CenterAvailable marks) (source : SourceAvailable f marks)
    (hit : ∀ c ∈ f, ∃ l ∈ c, sourceRail l ∈ marks) :
    ∀ d ∈ saturate f, ∃ l ∈ d, rail l ∈ marks := by
  obtain ⟨t, ct, mt⟩ := center
  intro d hd
  rcases saturate_row_cases f hd with ⟨c, hc, rfl⟩ | ⟨s, rfl⟩ | ⟨v, hv, s, rfl | rfl | rfl⟩
  · obtain ⟨l, hl, h⟩ := hit c hc
    exact ⟨(original l.1, l.2), List.mem_map.mpr ⟨l, hl, rfl⟩, h⟩
  · cases s <;> cases t
    · exact ⟨(0, false), by simp, ct⟩
    · exact ⟨(1, false), by simp, mt⟩
    · exact ⟨(1, true), by simp, mt⟩
    · exact ⟨(0, true), by simp, ct⟩
  · obtain ⟨b, h, m⟩ := source v hv
    cases s <;> cases b
    · exact ⟨(original v, false), by simp, h⟩
    · exact ⟨(complement v, false), by simp, m⟩
    · exact ⟨(complement v, true), by simp, m⟩
    · exact ⟨(original v, true), by simp, h⟩
  · cases t
    · exact ⟨(1, true), by simp, mt⟩
    · exact ⟨(0, true), by simp, ct⟩
  · obtain ⟨b, h, m⟩ := source v hv
    cases b
    · exact ⟨(complement v, true), by simp, m⟩
    · exact ⟨(original v, true), by simp, h⟩

private theorem source_hits (f : CNF Nat) {marks : Finset Nat}
    (nonempty : ∀ c ∈ f, c ≠ []) (available : SourceAvailable f marks) (closed : UnitClosed f marks) :
    ∀ c ∈ f, ∃ l ∈ c, sourceRail l ∈ marks := by
  intro c hc
  by_contra misses
  obtain ⟨l, hl⟩ : ∃ l, l ∈ c := List.exists_mem_of_ne_nil _ (nonempty c hc)
  have lAbsent : sourceRail l ∉ marks := fun yes => misses ⟨l, hl, yes⟩
  have opAbsent := closed c hc l hl (fun w hw _ yes => misses ⟨w, hw, yes⟩)
  have used : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨c, hc, l.2, by simpa using hl⟩
  obtain ⟨s, hits, _⟩ := available l.1 used
  rcases l with ⟨v, b⟩
  cases s <;> cases b
  · exact lAbsent hits
  · exact opAbsent hits
  · exact opAbsent hits
  · exact lAbsent hits

private theorem paired_after_erase {marks : Finset Nat} {x y v : Nat} {s : Bool}
    (different : x ≠ y) (ties : ∀ b : Bool, rail (x, b) ∈ marks ↔ rail (y, !b) ∈ marks)
    (available : ∃ b : Bool, rail (x, b) ∈ marks ∧ rail (y, !b) ∈ marks)
    (chosen : rail (v, s) ∈ marks) :
    ∃ b : Bool, rail (x, b) ∈ marks.erase (rail (v, !s)) ∧
      rail (y, !b) ∈ marks.erase (rail (v, !s)) := by
  by_cases left : x = v
  · subst v
    refine ⟨s, Finset.mem_erase.mpr ⟨?_, chosen⟩,
      Finset.mem_erase.mpr ⟨?_, (ties s).mp chosen⟩⟩
    · intro eq
      have bad := (Prod.mk.inj (rail_injective eq)).2
      cases s <;> simp at bad
    · intro eq
      exact different (Prod.mk.inj (rail_injective eq)).1.symm
  · by_cases right : y = v
    · subst v
      have mate : rail (y, !(!s)) ∈ marks := by simpa using chosen
      refine ⟨!s, Finset.mem_erase.mpr ⟨?_, (ties (!s)).mpr mate⟩,
        Finset.mem_erase.mpr ⟨?_, mate⟩⟩
      · intro eq
        exact different (Prod.mk.inj (rail_injective eq)).1
      · intro eq
        have bad := (Prod.mk.inj (rail_injective eq)).2
        cases s <;> simp at bad
    · obtain ⟨b, a, m⟩ := available
      exact ⟨b, Finset.mem_erase.mpr ⟨fun eq => left (Prod.mk.inj (rail_injective eq)).1, a⟩,
        Finset.mem_erase.mpr ⟨fun eq => right (Prod.mk.inj (rail_injective eq)).1, m⟩⟩

theorem probeFixed_of_unitClosed (f : CNF Nat) {marks : Finset Nat}
    (nonempty : ∀ c ∈ f, c ≠ [])
    (centerPaired : CenterPaired marks) (sourcePaired : SourcePaired f marks)
    (center : CenterAvailable marks) (available : SourceAvailable f marks)
    (unit : UnitClosed f marks) : (probeRound (saturate f) marks).1 = marks := by
  let g := saturate f
  have hits := source_hits f nonempty available unit
  apply fixed_of_supported g marks (close_of_each_row_hit g marks (saturated_hits f marks center available hits))
  intro v conflict s
  have live := (mem_conflicts.mp conflict).2
  have chosen : rail (v, s) ∈ marks := by
    cases s
    · exact live.2
    · exact live.1
  let rest := marks.erase (rail (v, !s))
  have centerStill : CenterAvailable rest :=
    paired_after_erase (by decide : (0 : Nat) ≠ 1) centerPaired center chosen
  have sourceStill : SourceAvailable f rest := by
    intro w used
    apply paired_after_erase (x := original w) (y := complement w) (by unfold original complement; omega)
      (sourcePaired w used) (available w used) chosen
  have remaining (c : Clause Nat) (hc : c ∈ f) : ∃ l ∈ c, sourceRail l ∈ rest := by
    by_contra barred
    obtain ⟨l, hl, h⟩ := hits c hc
    have eq : sourceRail l = rail (v, !s) := by
      by_contra different
      exact barred ⟨l, hl, Finset.mem_erase.mpr ⟨different, h⟩⟩
    have sole (w : Literal Nat) (hw : w ∈ c) (other : w ≠ l) : sourceRail w ∉ marks := by
      intro yes
      apply barred
      exact ⟨w, hw, Finset.mem_erase.mpr
        ⟨fun same => other (sourceRail_injective (same.trans eq.symm)), yes⟩⟩
    have same := rail_injective eq
    have opposed : sourceRail (opposite l) = rail (v, s) := by
      obtain ⟨name, sign⟩ := Prod.mk.inj same
      change rail (original l.1, !l.2) = rail (v, s)
      rw [name, sign, Bool.not_not]
    exact unit c hc l hl sole (opposed.symm ▸ chosen)
  have fixed := close_of_each_row_hit g rest (saturated_hits f rest centerStill sourceStill remaining)
  rw [fixed]
  refine Finset.mem_erase.mpr ⟨?_, chosen⟩
  intro eq
  have bad := (Prod.mk.inj (rail_injective eq)).2
  cases s <;> simp at bad

theorem saturated_probeFixed_iff (f : CNF Nat) {marks : Finset Nat}
    (nonempty : ∀ c ∈ f, c ≠ [])
    (within : marks ⊆ allMarks (saturate f)) (present : marks.Nonempty) :
    (probeRound (saturate f) marks).1 = marks ↔
      CenterPaired marks ∧ SourcePaired f marks ∧ CenterAvailable marks ∧
        SourceAvailable f marks ∧ UnitClosed f marks := by
  constructor
  · intro fixed
    exact ⟨saturated_center_membership f fixed, fun _ hv => saturated_pair_membership f fixed hv,
      centerAvailable_of_probeFixed f fixed within present, sourceAvailable_of_probeFixed f fixed within present,
      unitClosed_of_probeFixed f fixed⟩
  · rintro ⟨pairedCenter, pairedSource, center, source, unit⟩
    exact probeFixed_of_unitClosed f nonempty pairedCenter pairedSource center source unit

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.saturated_probeFixed_iff
