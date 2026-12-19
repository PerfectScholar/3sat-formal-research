import AutarkyComponentLower

/-! Consequences of the four contradictory rows at a pair of hubs. -/
namespace AutarkyConflictSearch

open AutarkyWidth Cslib.Logic.PL Finset

structure HubCore (f : CNF Nat) (left right : Nat) : Prop where
  different : left ≠ right
  rows : ∀ s t : Bool, [(left, s), (right, t)] ∈ f
  bridges : ∀ {v}, v ∈ f.vars → v ≠ left → v ≠ right → ∀ s : Bool,
    [(v, s), (left, true), (right, true)] ∈ f

theorem close_of_each_row_hit (f : CNF Nat) (allowed : Finset Nat)
    (hits : ∀ c ∈ f, ∃ l ∈ c, rail l ∈ allowed) : close f allowed = allowed :=
  Finset.Subset.antisymm (close_subset f allowed)
    (close_greatest ((relaxed_safe_iff f allowed).mpr (fun c hc _ _ _ _ => hits c hc)) (Finset.Subset.refl _))

namespace HubCore

variable {f : CNF Nat} {left right : Nat}

theorem probes_keep_hubs (core : HubCore f left right) (allowed : Finset Nat)
    (stable : (probeRound f allowed).1 = allowed) (within : allowed ⊆ allMarks f)
    (used : allowed.Nonempty) :
    (∀ s : Bool, rail (left, s) ∈ allowed) ∧ (∀ s : Bool, rail (right, s) ∈ allowed) := by
  have withoutRight {s : Bool} (missing : rail (left, s) ∉ allowed) (t : Bool) : rail (right, t) ∉ allowed := by
    apply fixed_missing_row stable (core.rows s (!t)) t (by simp)
    intro w hw member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact missing (Finset.mem_erase.mp member).2
    · exact (Finset.mem_erase.mp member).1 rfl
  have withoutLeft {t : Bool} (missing : rail (right, t) ∉ allowed) (s : Bool) : rail (left, s) ∉ allowed := by
    apply fixed_missing_row stable (core.rows (!s) t) s (by simp)
    intro w hw member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact (Finset.mem_erase.mp member).1 rfl
    · exact missing (Finset.mem_erase.mp member).2
  have keepLeft (s : Bool) : rail (left, s) ∈ allowed := by
    by_contra missing
    have noRight := withoutRight missing
    have noLeft := withoutLeft (noRight true)
    obtain ⟨a, ha⟩ := used
    obtain ⟨v, occurs, t, rfl⟩ := mem_allMarks.mp (within ha)
    by_cases l : v = left
    · subst v
      exact noLeft t ha
    by_cases r : v = right
    · subst v
      exact noRight t ha
    have absent : rail (v, t) ∉ allowed := by
      apply fixed_missing_row stable (core.bridges occurs l r (!t)) t (by simp)
      intro w hw member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact (Finset.mem_erase.mp member).1 rfl
      · exact noLeft true (Finset.mem_erase.mp member).2
      · exact noRight true (Finset.mem_erase.mp member).2
    exact absent ha
  exact ⟨keepLeft, fun t => by
    by_contra missing
    exact withoutLeft missing true (keepLeft true)⟩

theorem prepare_empty_if_hub_absent (core : HubCore f left right) (allowed : Finset Nat)
    (within : allowed ⊆ allMarks f) {v : Nat} (hub : v = left ∨ v = right) (s : Bool)
    (missing : rail (v, s) ∉ allowed) : prepare f allowed = ∅ := by
  generalize eq : prepare f allowed = ready
  have sub : ready ⊆ allowed := eq ▸ prepare_subset f allowed
  have stable : (probeRound f ready).1 = ready := by rw [← eq]; exact prepare_fixed f allowed
  by_contra nonempty
  obtain ⟨l, r⟩ := core.probes_keep_hubs ready stable (sub.trans within)
    (Finset.nonempty_iff_ne_empty.mpr nonempty)
  rcases hub with rfl | rfl
  · exact missing (sub (l s))
  · exact missing (sub (r s))

theorem prepare_after_hub_erase (core : HubCore f left right) (allowed : Finset Nat)
    (within : allowed ⊆ allMarks f) {v : Nat} (hub : v = left ∨ v = right) (s : Bool) :
    prepare f (close f (allowed.erase (rail (v, s)))) = ∅ := by
  let reduced := allowed.erase (rail (v, s))
  have below : close f reduced ⊆ reduced := close_subset f reduced
  apply core.prepare_empty_if_hub_absent _ (below.trans ((Finset.erase_subset _ _).trans within)) hub s
  intro hit
  have removed : rail (v, s) ∈ reduced := below hit
  exact (Finset.mem_erase.mp removed).1 rfl

theorem one_component (core : HubCore f left right) (allowed : Finset Nat)
    (within : allowed ⊆ allMarks f)
    (keepLeft : ∀ s : Bool, rail (left, s) ∈ allowed)
    (keepRight : ∀ s : Bool, rail (right, s) ∈ allowed) :
    liveComponents f allowed = {allowed} := by
  have lr (s t : Bool) : DependencyPath f allowed (rail (left, s)) (rail (right, t)) := by
    apply dependencyPath_edge (keepLeft s) (keepRight t)
    apply edge_from_row (core.rows (!s) t) (List.mem_cons_self ..) (by simp)
    cases s <;> simp [core.different]
  have rl (s t : Bool) : DependencyPath f allowed (rail (right, s)) (rail (left, t)) := by
    apply dependencyPath_edge (keepRight s) (keepLeft t)
    apply edge_from_row (core.rows t (!s)) (by simp) (List.mem_cons_self ..)
    cases s <;> simp [Ne.symm core.different]
  have ll (s t : Bool) : DependencyPath f allowed (rail (left, s)) (rail (left, t)) :=
    (lr s true).trans (rl true t)
  have both (p : Nat) (hp : p ∈ allowed) : p ∈ liveComponent f allowed (rail (left, true)) := by
    apply (mem_liveComponent (keepLeft true)).mpr
    refine ⟨hp, ?_⟩
    obtain ⟨v, occurs, s, rfl⟩ := mem_allMarks.mp (within hp)
    by_cases l : v = left
    · subst v
      exact ⟨ll true s, ll s true⟩
    by_cases r : v = right
    · subst v
      exact ⟨lr true s, rl s true⟩
    have towards : DependencyPath f allowed (rail (v, s)) (rail (left, true)) := by
      apply dependencyPath_edge hp (keepLeft true)
      apply edge_from_row (core.bridges occurs l r (!s)) (List.mem_cons_self ..) (by simp)
      cases s <;> simp [l, r]
    have fromNegative : DependencyPath f allowed (rail (left, false)) (rail (v, s)) := by
      apply dependencyPath_edge (keepLeft false) hp
      apply edge_from_row (core.bridges occurs l r s) (by simp) (List.mem_cons_self ..)
      simp [Ne.symm l, core.different]
    exact ⟨(ll true false).trans fromNegative, towards⟩
  have whole : liveComponent f allowed (rail (left, true)) = allowed :=
    Finset.Subset.antisymm (liveComponent_subset (keepLeft true)) both
  ext c
  constructor
  · intro member
    obtain ⟨p, hp, same⟩ := Finset.mem_image.mp member
    exact Finset.mem_singleton.mpr (same.symm.trans
      ((liveComponent_eq_of_mem (keepLeft true) (both p hp)).trans whole))
  · intro member
    exact Finset.mem_image.mpr ⟨rail (left, true), keepLeft true, whole.trans (Finset.mem_singleton.mp member).symm⟩

theorem no_autarky (core : HubCore f left right) : ¬ NonemptyAutarky f := by
  rintro ⟨selected, values, within, ⟨v, used⟩, safe⟩
  have impossible (touch : left ∈ selected ∨ right ∈ selected) : False := by
    let c : Clause Nat := [(left, !values left), (right, !values right)]
    have row : c ∈ f := core.rows _ _
    have touched : ∃ l ∈ c, l.1 ∈ selected := by
      rcases touch with l | r
      · exact ⟨(left, !values left), by simp [c], l⟩
      · exact ⟨(right, !values right), by simp [c], r⟩
    obtain ⟨w, hw, _, sign⟩ := safe c row touched
    simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · cases h : values left <;> simp [h] at sign
    · cases h : values right <;> simp [h] at sign
  by_cases l : v = left
  · subst v
    exact impossible (Or.inl used)
  by_cases r : v = right
  · subst v
    exact impossible (Or.inr used)
  have occurs := List.mem_toFinset.mp (within used)
  obtain ⟨w, hw, mark, sign⟩ := safe _ (core.bridges occurs l r (!values v))
    ⟨(v, !values v), by simp, used⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · cases h : values v <;> simp [h] at sign
  · exact impossible (Or.inl mark)
  · exact impossible (Or.inr mark)

end HubCore

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.HubCore.prepare_empty_if_hub_absent
#print axioms AutarkyConflictSearch.HubCore.one_component
#print axioms AutarkyConflictSearch.HubCore.no_autarky
