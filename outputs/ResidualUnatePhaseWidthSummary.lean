import ResidualUnatePhaseWidthRun

namespace CanonicalResidual.ProjectionWidth.Unate

open Cslib.Logic.PL

def shortPair (r s : Clause Nat) : Bool :=
  decide (r.length < 2) || decide (s.length < 2) || r.any s.contains

theorem shortPair_spec {r s : Clause Nat} (rw : r.length ≤ 2) (sw : s.length ≤ 2) (rr : r.Nodup) (ss : s.Nodup) :
    shortPair r s = true ↔ (r ++ s).dedup.length ≤ 3 := by
  classical
  rw [← not_lt, long_iff rw sw rr ss]
  simp only [shortPair, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ((short | short) | ⟨l, hl, hs⟩) ⟨sizeR, sizeS, apart⟩
    · omega
    · omega
    · exact apart l hl hs
  · intro invalid
    by_cases shortR : r.length < 2
    · exact Or.inl (Or.inl shortR)
    by_cases shortS : s.length < 2
    · exact Or.inl (Or.inr shortS)
    apply Or.inr
    by_contra! apart
    exact invalid ⟨by omega, by omega, apart⟩

def emit (p : Phases) : CNF Nat :=
  p.1.flatMap fun r => (p.2.filter (shortPair r)).map (fun s => (r ++ s).dedup)

private theorem mem_emit {p : Phases} {q : Clause Nat} :
    q ∈ emit p ↔ ∃ r ∈ p.1, ∃ s ∈ p.2, shortPair r s = true ∧ (r ++ s).dedup = q := by
  simp only [emit, List.mem_flatMap, List.mem_map, List.mem_filter]
  tauto

theorem emit_covers {p : Phases} (good : Good p) (a : Nat → Bool) :
    (emit p).eval a = true ↔ Covered 3 (names p) (model p) a := by
  rw [covered_iff good.1 good.2.1, CNF.eval_eq_true_iff]
  have part (r : Clause Nat) (hr : r ∈ p.1) (s : Clause Nat) (hs : s ∈ p.2) :=
    shortPair_spec (good.2.2.1 r hr).1 (good.2.2.2 s hs).1 (good.2.2.1 r hr).2 (good.2.2.2 s hs).2
  constructor
  · intro all r hr s hs noR noS
    by_contra! tooShort
    have used := mem_emit.mpr ⟨r, hr, s, hs, (part r hr s hs).mpr tooShort, rfl⟩
    have bad : Clause.eval a (r ++ s).dedup = false := clause_failed.mpr fun l hl =>
      (List.mem_append.mp (List.mem_dedup.mp hl)).elim (clause_failed.mp noR l) (clause_failed.mp noS l)
    have goodRow := all _ used
    simp [bad] at goodRow
  · intro all q hq
    obtain ⟨r, hr, s, hs, check, rfl⟩ := mem_emit.mp hq
    apply Bool.eq_true_of_not_eq_false
    intro failed
    have inside {l : Literal Nat} (used : l ∈ r ++ s) : l.eval a = false :=
      clause_failed.mp failed l (List.mem_dedup.mpr used)
    have long := all r hr s hs
      (clause_failed.mpr fun _ h => inside (List.mem_append_left _ h))
      (clause_failed.mpr fun _ h => inside (List.mem_append_right _ h))
    exact (Nat.not_lt_of_ge ((part r hr s hs).mp check)) long

theorem emit_width {p : Phases} (good : Good p) {r : Clause Nat} (used : r ∈ emit p) : r.length ≤ 3 := by
  obtain ⟨u, hu, v, hv, passed, rfl⟩ := mem_emit.mp used
  exact (shortPair_spec (good.2.2.1 u hu).1 (good.2.2.2 v hv).1 (good.2.2.1 u hu).2 (good.2.2.2 v hv).2).mp passed

theorem emit_names (p : Phases) : (emit p).vars ⊆ names p := by
  intro v used
  obtain ⟨r, hr, s, hl⟩ := CNF.mem_vars.mp used
  obtain ⟨u, hu, w, hw, _, rfl⟩ := mem_emit.mp hr
  rcases List.mem_append.mp (List.mem_dedup.mp hl) with left | right
  · exact List.mem_append_left _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨u, hu, s, left⟩))
  · exact List.mem_append_right _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨w, hw, s, right⟩))

def normalize (p : Phases) : Phases := (p.1.map List.dedup, p.2.map List.dedup)

private theorem normalized_eval (f : CNF Nat) (a : Nat → Bool) :
    CNF.eval a (f.map List.dedup) = f.eval a :=
  HornPair.clean_eval f a

private theorem normalized_vars (f : CNF Nat) (v : Nat) :
    v ∈ CNF.vars (f.map List.dedup) ↔ v ∈ f.vars := by
  simp only [CNF.mem_vars, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, b, h⟩
    exact ⟨r, hr, b, List.mem_dedup.mp h⟩
  · rintro ⟨r, hr, b, h⟩
    exact ⟨r.dedup, ⟨r, hr, rfl⟩, b, List.mem_dedup.mpr h⟩

theorem normalize_names (p : Phases) (v : Nat) : v ∈ names (normalize p) ↔ v ∈ names p := by
  simp only [names, normalize, List.mem_append, CNF.mem_distinctVars]
  exact or_congr (normalized_vars p.1 v) (normalized_vars p.2 v)

theorem normalize_model (p : Phases) (a : Nat → Bool) : model (normalize p) a ↔ model p a := by
  simp only [model, normalize, normalized_eval]

theorem normalize_width (p : Phases) : WidthThree (normalize p) ↔ WidthThree p := by
  constructor
  · rintro ⟨g, cap, scope, exactForm⟩
    exact ⟨g, cap, fun v h => (normalize_names p v).mp (scope h), fun a => (exactForm a).trans (normalize_model p a)⟩
  · rintro ⟨g, cap, scope, exactForm⟩
    exact ⟨g, cap, fun v h => (normalize_names p v).mpr (scope h), fun a => (exactForm a).trans (normalize_model p a).symm⟩

def eligible (p : Phases) : Bool :=
  consistent p.1.flatten && consistent p.2.flatten &&
    p.1.all (fun r => decide (r.length ≤ 2)) && p.2.all (fun r => decide (r.length ≤ 2))

def recognize (p : Phases) : Option Bool :=
  let q := normalize p
  if eligible q then some (!hasHole q) else none

def summarize (p : Phases) : Option (CNF Nat) :=
  let q := normalize p
  if eligible q && !hasHole q then some (emit q) else none

theorem eligibility_good {p : Phases} (yes : eligible (normalize p) = true) : Good (normalize p) := by
  have test := Bool.and_eq_true_iff.mp yes
  have tests := Bool.and_eq_true_iff.mp test.1
  have signs := Bool.and_eq_true_iff.mp tests.1
  refine ⟨signs.1, signs.2, fun r hr => ⟨of_decide_eq_true (List.all_eq_true.mp tests.2 r hr), ?_⟩,
    fun r hr => ⟨of_decide_eq_true (List.all_eq_true.mp test.2 r hr), ?_⟩⟩
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    exact List.nodup_dedup _
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    exact List.nodup_dedup _

theorem recognize_exact {p : Phases} {b : Bool} (hit : recognize p = some b) : b = true ↔ WidthThree p := by
  classical
  dsimp only [recognize] at hit
  split at hit
  · rename_i yes
    have sign := Option.some.inj hit
    rw [← sign, Bool.not_eq_true']
    exact Bool.eq_false_iff.trans ((not_congr (hasHole_spec (eligibility_good yes))).trans
      (not_not.trans (normalize_width p)))
  · contradiction

theorem summarize_exact {p : Phases} {g : CNF Nat} (found : summarize p = some g) :
    (∀ r ∈ g, r.length ≤ 3) ∧ g.vars ⊆ names p ∧ ∀ a, g.eval a = true ↔ model p a := by
  classical
  dsimp only [summarize] at found
  split at found
  · rename_i yes
    have passes := Bool.and_eq_true_iff.mp yes
    have good := eligibility_good passes.1
    have exactForm : WidthThree (normalize p) := by
      by_contra bad
      have hole := (hasHole_spec good).mpr bad
      simp [hole] at passes
    cases Option.some.inj found
    refine ⟨fun _ hr => emit_width good hr, fun v h => (normalize_names p v).mp (emit_names _ h), fun a => ?_⟩
    rw [emit_covers good, ← normalize_model]
    exact ⟨(representable_iff ..).mp exactForm a, fun hit _ _ _ => ⟨a, hit, fun _ _ => rfl⟩⟩
  · contradiction

def localPhases (p : BoundedPivot.Input) : Phases :=
  (BoundedPivot.phase p false, BoundedPivot.phase p true)

def projectAt (p : BoundedPivot.Input) : Option (CNF Nat) :=
  (summarize (localPhases p)).map (BoundedPivot.outsideRows p ++ ·)

theorem projectAt_exact {p : BoundedPivot.Input} {g : CNF Nat} (found : projectAt p = some g)
    (width : ∀ r ∈ p.1, r.length ≤ 3) :
    (∀ r ∈ g, r.length ≤ 3) ∧ g.vars ⊆ visible p ∧ ∀ a, g.eval a = true ↔ projects p a = true := by
  cases computed : summarize (localPhases p) with
  | none => simp [projectAt, computed] at found
  | some inside =>
    obtain ⟨small, scope, eq⟩ := summarize_exact computed
    have result : BoundedPivot.outsideRows p ++ inside = g := by
      simpa [projectAt, computed] using found
    subst g
    refine ⟨?_, ?_, fun a => ?_⟩
    · intro r hr
      exact (List.mem_append.mp hr).elim (fun h => width r (List.mem_filter.mp h).1) (small r)
    · intro v hv
      obtain ⟨r, hr, b, seen⟩ := CNF.mem_vars.mp hv
      rcases List.mem_append.mp hr with outside | inner
      · exact mem_visible.mpr ⟨CNF.mem_vars.mpr ⟨r, (List.mem_filter.mp outside).1, b, seen⟩,
          fun same => BoundedPivot.outside_notMem p (same ▸ CNF.mem_vars.mpr ⟨r, outside, b, seen⟩)⟩
      · have members := scope (CNF.mem_vars.mpr ⟨r, inner, b, seen⟩)
        have localScope (side : Bool) (used : v ∈ (BoundedPivot.phase p side).vars) : v ∈ visible p := by
          have landed := CNF.vars_restrict_subset (List.mem_toFinset.mpr used)
          obtain ⟨away, hit⟩ := Finset.mem_erase.mp landed
          obtain ⟨s, hs, c, hc⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp hit)
          exact mem_visible.mpr ⟨CNF.mem_vars.mpr ⟨s, (List.mem_filter.mp hs).1, c, hc⟩, away⟩
        exact (List.mem_append.mp members).elim
          (fun h => localScope false (CNF.mem_distinctVars.mp h)) (fun h => localScope true (CNF.mem_distinctVars.mp h))
    · rw [CNF.eval_append, Bool.and_eq_true, eq, projects, phase_factored p a false, phase_factored p a true]
      cases ext : (BoundedPivot.outsideRows p).eval a <;> simp [model, localPhases]

end CanonicalResidual.ProjectionWidth.Unate

#print axioms CanonicalResidual.ProjectionWidth.Unate.recognize_exact
#print axioms CanonicalResidual.ProjectionWidth.Unate.summarize_exact
#print axioms CanonicalResidual.ProjectionWidth.Unate.projectAt_exact
