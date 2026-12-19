import ResidualProjectionWidthCertificate

namespace CanonicalResidual.ProjectionWidth.Unate

open Cslib.Logic.PL
open ProjectionWidth (Covered Representable representable_iff)

abbrev Phases := CNF Nat × CNF Nat

def flip (l : Literal Nat) : Literal Nat := (l.1, !l.2)

def consistent (ls : Clause Nat) : Bool := !ls.any (fun l => ls.contains (flip l))

theorem consistent_spec (ls : Clause Nat) :
    consistent ls = true ↔ ∀ l ∈ ls, flip l ∉ ls := by
  simp [consistent]

theorem false_sign {a : Nat → Bool} {l : Literal Nat} (bad : l.eval a = false) :
    l.2 = !(a l.1) := by
  rcases l with ⟨v, b⟩
  cases b <;> cases h : a v <;> simp_all [Literal.eval]

theorem eval_flip (a : Nat → Bool) (l : Literal Nat) : (flip l).eval a = !l.eval a := by
  rcases l with ⟨v, b⟩
  cases b <;> cases a v <;> simp [flip, Literal.eval]

theorem clause_failed {r : Clause Nat} {a : Nat → Bool} :
    r.eval a = false ↔ ∀ l ∈ r, l.eval a = false := by
  induction r with
  | nil => simp
  | cons l r ih => simp only [Clause.eval_cons, Bool.or_eq_false_iff, ih, List.forall_mem_cons]

private theorem favored_eval {ls : Clause Nat} (h : consistent ls = true) {l : Literal Nat}
    (used : l ∈ ls) : l.eval (fun v => ls.contains (v, true)) = true := by
  rcases l with ⟨v, b⟩
  cases b
  · have no := (consistent_spec ls).mp h (v, false) used
    simpa [flip, Literal.eval, List.contains_iff_mem] using no
  · simpa [Literal.eval, List.contains_iff_mem] using used

theorem phase_extension {f : CNF Nat} (unate : consistent f.flatten = true)
    (a : Nat → Bool) (xs : List Nat) :
    (∃ b, f.eval b = true ∧ ∀ v ∈ xs, b v = a v) ↔
      ∀ r ∈ f, (∀ l ∈ r, l.1 ∈ xs) → r.eval a = true := by
  classical
  constructor
  · rintro ⟨b, model, agree⟩ r hr whole
    obtain ⟨l, hl, good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l, hl, by simpa only [Literal.eval, agree _ (whole l hl)] using good⟩
  · intro tests
    let b (v : Nat) := if v ∈ xs then a v else f.flatten.contains (v, true)
    refine ⟨b, (CNF.eval_eq_true_iff ..).mpr ?_, fun v hv => by simp [b, hv]⟩
    intro r hr
    by_cases whole : ∀ l ∈ r, l.1 ∈ xs
    · obtain ⟨l, hl, good⟩ := (Clause.eval_eq_true_iff ..).mp (tests r hr whole)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l, hl, by simpa [Literal.eval, b, whole l hl] using good⟩
    · push Not at whole
      obtain ⟨l, hl, away⟩ := whole
      have used : l ∈ f.flatten := List.mem_flatten.mpr ⟨r, hr, hl⟩
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l, hl, by
        simpa [Literal.eval, b, away] using favored_eval unate used⟩

def names (p : Phases) : List Nat := p.1.distinctVars ++ p.2.distinctVars

def model (p : Phases) (a : Nat → Bool) : Prop := p.1.eval a = true ∨ p.2.eval a = true

def WidthThree (p : Phases) : Prop := Representable 3 (names p) (model p)

theorem covered_iff {p : Phases} (left : consistent p.1.flatten = true)
    (right : consistent p.2.flatten = true) (a : Nat → Bool) :
    Covered 3 (names p) (model p) a ↔
      ∀ r ∈ p.1, ∀ s ∈ p.2, r.eval a = false → s.eval a = false → 3 < (r ++ s).dedup.length := by
  classical
  constructor
  · intro covered r hr s hs noR noS
    by_contra! small
    let xs := (r ++ s).dedup.map Prod.fst
    have inside : xs ⊆ names p := by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp (List.mem_dedup.mp hl) with h | h
      · exact List.mem_append_left _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r, hr, l.2, h⟩))
      · exact List.mem_append_right _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨s, hs, l.2, h⟩))
    obtain ⟨b, hit, agree⟩ := covered xs (by simpa [xs] using small) inside
    rcases hit with hit | hit
    · obtain ⟨l, hl, good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp hit r hr)
      have same := agree l.1 (List.mem_map_of_mem (List.mem_dedup.mpr (List.mem_append_left _ hl)))
      have bad := (clause_failed.mp noR) l hl
      simp [Literal.eval, ← same, good] at bad
    · obtain ⟨l, hl, good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp hit s hs)
      have same := agree l.1 (List.mem_map_of_mem (List.mem_dedup.mpr (List.mem_append_right _ hl)))
      have bad := (clause_failed.mp noS) l hl
      simp [Literal.eval, ← same, good] at bad
  · intro long xs small _
    by_contra no
    have failure (f : CNF Nat) (unate : consistent f.flatten = true)
        (cannot : ¬ ∃ b, f.eval b = true ∧ ∀ v ∈ xs, b v = a v) :
        ∃ r ∈ f, (∀ l ∈ r, l.1 ∈ xs) ∧ r.eval a = false := by
      by_contra! good
      exact cannot ((phase_extension unate a xs).mpr fun r hr inside => Bool.eq_true_of_not_eq_false (good r hr inside))
    obtain ⟨r, hr, rNames, rBad⟩ :=
      failure p.1 left (fun ⟨b, hit, agree⟩ => no ⟨b, Or.inl hit, agree⟩)
    obtain ⟨s, hs, sNames, sBad⟩ :=
      failure p.2 right (fun ⟨b, hit, agree⟩ => no ⟨b, Or.inr hit, agree⟩)
    have included : (r ++ s).dedup ⊆ xs.map (fun x => (x, !a x)) := by
      intro l hl
      have side := List.mem_append.mp (List.mem_dedup.mp hl)
      have found := side.elim (rNames l) (sNames l)
      have sign := false_sign (side.elim (clause_failed.mp rBad l) (clause_failed.mp sBad l))
      exact List.mem_map.mpr ⟨l.1, found, Prod.ext rfl sign.symm⟩
    have cap := (List.nodup_dedup _).length_le_of_subset included
    simp only [List.length_map] at cap
    have tooLong := long r hr s hs rBad sBad
    omega

theorem long_iff {r s : Clause Nat} (rw : r.length ≤ 2) (sw : s.length ≤ 2)
    (rn : r.Nodup) (sn : s.Nodup) :
    3 < (r ++ s).dedup.length ↔
      r.length = 2 ∧ s.length = 2 ∧ ∀ l ∈ r, l ∉ s := by
  constructor
  · intro large
    have sub := List.dedup_sublist (r ++ s)
    have lengths := sub.length_le
    rw [List.length_append] at lengths
    have same : (r ++ s).dedup = r ++ s := sub.eq_of_length (by simp only [List.length_append]; omega)
    have nodup : (r ++ s).Nodup := same ▸ List.nodup_dedup _
    exact ⟨by omega, by omega, fun l hl hs => (List.pairwise_append.mp nodup).2.2 l hl l hs rfl⟩
  · rintro ⟨rr, ss, apart⟩
    have nodup : (r ++ s).Nodup := List.pairwise_append.mpr ⟨rn, sn, fun l hl u hu eq => apart l hl (eq ▸ hu)⟩
    simp [List.dedup_eq_self.mpr nodup, rr, ss]

end CanonicalResidual.ProjectionWidth.Unate

#print axioms CanonicalResidual.ProjectionWidth.Unate.covered_iff
