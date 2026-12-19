import ResidualUnatePhaseWidthSummary

namespace CanonicalResidual.ProjectionWidth.Implicate

open Cslib.Logic.PL
open Unate (Phases names model consistent consistent_spec flip eval_flip clause_failed false_sign)
open BinarySubclause (Entails CanFalsify)

def unaryRows (table : CNF Nat) : CNF Nat := table.filter (fun r => r.length == 1)

def binaryRow (us : CNF Nat) (r : Clause Nat) : Bool :=
  (r.length == 2) && decide r.Nodup && consistent r && !(r.any (fun l => us.contains [l]))

def reduceTable (t : CNF Nat) : CNF Nat :=
  if t.contains [] then [[]] else
    let us := unaryRows t
    us ++ t.filter (binaryRow us)

def basis (ls : Clause Nat) (f : CNF Nat) : CNF Nat := reduceTable (PhaseSubclause.table ls f)

def alphabet (p : Phases) : Clause Nat := ConsequenceClosure.signedNames (names p).dedup

def pair (p : Phases) : Phases := (basis (alphabet p) p.1, basis (alphabet p) p.2)

def Binary (p : Phases) : Prop := (∀ r ∈ p.1, r.length ≤ 2) ∧ (∀ r ∈ p.2, r.length ≤ 2)

theorem reduce_subset (t : CNF Nat) : reduceTable t ⊆ t := by
  intro r hr
  unfold reduceTable at hr
  split at hr
  · simpa [List.mem_singleton.mp hr] using ‹t.contains [] = true›
  · exact (List.mem_append.mp hr).elim (fun hu => (List.mem_filter.mp hu).1) (fun hb => (List.mem_filter.mp hb).1)

theorem reduce_nodup {t : CNF Nat} {r : Clause Nat} (hr : r ∈ reduceTable t) : r.Nodup := by
  unfold reduceTable at hr
  split at hr
  · simp [List.mem_singleton.mp hr]
  · rcases List.mem_append.mp hr with single | double
    · have len := beq_iff_eq.mp (List.mem_filter.mp single).2
      cases r with
      | nil => simp
      | cons l tail =>
        have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
        simp [empty]
    · have many : binaryRow (unaryRows t) r = true := (List.mem_filter.mp double).2
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp many).1).1).2

private theorem no_conflict {r : Clause Nat} {a : Nat → Bool} (bad : r.eval a = false) :
    consistent r = true := by
  apply (consistent_spec r).mpr
  intro l hl opposite
  have h := clause_failed.mp bad (flip l) opposite
  simp [eval_flip, clause_failed.mp bad l hl] at h

private theorem row_dedup_eval (r : Clause Nat) (a : Nat → Bool) : Clause.eval a r.dedup = r.eval a := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  simp only [List.mem_dedup]

theorem small_witness {ls : Clause Nat} {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    {r : Clause Nat} (scope : r ⊆ ls) (entailed : Entails f r) {a : Nat → Bool} (fails : r.eval a = false) :
    ∃ q ∈ basis ls f, q ⊆ r := by
  obtain ⟨raw, cap, sub, check⟩ := (BinarySubclause.entailment_has_binary_subclause width r).mp entailed
  let t := PhaseSubclause.table ls f
  let q : Clause Nat := raw.dedup
  have small : q.length ≤ 2 := (List.dedup_sublist _).length_le.trans cap
  have inside : q ⊆ r := fun _ h => sub (List.mem_dedup.mp h)
  have good : Entails f q := fun b hb => (row_dedup_eval raw b).trans (check b hb)
  have qt : q ∈ t := (PhaseSubclause.table_spec width).mpr ⟨small, fun _ h => scope (inside h), good⟩
  have rejected : q.eval a = false := clause_failed.mpr (fun l hl => clause_failed.mp fails l (inside hl))
  unfold basis reduceTable
  change ∃ u ∈ (if t.contains [] = true then [[]] else unaryRows t ++ t.filter (binaryRow (unaryRows t))), u ⊆ r
  split
  · exact ⟨[], by simp, List.nil_subset _⟩
  · rename_i noEmpty
    have qlen : 0 < q.length := by
      by_contra! empty
      have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero empty)
      exact noEmpty (List.contains_iff_mem.mpr (eq ▸ qt))
    by_cases unit : q.length = 1
    · exact ⟨q, List.mem_append_left _ (List.mem_filter.mpr ⟨qt, beq_iff_eq.mpr unit⟩), inside⟩
    by_cases hasUnit : q.any (fun l => (unaryRows t).contains [l]) = true
    · obtain ⟨l, hl, witness⟩ := List.any_eq_true.mp hasUnit
      exact ⟨[l], List.mem_append_left _ (List.contains_iff_mem.mp witness), fun m hm =>
        (List.mem_singleton.mp hm).symm ▸ inside hl⟩
    · have len : q.length = 2 := by omega
      have live : binaryRow (unaryRows t) q = true := by
        have off : (q.any (fun l => (unaryRows t).contains [l])) = false := Bool.eq_false_iff.mpr hasUnit
        simp only [binaryRow, len, beq_self_eq_true, show q.Nodup from List.nodup_dedup _,
          decide_true, no_conflict rejected, off, Bool.not_false, Bool.and_self]
      exact ⟨q, List.mem_append_right _ (List.mem_filter.mpr ⟨qt, live⟩), inside⟩

theorem basis_eval {ls : Clause Nat} {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    (scope : f.flatten ⊆ ls) (a : Nat → Bool) : (basis ls f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro proved
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    apply Bool.eq_true_of_not_eq_false
    intro fail
    obtain ⟨q, hq, sub⟩ := small_witness width (fun l hl => scope (List.mem_flatten.mpr ⟨r,hr,hl⟩))
      (fun b hb => (CNF.eval_eq_true_iff ..).mp hb r hr) fail
    have missed : q.eval a = false := clause_failed.mpr (fun l hl => clause_failed.mp fail l (sub hl))
    have passed := (CNF.eval_eq_true_iff ..).mp proved q hq
    simp [missed] at passed
  · intro original
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      ((PhaseSubclause.table_spec width).mp (reduce_subset _ hr)).2.2 a original

theorem scope_basis {ls : Clause Nat} {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    {r : Clause Nat} (used : r ∈ basis ls f) : r.length ≤ 2 ∧ r.Nodup ∧ r ⊆ ls :=
  let prop := (PhaseSubclause.table_spec width).mp (reduce_subset _ used)
  ⟨prop.1, reduce_nodup used, prop.2.1⟩

theorem mem_alphabet {p : Phases} {l : Literal Nat} : l ∈ alphabet p ↔ l.1 ∈ names p := by
  obtain ⟨v, s⟩ := l
  simp only [alphabet, ConsequenceClosure.signedNames_mem, List.mem_dedup]

private theorem source_alphabet (p : Phases) (b : Bool) :
    (if b then p.2 else p.1).flatten ⊆ alphabet p := by
  intro l used
  obtain ⟨r, hr, found⟩ := List.mem_flatten.mp used
  have name := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r, hr, l.2, found⟩)
  apply mem_alphabet.mpr
  cases b
  · exact List.mem_append_left _ name
  · exact List.mem_append_right _ name

theorem pair_eval {p : Phases} (h : Binary p) (a : Nat → Bool) :
    (pair p).1.eval a = p.1.eval a ∧ (pair p).2.eval a = p.2.eval a :=
  ⟨basis_eval h.1 (source_alphabet p false) a, basis_eval h.2 (source_alphabet p true) a⟩

theorem pair_width {p : Phases} (h : Binary p) :
    ∀ b : Bool, ∀ r ∈ (if b then (pair p).2 else (pair p).1), r.length ≤ 2 ∧ r.Nodup ∧ r ⊆ alphabet p := by
  intro b r hr
  cases b
  · exact scope_basis h.1 hr
  · exact scope_basis h.2 hr

theorem covered_iff {p : Phases} (h : Binary p) (a : Nat → Bool) :
    Covered 3 (names p) (model p) a ↔
      ∀ r ∈ (pair p).1, ∀ s ∈ (pair p).2,
        r.eval a = false → s.eval a = false → 3 < (r ++ s).dedup.length := by
  classical
  constructor
  · intro cover r hr s hs noR noS
    by_contra! short
    let scope := (r ++ s).dedup.map Prod.fst
    have inside : scope ⊆ names p := by
      intro v hv
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
      apply mem_alphabet.mp
      exact (List.mem_append.mp (List.mem_dedup.mp hl)).elim ((pair_width h false r hr).2.2 ·)
        ((pair_width h true s hs).2.2 ·)
    obtain ⟨b, hb, agree⟩ := cover scope (by simpa [scope] using short) inside
    have take (t : Clause Nat) (sub : t ⊆ r ++ s) (bad : t.eval a = false) : t.eval b = false := by
      apply clause_failed.mpr
      intro l hl
      have same := agree l.1 (List.mem_map_of_mem (List.mem_dedup.mpr (sub hl)))
      simpa only [Literal.eval, same] using (clause_failed.mp bad l hl)
    rcases hb with left | right
    · have good := (CNF.eval_eq_true_iff ..).mp ((pair_eval h b).1.trans left) r hr
      simp [take r (fun _ hx => List.mem_append_left _ hx) noR] at good
    · have good := (CNF.eval_eq_true_iff ..).mp ((pair_eval h b).2.trans right) s hs
      simp [take s (fun _ hx => List.mem_append_right _ hx) noS] at good
  · intro all xs small scope
    by_contra failed
    let q : Clause Nat := xs.map (fun v => (v, !a v))
    have rejects : q.eval a = false := by
      apply clause_failed.mpr
      intro l hl
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
      cases value : a v <;> simp [Literal.eval, value]
    have inLs : q ⊆ alphabet p := by
      intro l hl
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
      exact mem_alphabet.mpr (scope hv)
    have notFalsify (f : CNF Nat) (included : ∀ b, f.eval b = true → model p b) : ¬ CanFalsify f q := by
      rintro ⟨b, hb, miss⟩
      apply failed
      refine ⟨b, included b hb, fun v hv => ?_⟩
      have sign := false_sign (clause_failed.mp miss (v,!a v) (List.mem_map_of_mem hv))
      exact Bool.not_inj sign.symm
    have first := notFalsify p.1 (fun _ h => Or.inl h)
    have last := notFalsify p.2 (fun _ h => Or.inr h)
    obtain ⟨r, hr, rs⟩ := small_witness h.1 inLs
      (by by_contra nm; exact first ((BinarySubclause.canFalsify_iff_not_entails ..).mpr nm)) rejects
    obtain ⟨s, hs, ss⟩ := small_witness h.2 inLs
      (by by_contra nm; exact last ((BinarySubclause.canFalsify_iff_not_entails ..).mpr nm)) rejects
    have noR : r.eval a = false := clause_failed.mpr fun l hl => clause_failed.mp rejects l (rs hl)
    have noS : s.eval a = false := clause_failed.mpr fun l hl => clause_failed.mp rejects l (ss hl)
    have le := (List.nodup_dedup (r ++ s)).length_le_of_subset
      (show (r ++ s).dedup ⊆ q from fun _ hx => (List.mem_append.mp (List.mem_dedup.mp hx)).elim (rs ·) (ss ·))
    have len : q.length ≤ 3 := by simpa [q] using small
    have big := all r hr s hs noR noS
    omega

end CanonicalResidual.ProjectionWidth.Implicate

#print axioms CanonicalResidual.ProjectionWidth.Implicate.covered_iff
