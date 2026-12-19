import ResidualPhaseMixedPlan

namespace CanonicalResidual.ProjectionWidth.Mixed

open Cslib.Logic.PL
open Unate (Phases names model clause_failed emit shortPair shortPair_spec)
open Implicate (Binary pair pair_eval pair_width mem_alphabet)
open TernaryTable (Sample samples)

def tryPair (p : Phases) (tests : List Sample) (r s : Clause Nat) : Bool :=
  tests.any (fun a => Allocation.check (plan (p, r ++ s) a))

def hasHole (k : Nat) (p : Phases) : Bool :=
  let tests := samples k (impure p)
  !p.1.contains [] && !p.2.contains [] &&
    p.1.any (fun r => (r.length == 2) &&
      p.2.any (fun s => (s.length == 2) && tryPair p tests r s))

theorem allocation_count (k : Nat) (p : Phases) : (samples k (impure p)).length ≤ 2^k :=
  TernaryTable.samples_length _ _

private theorem normal_pair {p : Phases} (h : Binary p) : Normal (pair p) := by
  intro b r hr
  obtain ⟨a,c,_⟩ := pair_width h b r hr
  exact ⟨a,c⟩

theorem hasHole_exact {p : Phases} (h : Binary p) {k : Nat} (cap : (impure (pair p)).length ≤ k) :
    hasHole k (pair p) = true ↔ ¬ Unate.WidthThree p := by
  classical
  let q := pair p
  have shape := normal_pair h
  constructor
  · intro hit possible
    obtain ⟨empties, pairs⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨a0, b0⟩ := Bool.and_eq_true_iff.mp empties
    obtain ⟨r, hr, rest⟩ := List.any_eq_true.mp pairs
    obtain ⟨_, right⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨s, hs, test⟩ := List.any_eq_true.mp right
    obtain ⟨_, pass⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨z, _, checked⟩ := List.any_eq_true.mp pass
    have noA : [] ∉ q.1 := by simpa using a0
    have noB : [] ∉ q.2 := by simpa using b0
    obtain ⟨a, pins, separated⟩ := plan_sound (q := (q,r ++ s)) (s := z) shape noA noB checked
    have covered := (Implicate.covered_iff h a).mpr separated
    rcases (representable_iff ..).mp possible a covered with aModel | bModel
    · have row := (CNF.eval_eq_true_iff ..).mp ((pair_eval h a).1.trans aModel) r hr
      have bad : r.eval a = false := clause_failed.mpr fun l use => pins l (List.mem_append_left _ use)
      simp [bad] at row
    · have row := (CNF.eval_eq_true_iff ..).mp ((pair_eval h a).2.trans bModel) s hs
      have bad : s.eval a = false := clause_failed.mpr fun l use => pins l (List.mem_append_right _ use)
      simp [bad] at row
  · intro missing
    have hole : ∃ a, Covered 3 (names p) (model p) a ∧ ¬ model p a := by
      by_contra! all
      exact missing ((representable_iff ..).mpr all)
    obtain ⟨a, shallow, fails⟩ := hole
    have separated : Separated q a := (Implicate.covered_iff h a).mp shallow
    have bad (f : CNF Nat) (rejected : f.eval a ≠ true) : ∃ r ∈ f, r.eval a = false := by
      by_contra! test
      exact rejected ((CNF.eval_eq_true_iff ..).mpr fun r hr => Bool.eq_true_of_not_eq_false (test r hr))
    obtain ⟨r, hr, noR⟩ := bad q.1 (fun good => fails (Or.inl ((pair_eval h a).1.symm.trans good)))
    obtain ⟨s, hs, noS⟩ := bad q.2 (fun good => fails (Or.inr ((pair_eval h a).2.symm.trans good)))
    have sizes {u v : Clause Nat} (hu : u ∈ q.1) (hv : v ∈ q.2) (bu : u.eval a = false) (bv : v.eval a = false) :=
      (Unate.long_iff (shape false u hu).1 (shape true v hv).1 (shape false u hu).2 (shape true v hv).2).mp
        (separated u hu v hv bu bv)
    have noA : [] ∉ q.1 := fun used => by have out := (sizes used hs rfl noS).1; simp at out
    have noB : [] ∉ q.2 := fun used => by have out := (sizes hr used noR rfl).2.1; simp at out
    obtain ⟨ra, sb, _⟩ := sizes hr hs noR noS
    obtain ⟨z, hz, values⟩ := TernaryTable.samples_complete cap (List.nodup_dedup _) a
    have pins (l : Literal Nat) (use : l ∈ r ++ s) : l.eval a = false :=
      (List.mem_append.mp use).elim (clause_failed.mp noR l) (clause_failed.mp noS l)
    have check := plan_complete (q := (q, r ++ s)) (s := z) shape separated pins ⟨r,hr,noR⟩ ⟨s,hs,noS⟩ values
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Bool.and_eq_true_iff.mpr ⟨by simpa using noA, by simpa using noB⟩, ?_⟩
    exact List.any_eq_true.mpr ⟨r, hr, Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr ra, List.any_eq_true.mpr ⟨s, hs, Bool.and_eq_true_iff.mpr
        ⟨beq_iff_eq.mpr sb, List.any_eq_true.mpr ⟨z, hz, check⟩⟩⟩⟩⟩

def binary (p : Phases) : Bool :=
  p.1.all (fun r => decide (r.length ≤ 2)) && p.2.all (fun r => decide (r.length ≤ 2))

theorem binary_spec (p : Phases) : binary p = true ↔ Binary p := by
  simp [binary, Binary, List.all_eq_true]

def recognizeBasis (k : Nat) (q : Phases) : Option Bool :=
  if (impure q).length ≤ k then some (!hasHole k q) else none

def recognize (k : Nat) (p : Phases) : Option Bool :=
  if binary p then recognizeBasis k (pair p) else none

theorem recognize_exact {k : Nat} {p : Phases} {b : Bool} (found : recognize k p = some b) :
    b = true ↔ Unate.WidthThree p := by
  classical
  unfold recognize recognizeBasis at found
  split at found
  · rename_i fits
    split at found
    · rename_i cap
      rw [← Option.some.inj found, Bool.not_eq_true']
      exact Bool.eq_false_iff.trans ((not_congr (hasHole_exact ((binary_spec p).mp fits) cap)).trans not_not)
    · contradiction
  · contradiction

theorem recognizes {p : Phases} {k : Nat} (h : Binary p) (cap : (impure (pair p)).length ≤ k) :
    (recognize k p).isSome = true := by
  rw [recognize, ite_eq_left ((binary_spec p).mpr h), recognizeBasis, ite_eq_left cap]
  rfl

def summarizeBasis (k : Nat) (q : Phases) : Option (CNF Nat) :=
  if decide ((impure q).length ≤ k) && !hasHole k q then some (emit q) else none

def summarize (k : Nat) (p : Phases) : Option (CNF Nat) :=
  if binary p then summarizeBasis k (pair p) else none

private theorem joined {q : Phases} {c : Clause Nat} :
    c ∈ emit q ↔ ∃ r ∈ q.1, ∃ s ∈ q.2, shortPair r s = true ∧ (r ++ s).dedup = c := by
  simp only [Unate.emit, List.mem_flatMap, List.mem_map, List.mem_filter]
  tauto

theorem emit_basis_covers {p : Phases} (h : Binary p) (a : Nat → Bool) :
    (emit (pair p)).eval a = true ↔ Covered 3 (names p) (model p) a := by
  have normal := normal_pair h
  rw [Implicate.covered_iff h, CNF.eval_eq_true_iff]
  constructor
  · intro all r hr s hs failedR failedS
    by_contra! small
    have len := (shortPair_spec (normal false r hr).1 (normal true s hs).1
      (normal false r hr).2 (normal true s hs).2).mpr small
    have good := all _ (joined.mpr ⟨r,hr,s,hs,len,rfl⟩)
    have bad : Clause.eval a (r ++ s).dedup = false := clause_failed.mpr fun l hl =>
      (List.mem_append.mp (List.mem_dedup.mp hl)).elim (clause_failed.mp failedR l) (clause_failed.mp failedS l)
    simp [bad] at good
  · intro long c hc
    obtain ⟨r,hr,s,hs,len,rfl⟩ := joined.mp hc
    apply Bool.eq_true_of_not_eq_false
    intro bad
    have failed : ∀ l ∈ r ++ s, l.eval a = false := fun l hl => clause_failed.mp bad l (List.mem_dedup.mpr hl)
    have large := long r hr s hs
      (clause_failed.mpr fun l hl => failed l (List.mem_append_left _ hl))
      (clause_failed.mpr fun l hl => failed l (List.mem_append_right _ hl))
    have small := (shortPair_spec (normal false r hr).1 (normal true s hs).1
      (normal false r hr).2 (normal true s hs).2).mp len
    omega

theorem summarize_exact {k : Nat} {p : Phases} {g : CNF Nat} (found : summarize k p = some g) :
    (∀ r ∈ g, r.length ≤ 3) ∧ g.vars ⊆ names p ∧ ∀ a, g.eval a = true ↔ model p a := by
  classical
  unfold summarize summarizeBasis at found
  split at found
  · rename_i fits
    have h := (binary_spec p).mp fits
    split at found
    · rename_i accepted
      cases Option.some.inj found
      obtain ⟨cap, safe⟩ := Bool.and_eq_true_iff.mp accepted
      have actual : Unate.WidthThree p := by
        by_contra denied
        have bad := (hasHole_exact h (of_decide_eq_true cap)).mpr denied
        simp [bad] at safe
      have shape := normal_pair h
      refine ⟨?_, ?_, fun a => (emit_basis_covers h a).trans ?_⟩
      · intro c hc
        obtain ⟨r,hr,s,hs,hit,rfl⟩ := joined.mp hc
        exact (shortPair_spec (shape false r hr).1 (shape true s hs).1
          (shape false r hr).2 (shape true s hs).2).mp hit
      · intro v hv
        obtain ⟨c,hc,b,hit⟩ := CNF.mem_vars.mp hv
        obtain ⟨r,hr,s,hs,_,rfl⟩ := joined.mp hc
        apply (mem_alphabet (p := p) (l := (v,b))).mp
        exact (List.mem_append.mp (List.mem_dedup.mp hit)).elim ((pair_width h false r hr).2.2 ·)
          ((pair_width h true s hs).2.2 ·)
      · exact ⟨(representable_iff ..).mp actual a, fun model _ _ _ => ⟨a, model, fun _ _ => rfl⟩⟩
    · contradiction
  · contradiction

end CanonicalResidual.ProjectionWidth.Mixed

#print axioms CanonicalResidual.ProjectionWidth.Mixed.hasHole_exact
#print axioms CanonicalResidual.ProjectionWidth.Mixed.recognize_exact
#print axioms CanonicalResidual.ProjectionWidth.Mixed.summarize_exact
