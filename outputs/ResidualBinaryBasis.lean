import ResidualJointPivotImplication
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! Extract an inclusion-minimal subformula with the same binary implication theory. -/
namespace CanonicalResidual.BinaryBasis

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Binary (g : CNF Nat) := ∀ r ∈ g, r.length ≤ 2

def without (g : CNF Nat) (r : Clause Nat) : CNF Nat := g.filter fun q => !(q == r)

def step (g : CNF Nat) (r : Clause Nat) : CNF Nat :=
  if JointPivot.implies (without g r,[r]) then without g r else g

def reduce (g : CNF Nat) : CNF Nat :=
  let unique := g.dedup
  unique.foldl step unique

theorem mem_without {g : CNF Nat} {r q : Clause Nat} : q ∈ without g r ↔ q ∈ g ∧ q ≠ r := by
  simp [without]

theorem step_sublist (g : CNF Nat) (r : Clause Nat) : (step g r).Sublist g := by
  unfold step
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem fold_sublist (xs : CNF Nat) (g : CNF Nat) : (xs.foldl step g).Sublist g := by
  induction xs generalizing g with
  | nil => exact List.Sublist.refl _
  | cons r rs ih => exact (ih (step g r)).trans (step_sublist g r)

theorem reduce_sublist (g : CNF Nat) : (reduce g).Sublist g :=
  (fold_sublist _ _).trans (List.dedup_sublist g)

theorem reduce_nodup (g : CNF Nat) : (reduce g).Nodup :=
  (fold_sublist _ _).nodup (List.nodup_dedup g)

private theorem eval_sublist {g h : CNF Nat} {a : Nat → Bool} (small : g.Sublist h)
    (yes : h.eval a = true) : g.eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp yes r (small.subset hr)

theorem step_eval (g : CNF Nat) (r : Clause Nat) (wide : Binary g) (a : Nat → Bool) :
    (step g r).eval a = g.eval a := by
  by_cases delete : JointPivot.implies (without g r,[r]) = true
  · apply Bool.eq_iff_iff.mpr
    refine ⟨?_,eval_sublist (step_sublist g r)⟩
    intro h
    have sat : (without g r).eval a = true := by simpa only [step,delete,ite_true] using h
    have row : r.eval a = true := by
      have := (JointPivot.implies_spec _ _ (fun q hq => wide q (mem_without.mp hq).1)).mp delete a sat
      exact (CNF.eval_eq_true_iff ..).mp this r (by simp)
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q hq
    by_cases same : q = r
    · exact same.symm ▸ row
    · exact (CNF.eval_eq_true_iff ..).mp sat q (mem_without.mpr ⟨hq,same⟩)
  · simp [step,delete]

theorem fold_eval (xs g : CNF Nat) (wide : Binary g) (a : Nat → Bool) :
    (xs.foldl step g).eval a = g.eval a := by
  induction xs generalizing g with
  | nil => rfl
  | cons r rs ih =>
    exact (ih _ (fun q hq => wide q ((step_sublist g r).subset hq))).trans (step_eval g r wide a)

theorem reduce_eval (g : CNF Nat) (wide : Binary g) (a : Nat → Bool) :
    (reduce g).eval a = g.eval a := by
  rw [reduce,fold_eval _ _ (fun r hr => wide r (List.mem_dedup.mp hr)),AutarkyProfile.dedup_eval]

private theorem retained_witness (g : CNF Nat) (wide : Binary g) (r : Clause Nat)
    (keep : r ∈ step g r) : ∃ a : Nat → Bool, (without g r).eval a = true ∧ r.eval a = false := by
  have failed : JointPivot.implies (without g r,[r]) ≠ true := by
    intro deletes
    have present : r ∈ without g r := by simpa only [step,deletes,ite_true] using keep
    exact (mem_without.mp present).2 rfl
  have h := (JointPivot.implies_spec (without g r) [r] (fun q hq => wide q (mem_without.mp hq).1)).not.mp failed
  push Not at h
  obtain ⟨a,model,miss⟩ := h
  refine ⟨a,model,?_⟩
  simpa [CNF.eval_cons,CNF.eval_nil] using miss

private theorem fold_witness (xs g : CNF Nat) (wide : Binary g) {r : Clause Nat}
    (scheduled : r ∈ xs) (keep : r ∈ xs.foldl step g) :
    ∃ a : Nat → Bool, (without (xs.foldl step g) r).eval a = true ∧ r.eval a = false := by
  induction xs generalizing g with
  | nil => simp at scheduled
  | cons q qs ih =>
    rw [List.foldl_cons] at keep ⊢
    rcases List.mem_cons.mp scheduled with rfl | rest
    · have present := (fold_sublist qs (step g r)).subset keep
      obtain ⟨a,other,miss⟩ := retained_witness g wide r present
      refine ⟨a,?_,miss⟩
      apply (CNF.eval_eq_true_iff ..).mpr
      intro s hs
      obtain ⟨inside,ne⟩ := mem_without.mp hs
      have old := ((fold_sublist qs _).trans (step_sublist g r)).subset inside
      exact (CNF.eval_eq_true_iff ..).mp other s (mem_without.mpr ⟨old,ne⟩)
    · exact ih _ (fun s hs => wide s ((step_sublist g q).subset hs)) rest keep

theorem reduce_witness (g : CNF Nat) (wide : Binary g) {r : Clause Nat} (keep : r ∈ reduce g) :
    ∃ a : Nat → Bool, (without (reduce g) r).eval a = true ∧ r.eval a = false :=
  fold_witness g.dedup g.dedup (fun q hq => wide q (List.mem_dedup.mp hq))
    ((fold_sublist _ _).subset keep) keep

private abbrev encRow := BatchBinary.encRow
private abbrev encQuery := encPair encCNF encRow

theorem sublist_encoding {g h : CNF Nat} (sub : g.Sublist h) :
    (encCNF g).length ≤ (encCNF h).length := by
  change (encList encRow g).length ≤ (encList encRow h).length
  induction sub with
  | slnil => rfl
  | cons r _ ih =>
    rw [encList_cons,List.length_append]
    omega
  | cons_cons r _ ih =>
    simp only [encList_cons,List.length_append]
    omega

theorem without_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => without p.1 p.2) encQuery encCNF := by
  let current := fst encQuery encRow
  let next := snd encQuery encRow
  exact filterWithInput (test := fun p q => !(q == p.2))
    (fst encCNF encRow) (bool_not.comp (beq next current.snd'))

private theorem singleton_poly : ComputableInPolyTime (fun r : Clause Nat => [r]) encRow encCNF :=
  cons' (encA := encRow) id' (const [])

theorem step_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => step p.1 p.2)
    encQuery encCNF := by
  have test := JointPivot.implies_poly.comp
    (without_poly.prod (singleton_poly.comp (snd encCNF encRow)))
  exact test.ite without_poly (fst encCNF encRow)

theorem reduce_poly : ComputableInPolyTime reduce encCNF encCNF := by
  let unique := AutarkyProfile.dedup_poly encRow
  exact (foldl_spec (encA := encRow) (encL := encList encRow) unique unique step_poly
    (fun g _ state => state.Sublist g) List.dedup_sublist
    (fun _ _ _ r _ valid => (step_sublist _ r).trans valid)
    PolyBounded.self (fun _ _ _ _ valid => sublist_encoding valid)).1

end CanonicalResidual.BinaryBasis

#print axioms CanonicalResidual.BinaryBasis.reduce_eval
#print axioms CanonicalResidual.BinaryBasis.reduce_witness
#print axioms CanonicalResidual.BinaryBasis.reduce_poly
